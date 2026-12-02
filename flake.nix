{
  description = "jihoo: a systems language as fast as C, memory-safe without lifetimes";

  inputs.nixpkgs.url = "github:NixOS/nixpkgs/nixos-unstable";

  outputs = { self, nixpkgs }:
    let
      lib = nixpkgs.lib;
      systems = [ "x86_64-linux" "aarch64-linux" ];
      forAllSystems = f: lib.genAttrs systems (system: f nixpkgs.legacyPackages.${system});

      version = "0.3.0";

      # Stage 1/2 compile compiler/main.jh and install lib/. Tests and
      # examples belong only to testSrc: editing them must not bootstrap
      # the compiler again.
      compilerSources = lib.fileset.unions [
        ./compiler
        ./lib
      ];
      compilerSrc = lib.fileset.toSource {
        root = ./.;
        fileset = compilerSources;
      };

      testSources = lib.fileset.unions [ compilerSources ./examples ./tests ];

      testSrc = lib.fileset.toSource {
        root = ./.;
        fileset = testSources;
      };

      # The seed: exact release archives checked into bootstrap/, so builds do
      # not depend on GitHub Release downloads. compiler/ and its imports use only
      # what the seed knows; to use something new there, release the compiler
      # that has it and move the seed here.
      seed = {
        version = "0.2.1";
        hash = {
          x86_64-linux = "sha256-vw5qvHgfp5bRzfNAnKEMuyq8dG9ZFvEyssfoJRG3QgU=";
          aarch64-linux = "sha256-pPhznztgDsJB6ecSIKhkP0SxAmPH+VK/gq7b69/CRQw=";
        };
      };

      meta = {
        homepage = "https://jihoo-language.github.io/jihoo2/";
        license = lib.licenses.asl20;
        platforms = lib.platforms.linux;
      };

      # What the uefi suite of tests/runner.jh runs UEFI programs with: QEMU,
      # OVMF and the UEFI shell, for x86_64 programs on x86_64 machines.
      uefiTestEnv = pkgs: lib.optionalAttrs pkgs.stdenv.hostPlatform.isx86_64 {
        JIHOO_QEMU = "${pkgs.qemu_test}/bin/qemu-system-x86_64";
        JIHOO_OVMF = "${pkgs.OVMF.fd}/FV/OVMF.fd";
        JIHOO_UEFI_SHELL = "${pkgs.edk2-uefi-shell}/shell.efi";
      };

      # LLVM's C API optimizes IR and emits objects in process. Keep the
      # shared library at major version 23, as checked by the backend.
      llvmFor = pkgs: pkgs.llvmPackages_23;

      # Ship the standard library, libLLVM, and native/freestanding linkers.
      wrapCompiler = llvm: ''
        mkdir -p $out/share/jihoo
        cp -r lib $out/share/jihoo/lib
        wrapProgram $out/bin/jihoo \
          --suffix JIHOO_PATH : $out/share/jihoo/lib \
          --set-default JIHOO_CC ${llvm.clang}/bin/clang \
          --set-default JIHOO_LLVM ${llvm.llvm.lib}/lib/libLLVM-23.so \
          --set-default JIHOO_LD ${llvm.lld}/bin/ld.lld \
          --prefix PATH : ${llvm.lld}/bin
      '';

      mkPackages = pkgs:
        let
          llvm = llvmFor pkgs;
          seedLlvm = pkgs.llvmPackages_21;
        in
        rec {
          # Stage 0: the released compiler, its loader and libgcc_s
          # patched in for Nix. Seed 0.2.1 accepts only LLVM 21, which it
          # loads by name (libLLVM-21.so); the compiler it builds loads
          # libLLVM-23.so. JIHOO_LLVM (LLVM 23 in the dev shell) is unset
          # for the seed and both libraries are on its LD_LIBRARY_PATH, so
          # the seed and the compilers that programs it runs start (such as
          # tests/runner.jh) each find their own.
          jihoo-seed = pkgs.stdenv.mkDerivation {
            pname = "jihoo-seed";
            inherit (seed) version;
            src = builtins.path {
              path = ./bootstrap + "/jihoo-${pkgs.stdenv.hostPlatform.system}.tar.gz";
              name = "jihoo-v${seed.version}-${pkgs.stdenv.hostPlatform.system}.tar.gz";
              recursive = false;
              sha256 = seed.hash.${pkgs.stdenv.hostPlatform.system};
            };
            nativeBuildInputs = [ pkgs.autoPatchelfHook pkgs.makeWrapper ];
            buildInputs = [ pkgs.stdenv.cc.cc.lib ];
            installPhase = ''
              mkdir -p $out
              cp -r bin share $out/
              wrapProgram $out/bin/jihoo \
                --unset JIHOO_LLVM \
                --prefix LD_LIBRARY_PATH : ${seedLlvm.llvm.lib}/lib:${llvm.llvm.lib}/lib \
                --set-default JIHOO_CC ${llvm.clang}/bin/clang \
                --set-default JIHOO_LD ${llvm.lld}/bin/ld.lld
            '';
            meta = meta // {
              description = "The released jihoo compiler that bootstraps this one";
              mainProgram = "jihoo";
            };
          };

          # The compiler (compiler/): the seed builds it (stage 1),
          # stage 1 builds it again (stage 2), and stage 2 is installed
          # once stages 1 and 2 write the same IR for it: a fixed point.
          jihoo = pkgs.stdenv.mkDerivation {
            pname = "jihoo";
            inherit version;
            src = compilerSrc;
            nativeBuildInputs = [ jihoo-seed pkgs.makeWrapper ];
            buildPhase = ''
              runHook preBuild
              export JIHOO_PATH=$PWD/lib JIHOO_CC=${llvm.clang}/bin/clang
              export JIHOO_LLVM=${llvm.llvm.lib}/lib/libLLVM-23.so
              export JIHOO_LD=${llvm.lld}/bin/ld.lld
              jihoo build -O2 compiler/main.jh -o stage1
              ./stage1 build -O2 compiler/main.jh -o stage2
              ./stage1 emit-llvm compiler/main.jh -o stage1.ll
              ./stage2 emit-llvm compiler/main.jh -o stage2.ll
              if ! cmp -s stage1.ll stage2.ll; then
                echo "stages 1 and 2 write different IR for compiler/main.jh" >&2
                exit 1
              fi
              runHook postBuild
            '';
            installPhase = ''
              runHook preInstall
              install -Dm755 stage2 $out/bin/jihoo
              ${wrapCompiler llvm}
              runHook postInstall
            '';
            # The compiler's VERSION (compiler/main.jh) must be this package's.
            doInstallCheck = true;
            installCheckPhase = ''
              runHook preInstallCheck
              [ "$($out/bin/jihoo --version)" = "jihoo ${version}" ] || {
                echo "jihoo --version does not report ${version}" >&2
                exit 1
              }
              runHook postInstallCheck
            '';
            meta = meta // {
              description = "The jihoo compiler and standard library";
              mainProgram = "jihoo";
            };
          };

          default = jihoo;
        };
    in
    {
      packages = forAllSystems mkPackages;

      overlays.default = final: prev: {
        inherit (mkPackages final) jihoo;
      };

      apps = forAllSystems (pkgs: {
        default = {
          type = "app";
          program = "${self.packages.${pkgs.stdenv.hostPlatform.system}.jihoo}/bin/jihoo";
          meta.description = "Run the jihoo compiler";
        };
      });

      # `nix flake check`: the installed compiler (stage 2), used from
      # outside the source tree, builds and runs the examples, natively and
      # freestanding, and cross-compiles one for the other machine; and it
      # passes the tests of tests/runner.jh.
      checks = forAllSystems (pkgs:
        let
          llvm = llvmFor pkgs;
          jihoo = self.packages.${pkgs.stdenv.hostPlatform.system}.jihoo;
          otherTarget = if pkgs.stdenv.hostPlatform.isx86_64 then "aarch64" else "x86_64";
        in
        {
          # tests/runner.jh, built and run by the installed compiler, tests
          # it: the programs of tests/run, tests/fail and examples, the
          # backend, that it builds a compiler that writes the same IR, and
          # UEFI programs in QEMU.
          tests = pkgs.stdenv.mkDerivation ({
            pname = "jihoo-tests";
            inherit version;
            src = testSrc;
            nativeBuildInputs = [ jihoo llvm.clang llvm.lld llvm.llvm pkgs.gdb pkgs.python3 pkgs.time ];
            dontConfigure = true;
            buildPhase = ''
              export JIHOO_PATH=$PWD/lib JIHOO_COMPILER=${jihoo}/bin/jihoo
              jihoo run tests/runner.jh
            '';
            installPhase = "touch $out";
          } // uefiTestEnv pkgs);

          toolchain = pkgs.runCommand "jihoo-toolchain-check" { nativeBuildInputs = [ jihoo ]; } ''
            cp ${./examples}/*.jh .
            jihoo run hello.jh > hello.out
            grep -qx "Hello, jihoo!" hello.out
            jihoo run calc.jh > calc.out
            grep -qx 42 calc.out
            jihoo build freestanding.jh -o freestanding
            ./freestanding > fs.out && status=0 || status=$?
            test "$status" = 0
            grep -qx 5050 fs.out
            jihoo build --target ${otherTarget} freestanding.jh -o freestanding-${otherTarget}
            touch $out
          '';
        });

      devShells = forAllSystems (pkgs:
        let
          llvm = llvmFor pkgs;
          shell = {
            nativeBuildInputs = [
              # `jihoo`: the seed, which builds compiler/
              self.packages.${pkgs.stdenv.hostPlatform.system}.jihoo-seed
              llvm.clang # native linker driver; C source link inputs
              llvm.lld # links freestanding programs
              llvm.llvm # opt, llc, llvm-dis for looking at what the compiler writes
              pkgs.python3 # independent JSON diagnostic validation and benchmark scripts
              pkgs.time # peak compiler memory in scripts/benchmark_compile.py
              pkgs.gdb # the backend suite's pretty printer test
            ];
            JIHOO_LLVM = "${llvm.llvm.lib}/lib/libLLVM-23.so";
            JIHOO_LD = "${llvm.lld}/bin/ld.lld";
            # The checkout's standard library, not the seed's.
            shellHook = ''
              export JIHOO_PATH=$PWD/lib
            '';
          };
        in
        {
          default = pkgs.mkShell shell;

          # The default shell with QEMU, OVMF and the UEFI shell, which the
          # uefi suite of tests/runner.jh runs UEFI programs with (x86_64).
          uefi = pkgs.mkShell (shell // uefiTestEnv pkgs);

          # For working on the website in site/.
          site = pkgs.mkShell { packages = [ pkgs.nodejs ]; };
        });
    };
}
