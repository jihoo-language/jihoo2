(use univalence)

(data Bit (off) (on))
(data Circle (base) (loop (i base base)))

(def flip (-> Bit Bit)
  (lam x (elim Bit (b Bit) x (off on) (on off))))

(def twice (pi (x Bit) (Path Bit (flip (flip x)) x))
  (lam x (elim Bit (b (Path Bit (flip (flip b)) b)) x
    (off (line k off)) (on (line k on)))))

(def swap (Equiv Bit Bit)
  ((@ isoToEquiv 0 0) Bit Bit flip flip twice twice))

-- A type family over the circle with nonidentity monodromy.
(def cover (-> Circle (U 0))
  (lam x (elim Circle (z (U 0)) x
    (base Bit)
    (loop i (at ((@ ua 0) Bit Bit swap) i)))))

(def turn (Path (U 0) Bit Bit) (line i (cover (loop i))))
(def back (Path (U 0) Bit Bit) (line i (cover (loop (rev i)))))

(eval Bit (transport turn off))
(eval Bit (transport turn on))
(eval Bit (transport back on))
(same Bit (transport back (transport turn off)) off)

-- The inverse law for a change of type is itself a higher path.
(check (Path (Path (U 0) Bit Bit)
         ((@ ua 0) Bit Bit ((@ pathToEquiv 0) Bit Bit turn)) turn)
       ((@ uaEta 0) Bit Bit turn))

-- Specialize the general theorem to a higher inductive type and to
-- a universe. Neither proof needs a list of elements.
(check (IsEquiv (Path (U 0) Circle Circle) (Equiv Circle Circle)
         ((@ pathToEquiv 0) Circle Circle))
       ((@ univalenceProof 0) Circle Circle))
(check (Equiv (Path (U 1) (U 0) (U 0)) (Equiv (U 0) (U 0)))
       ((@ univalence 1) (U 0) (U 0)))

-- A proposed contraction of the generating loop would give an
-- element of the empty type by transport from the singleton.
(data Empty)
(data One (unit))
(def detect (-> Bit (U 0))
  (lam b (elim Bit (v (U 0)) b (off One) (on Empty))))
(def nontrivial
  (-> (Path (Path Circle base base) (line i base) (line i (loop i))) Empty)
  (lam p (transp j (detect (transp i (cover (at p j i)) 0 off)) 0 unit)))

-- Univalence also transports points on a nonconstant loop. This
-- computation compares the entire line in a free dimension.
(def reflect (-> Circle Circle)
  (lam x (elim Circle (z Circle) x
    (base base)
    (loop i (loop (rev i))))))

(def involution (pi (x Circle) (Path Circle (reflect (reflect x)) x))
  (lam x (elim Circle (z (Path Circle (reflect (reflect z)) z)) x
    (base (line j base))
    (loop i (line j (loop i))))))

(def mirror (Path (U 0) Circle Circle)
  ((@ ua 0) Circle Circle
    ((@ isoToEquiv 0 0) Circle Circle reflect reflect involution involution)))
(same (Path Circle base base)
  (line i (transport mirror (loop i)))
  (line i (loop (rev i))))

-- The generating loop extends to a loop at every point of Circle.
-- A box with cap loop (i ∨ j) gives the commuting square at loop i.
(def rotate (pi (x Circle) (Path Circle x x))
  (lam x (elim Circle (z (Path Circle z z)) x
    (base (line j (loop j)))
    (loop i (line j
      (hcomp Circle k
        (((rev i) (loop j)) (i (loop (meet j k)))
         ((rev j) (loop i)) (j (loop (meet i k))))
        (loop (join i j))))))))

(def self (Equiv Circle Circle) ((@ idEquiv 0) Circle))
(def spin (Path (Equiv Circle Circle) self self)
  ((@ equivPath 0 0) Circle Circle self self
    (line j (lam x (at (rotate x) j)))))

-- This is a loop of paths in the universe. Recover the original loop
-- of Circle by observing transport at the base point.
(def auto (U 1) (Path (U 0) Circle Circle))
(def trivialAuto auto ((@ ua 0) Circle Circle self))
(def uaSpin (Path auto trivialAuto trivialAuto)
  (line j ((@ ua 0) Circle Circle (at spin j))))
(same (Path Circle base base)
  (line j (transport (at uaSpin j) base))
  (line j (loop j)))
(def uaSpinNontrivial
  (-> (Path (Path auto trivialAuto trivialAuto) (line j trivialAuto) uaSpin) Empty)
  (lam h
    (nontrivial (line k j (transport (at h k j) base)))))

-- Glue along four faces. The two j faces make the endpoint loops in
-- the universe judgmentally constant.
(data Sphere (pole) (surface (j pole pole) (i pole pole)))
(def bundle (-> Sphere (U 0))
  (lam x (elim Sphere (z (U 0)) x
    (pole Circle)
    (surface j i
      (Glue Circle ((rev i) Circle (at spin j)) (i Circle self)
                   ((rev j) Circle self) (j Circle self))))))

(def trivial (Path Sphere pole pole) (line i pole))
(def squares (U 0) (Path (Path Sphere pole pole) trivial trivial))
(def generator squares (line j i (surface j i)))
(def flat squares (line j trivial))
(def loops (U 0) (Path Circle base base))

-- Turn a based square into a loop by lifting its rows to the bundle.
(def observe (-> squares loops)
  (lam p (line j (transp i (bundle (at p j i)) 0 base))))
(same loops (observe flat) (line j base))

-- The explicit lift has endpoints base and loop j. Transporting the
-- rest of each row relates the canonical lift to this one.
(def observed (Path loops (observe generator) (line j (loop j)))
  (line k j
    (transp i (bundle (surface j (join k i))) k
      (ann (bundle (surface j k))
        (glue (loop j) ((rev k) base) (k (loop j)) ((rev j) base) (j base))))))

-- If the surface contracted, so would the generating circle loop.
(def surfaceNontrivial (-> (Path squares flat generator) Empty)
  (lam h (nontrivial
    (line k
      (hcomp loops t
        (((rev k) (line j base)) (k (at observed t)))
        (observe (at h k)))))))

-- Two paths of algebras can agree on their carriers and still differ.
-- The algebra has a seed and a constant operation, both at base.
(use structures)
(def Alg (U 1) ((@ Algebra 0 0) One))
(def reset Alg (pair Circle (pair base (lam a x base))))
(def AEq (U 0) ((@ AlgebraEquiv 0 0) One reset reset))
(def AP (U 1) (Path Alg reset reset))
(def correspondence (Equiv AEq AP) ((@ algebraIdentity 0 0) One reset reset))
(def fixed AEq (pair self (pair (line i base) (lam a x (line i base)))))
(def moving AEq (pair self (pair (line i (loop i)) (lam a x (line i base)))))
(def stable AP ((fst correspondence) fixed))
(def drift AP ((fst correspondence) moving))

(same auto (line i (fst (at stable i))) (line i (fst (at drift i))))
(same loops
  ((@ uaProject 0) Circle Circle self base base (line i (fst (snd (at drift i)))))
  (line j (loop j)))

-- Walk back along the preservation of reset, then forward along
-- preservation of the seed. The two paths start at the same image.
(def probe (-> AEq Bit)
  (lam u (transp i (cover (at (fst (snd u)) i)) 0
    (transp j (cover (at ((snd (snd u)) unit base) (rev j))) 0 off))))
(same Bit (probe fixed) off)
(same Bit (probe moving) on)

(def distinctAlgebraPaths (-> (Path AP stable drift) Empty)
  (lam h
    (with (p) ((@ equivInjective 0 1) AEq AP correspondence fixed moving h)
      (transp i (detect (probe (at p i))) 0 unit))))
