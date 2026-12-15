-- U2 ranges over types. These checks have no finite table of inputs.
(path exchange
  (iso (prod (univ 2) bit) (prod bit (univ 2))
    (lam (prod (univ 2) bit) (pair (snd (var 0)) (fst (var 0)) (univ 2)))
    (lam (prod bit (univ 2)) (pair (snd (var 0)) (fst (var 0)) bit))))
(same exchange (swap (univ 2) bit))
(same (trans exchange (reverse exchange)) (refl (prod (univ 2) bit)))
(run exchange (pair (univ 1) yes bit))
(run (reverse exchange) (pair no (univ 1) (univ 2)))

-- Reconstruct a section using a fresh dimension.
(path sections
  (iso (line (univ 2)) (line (univ 2))
    (lam (line (univ 2)) (dlam (dapp (var 0) (i 0))))
    (lam (line (univ 2)) (var 0))))
(same sections (refl (line (univ 2))))
(run sections (dlam (univ 1)))

-- In a dependent pair, the first component is the type of the second.
(path repack
  (iso (sigma (univ 2) (var 0)) (sigma (univ 2) (var 0))
    (lam (sigma (univ 2) (var 0))
      (pair (fst (var 0)) (snd (var 0)) (var 0)))
    (lam (sigma (univ 2) (var 0)) (var 0))))
(run repack (pair (univ 1) (univ 0) (var 0)))

-- The result of this function depends on the type supplied as input.
(path applyAgain
  (iso (pi (univ 2) (pi (var 0) (var 1)))
       (pi (univ 2) (pi (var 0) (var 1)))
    (lam (pi (univ 2) (pi (var 0) (var 1)))
      (lam (univ 2) (app (var 1) (var 0))))
    (lam (pi (univ 2) (pi (var 0) (var 1))) (var 0))))
(run applyAgain (lam (univ 2) (lam (var 0) (var 0))))

-- Two ways to specify the same action on an overlap.
(fill (prod (univ 2) bit)
  (((i 0) exchange) ((i 1) (swap (univ 2) bit)))
  (1 1) (pair (univ 1) yes bit))
(fill (sigma (univ 2) (var 0))
  ((1 repack) ((i 0) (refl (sigma (univ 2) (var 0)))))
  (1) (pair (univ 1) (univ 0) (var 0)))
