(use equivalences)

-- Both orientations of univalence retain their full fiber proofs.
(def (forward l)
  (pi (A (U l)) (B (U l))
    (IsEquiv (Path (U l) A B) (Equiv A B) ((@ pathToEquiv l) A B)))
  (@ univalenceProof l))
(def (backward l)
  (pi (A (U l)) (B (U l))
    (IsEquiv (Equiv A B) (Path (U l) A B) ((@ ua l) A B)))
  (lam A B (snd ((@ uaEquiv l) A B))))

-- Reindexing a dependent sum along an equivalence preserves its
-- total space. Equivalence induction leaves only the identity case.
(def (Reindex l m)
  (pi (A (U l)) (B (U l)) (e (Equiv A B)) (U (max l (+ m 1))))
  (lam A B e (pi (C (-> B (U m)))
    (Equiv (sigma (x A) (C ((fst e) x))) (sigma (y B) (C y))))))
(def (start l m)
  (pi (A (U l)) ((@ Reindex l m) A A ((@ idEquiv l) A)))
  (lam A C ((@ idEquiv (max l m)) (sigma (x A) (C x)))))
(def (reindex l m)
  (pi (A (U l)) (B (U l)) (e (Equiv A B)) ((@ Reindex l m) A B e))
  (lam A
    ((@ equivJ l (max l (+ m 1))) A ((@ Reindex l m) A) ((@ start l m) A))))
(def (reindexId l m)
  (pi (A (U l))
    (Path ((@ Reindex l m) A A ((@ idEquiv l) A))
      ((@ reindex l m) A A ((@ idEquiv l) A)) ((@ start l m) A)))
  (lam A
    ((@ equivJBeta l (max l (+ m 1))) A ((@ Reindex l m) A) ((@ start l m) A))))

-- Reflection sends the entire generator to its reverse.
(data Circle (base) (loop (i base base)))
(def reflect (-> Circle Circle)
  (lam u (elim Circle (t Circle) u
    (base base) (loop i (loop (rev i))))))
(def twice (pi (x Circle) (Path Circle (reflect (reflect x)) x))
  (lam u (elim Circle (x (Path Circle (reflect (reflect x)) x)) u
    (base (line j base)) (loop i (line j (loop i))))))
(def mirror (Equiv Circle Circle)
  ((@ isoToEquiv 0 0) Circle Circle reflect reflect twice twice))
(def auto (U 1) (Path (U 0) Circle Circle))
(def turn auto ((@ ua 0) Circle Circle mirror))
(def chain auto ((@ uaChain 0) Circle Circle Circle mirror mirror))
(def composite auto
  ((@ ua 0) Circle Circle ((@ composeEquiv 0) Circle Circle Circle mirror mirror)))
(check (Path auto composite chain) ((@ uaCompose 0) Circle Circle Circle mirror mirror))
(check (Path auto chain (line i Circle))
  ((@ transportExt 0) Circle Circle chain (line i Circle) twice))
(same (Path Circle base base)
  (line i (transport turn (loop i))) (line i (loop (rev i))))
(same (Path Circle base base)
  (line i (transport chain (loop i))) (line i (loop i)))
(check (Path auto ((@ ua 0) Circle Circle ((@ idEquiv 0) Circle)) (line j Circle))
  ((@ uaId 0) Circle))

-- The motive may vary along both the target and its equivalence.
(def loops (-> Circle (U 0)) (lam x (Path Circle x x)))
(check (Equiv (sigma (x Circle) (loops (reflect x))) (sigma (x Circle) (loops x)))
  ((@ reindex 0 0) Circle Circle mirror loops))
