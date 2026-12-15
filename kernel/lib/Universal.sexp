-- There is exactly one extension up to a path at every point.
(def (truncUniversal l m)
  (pi (A (U l)) (B (U m))
    (prop (pi (x B) (y B) (Path B x y)))
    (Equiv (-> ((@ Trunc l) A) B) (-> A B)))
  (lam A B prop
    (with (T) ((@ Trunc l) A)
    (with (restrict)
      (ann (-> (-> T B) A B) (lam f x (f ((@ inc l) A x))))
    (with (extend)
      (ann (-> (-> A B) T B) (lam g
        ((@ indTrunc l m) A (lam z B) (lam z prop) g)))
      ((@ isoToEquiv (max l m) (max l m))
        (-> T B) (-> A B) restrict extend
        (lam f (line i (lam x (at (prop (extend (restrict f) x) (f x)) i))))
        (lam g (line i g))))))))

-- A cocone consists of two maps and their specified agreement.
(def (Cocone a b c d)
  (pi (A (U a)) (B (U b)) (C (U c)) (f (-> C A)) (g (-> C B))
      (D (U d)) (U (max (max a b) (max c d))))
  (lam A B C f g D
    (sigma (l (-> A D)) (r (-> B D))
      (pi (z C) (Path D (l (f z)) (r (g z)))))))

(def (pushoutUniversal a b c d)
  (pi (A (U a)) (B (U b)) (C (U c)) (f (-> C A)) (g (-> C B)) (D (U d))
    (Equiv (-> ((@ Pushout a b c) A B C f g) D) ((@ Cocone a b c d) A B C f g D)))
  (lam A B C f g D
    (with (P) ((@ Pushout a b c) A B C f g)
    (with (K) ((@ Cocone a b c d) A B C f g D)
    (with (restrict)
      (ann (-> (-> P D) K) (lam h
        (pair (lam x (h ((@ inl a b c) A B C f g x)))
         (pair (lam y (h ((@ inr a b c) A B C f g y)))
          (lam z (line i (h ((@ push a b c) A B C f g z i))))))))
    (with (extend)
      (ann (-> K P D) (lam k
        ((@ glueMap a b c d) A B C f g D (fst k) (fst (snd k)) (snd (snd k)))))
      ((@ isoToEquiv (max (max a b) (max c d)) (max (max a b) (max c d)))
        (-> P D) K restrict extend
        (lam h (line j (lam w
          (at (ind P (v (Path D (extend (restrict h) v) (h v))) w
            (inl x (line k (h ((@ inl a b c) A B C f g x))))
            (inr y (line k (h ((@ inr a b c) A B C f g y))))
            (push z i (line k (h ((@ push a b c) A B C f g z i))))) j))))
        (lam k (line j k)))))))))

-- Precomposition with embed is an equivalence into every set.
(def (setUniversal l m)
  (pi (A (U l)) (B (U m)) (set ((@ IsSet m) B))
    (Equiv (-> ((@ SetTrunc l) A) B) (-> A B)))
  (lam A B set
    (with (S) ((@ SetTrunc l) A)
    (with (restrict) (ann (-> (-> S B) A B)
      (lam f a (f ((@ embed l) A a))))
    (with (extend) ((@ recSet l m) A B set)
      ((@ isoToEquiv (max l m) (max l m))
        (-> S B) (-> A B) restrict extend
        (lam f (line i (lam z
          (at ((@ indSetProp l m) A
            (lam w (Path B (extend (restrict f) w) (f w)))
            (lam w (set (extend (restrict f) w) (f w)))
            (lam a (line j (f ((@ embed l) A a)))) z) i))))
        (lam g (line i g))))))))

-- Functions from the set quotient are classified by maps together
-- with proofs that they respect the given relation.
(def (Invariant l m n)
  (pi (A (U l)) (R (-> A A (U m))) (B (U n)) (U (max (max l m) n)))
  (lam A R B
    (sigma (f (-> A B))
      (pi (x A) (y A) (r (R x y)) (Path B (f x) (f y))))))

(def (quotUniversal l m n)
  (pi (A (U l)) (R (-> A A (U m))) (B (U n)) (set ((@ IsSet n) B))
    (Equiv (-> ((@ SetQuot l m) A R) B) ((@ Invariant l m n) A R B)))
  (lam A R B set
    (with (Q) ((@ SetQuot l m) A R)
    (with (M) ((@ Invariant l m n) A R B)
    (with (restrict) (ann (-> (-> Q B) M)
      (lam f (pair
        (lam a (f ((@ class l m) A R a)))
        (lam x y r (line i (f ((@ rel l m) A R x y r i)))))))
    (with (extend) (ann (-> M Q B)
      (lam k ((@ recQuot l m n) A R B set (fst k) (snd k))))
      ((@ isoToEquiv (max (max l m) n) (max (max l m) n))
        (-> Q B) M restrict extend
        (lam f (line i (lam z
          (at ((@ indQuotProp l m n) A R
            (lam w (Path B (extend (restrict f) w) (f w)))
            (lam w (set (extend (restrict f) w) (f w)))
            (lam a (line j (f ((@ class l m) A R a)))) z) i))))
        (lam k (line j k)))))))))
