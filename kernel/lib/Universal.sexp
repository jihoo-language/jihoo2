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

-- B is S-local when each map S → B has a contractible space of
-- presentations as a constant map.
(def (constantMap s m)
  (pi (S (U s)) (B (U m)) (-> B S B))
  (lam S B b t b))
(def (IsLocal s m)
  (pi (S (U s)) (B (U m)) (U (max s m)))
  (lam S B (IsEquiv B (-> S B) ((@ constantMap s m) S B))))

-- A chosen point of S supplies the inverse law on constant families.
(def (hubsLocal s l)
  (pi (S (U s)) (pt S) (A (U l))
    ((@ IsLocal s (max s l)) S ((@ Hubs s l) S A)))
  (lam S pt A
    (with (H) ((@ Hubs s l) S A)
      (snd ((@ isoToEquiv (max s l) (max s l))
        H (-> S H) ((@ constantMap s (max s l)) S H)
        (lam f ((@ hub s l) S A f))
        (lam z (line i ((@ spoke s l) S A pt (lam t z) i)))
        (lam f (line i (lam t ((@ spoke s l) S A t f i)))))))))

-- Extend a function on generators by taking centers of fibers.
(def (extendHubs s l m)
  (pi (S (U s)) (A (U l)) (B (U m)) (loc ((@ IsLocal s m) S B))
    (-> (-> A B) ((@ Hubs s l) S A) B))
  (lam S A B loc
    ((@ recHubs s l m) S A B
      (lam f (fst (fst (loc f))))
      (lam t f (line i ((at (snd (fst (loc f))) i) t))))))

-- Lift a path of functions to a path between their cones.
(def (conePath s m)
  (pi (S (U s)) (B (U m)) (loc ((@ IsLocal s m) S B))
      (x (-> S B)) (y (-> S B)) (r (Path (-> S B) x y))
      (u (Fiber B (-> S B) ((@ constantMap s m) S B) y))
    (PathP i (Fiber B (-> S B) ((@ constantMap s m) S B) (at r i))
      (fst (loc x)) u))
  (lam S B loc x y r u
    (with (C i) (Fiber B (-> S B) ((@ constantMap s m) S B) (at r i))
      (line i
        (at ((snd (loc (at r i))) (transp k (C (join i (rev k))) i u)) i)))))

-- A map into an S-local type is determined by the generators.
-- The same path of cones supplies both the hub and spoke methods.
(def (hubsUniversal s l m)
  (pi (S (U s)) (A (U l)) (B (U m)) (loc ((@ IsLocal s m) S B))
    (Equiv (-> ((@ Hubs s l) S A) B) (-> A B)))
  (lam S A B loc
    (with (H) ((@ Hubs s l) S A)
    (with (restrict) (ann (-> (-> H B) A B)
      (lam h x (h ((@ incH s l) S A x))))
    (with (extend) ((@ extendHubs s l m) S A B loc)
      ((@ isoToEquiv (max s (max l m)) (max l m))
        (-> H B) (-> A B) restrict extend
        (lam h
          (with (e) (extend (restrict h))
          (with (cone)
            (ann (pi (f (-> S H))
                 (ih (pi (t S) (Path B (e (f t)) (h (f t)))))
                (PathP i
                  (Fiber B (-> S B) ((@ constantMap s m) S B)
                    (lam t (at (ih t) i)))
                  (fst (loc (lam t (e (f t)))))
                  (pair (h ((@ hub s l) S A f))
                    (line k (lam t (h ((@ spoke s l) S A t f k)))))))
              (lam f ih
                ((@ conePath s m) S B loc
                  (lam t (e (f t))) (lam t (h (f t))) (line i (lam t (at (ih t) i)))
                  (pair (h ((@ hub s l) S A f))
                    (line k (lam t (h ((@ spoke s l) S A t f k))))))))
            (line i (lam z
              (at (ind H (w (Path B (e w) (h w))) z
                (incH a (line j (h ((@ incH s l) S A a))))
                (hub f ih (line j (fst (at (cone f ih) j))))
                (spoke t f ih k (line j ((at (snd (at (cone f ih) j)) k) t)))) i))))))
        (lam g (line i g))))))))
