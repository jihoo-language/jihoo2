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
