-- Set truncation identifies parallel paths.
(def (IsSet l)
  (pi (A (U l)) (U l))
  (lam A (pi (x A) (y A) (p (Path A x y)) (q (Path A x y))
    (Path (Path A x y) p q))))

-- A reflexive, proposition-valued relation implying equality makes
-- the type a set. Decode the code of each prefix of p and q. Both
-- resulting squares have the same initial edge, and the proposition
-- gives the last face of a cube. Its lid is a path from p to q.
(def (isSetByCodes l m)
  (pi (A (U l)) (C (-> A A (U m))) (diag (pi (x A) (C x x)))
      (prop (pi (x A) (y A) (u (C x y)) (v (C x y)) (Path (C x y) u v)))
      (read (pi (x A) (y A) (-> (C x y) (Path A x y))))
    ((@ IsSet l) A))
  (lam A C diag prop read x y p q
    (with (code) (ann (pi (t A) (-> (Path A x t) (C x t)))
      (lam t r (transp k (C x (at r k)) 0 (diag x))))
    (with (edge) (ann (pi (t A) (-> (Path A x t) (Path A x t)))
      (lam t r (read x t (code t r))))
      (line i j
        (hcomp A k
          (((rev i) (at (edge (at p j) (line t (at p (meet j t)))) k))
           (i       (at (edge (at q j) (line t (at q (meet j t)))) k))
           ((rev j) (at (edge x (line t x)) k))
           (j       (at (read x y (at (prop x y (code y p) (code y q)) i)) k)))
          x))))))

(hit (SetTrunc l) ((A (U l)))
  (embed ((a A)))
  (unique ((x self) (y self) (p (Path self x y)) (q (Path self x y)))
    (i (at p j) (at q j)) (j x y)))

(def (truncSet l)
  (pi (A (U l)) ((@ IsSet l) ((@ SetTrunc l) A)))
  (lam A x y p q (line i j ((@ unique l) A x y p q i j))))

(def (recSet l m)
  (pi (A (U l)) (B (U m)) (set ((@ IsSet m) B)) (f (-> A B))
      (-> ((@ SetTrunc l) A) B))
  (lam A B set f z
    (ind ((@ SetTrunc l) A) (w B) z
      (embed a (f a))
      (unique x y p q u v r s i j (at (set u v r s) i j)))))

-- The relation supplies generating paths. Truncation makes their
-- higher coherence unique in any target set.
(hit (SetQuot l m) ((A (U l)) (R (-> A A (U m))))
  (class ((a A)))
  (rel ((a A) (b A) (r (R a b))) (i (class a) (class b)))
  (squashQ ((x self) (y self) (p (Path self x y)) (q (Path self x y)))
    (i (at p j) (at q j)) (j x y)))

(def (quotSet l m)
  (pi (A (U l)) (R (-> A A (U m)))
      ((@ IsSet (max l m)) ((@ SetQuot l m) A R)))
  (lam A R x y p q (line i j ((@ squashQ l m) A R x y p q i j))))

(def (recQuot l m n)
  (pi (A (U l)) (R (-> A A (U m))) (B (U n)) (set ((@ IsSet n) B)) (f (-> A B))
      (respects (pi (x A) (y A) (r (R x y)) (Path B (f x) (f y))))
      (-> ((@ SetQuot l m) A R) B))
  (lam A R B set f respects z
    (ind ((@ SetQuot l m) A R) (w B) z
      (class a (f a))
      (rel a b r i (at (respects a b r) i))
      (squashQ x y p q u v h k i j (at (set u v h k) i j)))))

-- Lift a path to any proposition-valued family with given endpoints.
(def (propLine l m)
  (pi (X (U l)) (P (-> X (U m)))
      (prop (pi (x X) (u (P x)) (v (P x)) (Path (P x) u v)))
      (x X) (y X) (p (Path X x y)) (u (P x)) (v (P y))
    (PathP i (P (at p i)) u v))
  (lam X P prop x y p u v
    (line i
      (with (left) (transp k (P (at p (meet i k))) (rev i) u)
      (with (right) (transp k (P (at p (join i (rev k)))) i v)
        (at (prop (at p i) left right) i))))))

-- In a proposition-valued family, join a point in each intermediate
-- fiber to all prescribed sides of a square.
(def (propSquare l m)
  (pi (X (U l)) (P (-> X (U m)))
      (prop (pi (x X) (u (P x)) (v (P x)) (Path (P x) u v)))
      (x X) (y X) (p (Path X x y)) (q (Path X x y))
      (s (Path (Path X x y) p q)) (u (P x)) (v (P y))
      (h (PathP i (P (at p i)) u v)) (g (PathP i (P (at q i)) u v))
    (PathP i (PathP j (P (at s i j)) u v) h g))
  (lam X P prop x y p q s u v h g
    (line i j
      (with (center) (transp k (P (at s i (meet j k))) (rev j) u)
        (hcomp (P (at s i j)) t
          (((rev i) (at (prop (at s i j) center (at h j)) t))
           (i       (at (prop (at s i j) center (at g j)) t))
           ((rev j) (at (prop (at s i j) center u) t))
           (j       (at (prop (at s i j) center v) t)))
          center)))))

(def (indSetProp l m)
  (pi (A (U l))
      (P (-> ((@ SetTrunc l) A) (U m)))
      (prop (pi (z ((@ SetTrunc l) A)) (u (P z)) (v (P z)) (Path (P z) u v)))
      (f (pi (a A) (P ((@ embed l) A a))))
      (z ((@ SetTrunc l) A)) (P z))
  (lam A P prop f z
    (ind ((@ SetTrunc l) A) (w (P w)) z
      (embed a (f a))
      (unique x y p q u v h g i j
        (at ((@ propSquare l m) ((@ SetTrunc l) A) P prop x y p q
          ((@ truncSet l) A x y p q) u v h g) i j)))))

(def (indQuotProp l m n)
  (pi (A (U l)) (R (-> A A (U m)))
      (P (-> ((@ SetQuot l m) A R) (U n)))
      (prop (pi (z ((@ SetQuot l m) A R)) (u (P z)) (v (P z)) (Path (P z) u v)))
      (f (pi (a A) (P ((@ class l m) A R a))))
      (z ((@ SetQuot l m) A R)) (P z))
  (lam A R P prop f z
    (ind ((@ SetQuot l m) A R) (w (P w)) z
      (class a (f a))
      (rel a b r i
        (at ((@ propLine (max l m) n) ((@ SetQuot l m) A R) P prop
          ((@ class l m) A R a) ((@ class l m) A R b)
          (line k ((@ rel l m) A R a b r k)) (f a) (f b)) i))
      (squashQ x y p q u v h g i j
        (at ((@ propSquare (max l m) n) ((@ SetQuot l m) A R) P prop x y p q
          ((@ quotSet l m) A R x y p q) u v h g) i j)))))
