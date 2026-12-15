-- A retract of a contractible type is contractible.
(def (contrRetract l m)
  (pi (A (U l)) (B (U m)) (embed (-> A B)) (project (-> B A))
      (back (pi (x A) (Path A (project (embed x)) x)))
    (-> (Contr B) (Contr A)))
  (lam A B embed project back h
    (pair (project (fst h)) (lam x
      ((@ compose l) A (project (fst h)) (project (embed x)) x
        (line i (project (at ((snd h) (embed x)) i))) (back x))))))

-- Any map between contractible types is an equivalence.
(def (contrMap l m)
  (pi (A (U l)) (B (U m)) (f (-> A B)) (c (Contr A)) (d (Contr B))
    (IsEquiv A B f))
  (lam A B f c d
    (snd ((@ isoToEquiv l m) A B f (lam y (fst c)) (snd c)
      (lam y (line i (hcomp B k
        (((rev i) (at ((snd d) (f (fst c))) k)) (i (at ((snd d) y) k)))
        (fst d))))))))

(def (totalMap l m n)
  (pi (X (U l)) (P (-> X (U m))) (Q (-> X (U n)))
      (f (pi (x X) (-> (P x) (Q x))))
    (-> (sigma (x X) (P x)) (sigma (x X) (Q x))))
  (lam X P Q f z (pair (fst z) (f (fst z) (snd z)))))

-- Recover an element of the small fiber by moving the reflexive
-- witness along a path in the total space of Q.
(def (fiberwise l m n)
  (pi (X (U l)) (P (-> X (U m))) (Q (-> X (U n)))
      (f (pi (x X) (-> (P x) (Q x))))
      (h (IsEquiv (sigma (x X) (P x)) (sigma (x X) (Q x)) ((@ totalMap l m n) X P Q f)))
      (x X) (IsEquiv (P x) (Q x) (f x)))
  (lam X P Q f h x y
    (with (F) (ann (pi (a X) (-> (Q a) (U (max m n))))
      (lam a b (Fiber (P a) (Q a) (f a) b)))
    (with (T) (Fiber (sigma (a X) (P a)) (sigma (a X) (Q a))
      ((@ totalMap l m n) X P Q f) (pair x y))
      ((@ contrRetract (max m n) (max l (max m n))) (F x y) T
        (lam z (pair (pair x (fst z)) (line i (pair x (at (snd z) i)))))
        (lam z
          (with (p k) (at (snd z) k)
          (with (u) (snd (fst z))
            (transp k (F (fst (p k)) (snd (p k))) 0
              (pair u (line i (f (fst (fst z)) u)))))))
        (lam z
          (with (p i) (at (snd z) i)
            (line i
              (transp k (F x (p (join i k))) i
                (pair (fst z) (line j (p (meet i j))))))))
        (h (pair x y)))))))

-- In particular, a fiberwise map between contractible total spaces
-- gives an equivalence in every fiber.
(def (fiberEquiv l m n)
  (pi (X (U l)) (P (-> X (U m))) (Q (-> X (U n)))
      (c (Contr (sigma (x X) (P x)))) (d (Contr (sigma (x X) (Q x))))
      (f (pi (x X) (-> (P x) (Q x)))) (x X)
    (Equiv (P x) (Q x)))
  (lam X P Q c d f x (pair (f x)
    ((@ fiberwise l m n) X P Q f
      ((@ contrMap (max l m) (max l n)) (sigma (x X) (P x)) (sigma (x X) (Q x))
        ((@ totalMap l m n) X P Q f) c d) x))))

-- A family of contractible types over a contractible base.
(def (contrSigma l m)
  (pi (X (U l)) (P (-> X (U m))) (c (Contr X)) (f (pi (x X) (Contr (P x))))
    (Contr (sigma (x X) (P x))))
  (lam X P c f
    (pair (pair (fst c) (fst (f (fst c))))
      (lam z
        (with (p i) (at ((snd c) (fst z)) i)
          (line i (pair (p i)
            (at ((snd (f (p i))) (transp k (P (p (join i (rev k)))) i (snd z))) i))))))))

-- The type of paths starting at a fixed point contracts by taking
-- initial segments. Transport the proof to paths in a varying type.
(def (basedContr l)
  (pi (A (U l)) (x A) (Contr (sigma (y A) (Path A x y))))
  (lam A x
    (pair (pair x (line j x))
      (lam z (line i (pair (at (snd z) i) (line j (at (snd z) (meet i j)))))))))

(def (basedContrP l)
  (pi (A (U l)) (B (U l)) (p (Path (U l) A B)) (x A)
    (Contr (sigma (y B) (PathP i (at p i) x y))))
  (lam A B p x
    (transp k (Contr (sigma (y (at p k)) (PathP i (at p (meet k i)) x y)))
      0 ((@ basedContr l) A x))))

-- Glue turns a path from e x to y into a dependent path over ua e.
-- All elements in this construction, including the section, compute.
(def (uaLine l)
  (pi (A (U l)) (B (U l)) (e (Equiv A B)) (x A) (y B)
      (q (Path B ((fst e) x) y))
    (PathP i (at ((@ ua l) A B e) i) x y))
  (lam A B e x y q
    (line i (glue (at q i) ((rev i) x) (i y)))))

(def (uaProject l)
  (pi (A (U l)) (B (U l)) (e (Equiv A B)) (x A) (y B)
      (p (PathP i (at ((@ ua l) A B e) i) x y))
    (Path B ((fst e) x) y))
  (lam A B e x y p
    (line i (unglue (Glue B ((rev i) A e) (i B ((@ idEquiv l) B))) (at p i)))))

(def (uaPaths l)
  (pi (A (U l)) (B (U l)) (e (Equiv A B)) (x A) (y B)
    (Equiv (PathP i (at ((@ ua l) A B e) i) x y) (Path B ((fst e) x) y)))
  (lam A B e x
    ((@ fiberEquiv l l l) B
      (lam y (PathP i (at ((@ ua l) A B e) i) x y))
      (lam y (Path B ((fst e) x) y))
      ((@ basedContrP l) A B ((@ ua l) A B e) x)
      ((@ basedContr l) B ((fst e) x))
      ((@ uaProject l) A B e x))))

-- Two inputs with the same image give points in a common fiber.
(def (equivInjective l m)
  (pi (A (U l)) (B (U m)) (e (Equiv A B)) (x A) (y A)
      (p (Path B ((fst e) x) ((fst e) y)))
    (Path A x y))
  (lam A B e x y p
    (with (c) ((snd e) ((fst e) y))
      (line i (hcomp A k
        (((rev i) (fst (at ((snd c) (pair x p)) k)))
         (i (fst (at ((snd c) (pair y (line j ((fst e) y)))) k))))
        (fst (fst c)))))))

(def (uaProjectBeta l)
  (pi (A (U l)) (B (U l)) (e (Equiv A B)) (x A) (y B)
      (q (Path B ((fst e) x) y))
    (Path (Path B ((fst e) x) y)
      ((@ uaProject l) A B e x y ((@ uaLine l) A B e x y q)) q))
  (lam A B e x y q (line j q)))

(def (uaProjectEta l)
  (pi (A (U l)) (B (U l)) (e (Equiv A B)) (x A) (y B)
      (p (PathP i (at ((@ ua l) A B e) i) x y))
    (Path (PathP i (at ((@ ua l) A B e) i) x y)
      ((@ uaLine l) A B e x y ((@ uaProject l) A B e x y p)) p))
  (lam A B e x y p
    (with (q) ((@ uaProject l) A B e x y p)
      ((@ equivInjective l l) (PathP i (at ((@ ua l) A B e) i) x y) (Path B ((fst e) x) y)
        ((@ uaPaths l) A B e x y) ((@ uaLine l) A B e x y q) p (line j q)))))

-- Lift a commuting square of endomorphisms over the universe path.
-- On the first face correct g (e x) back to e (f x).
(def (uaEndo l)
  (pi (A (U l)) (B (U l)) (e (Equiv A B)) (f (-> A A)) (g (-> B B))
      (h (pi (x A) (Path B ((fst e) (f x)) (g ((fst e) x)))))
    (PathP i (-> (at ((@ ua l) A B e) i) (at ((@ ua l) A B e) i)) f g))
  (lam A B e f g h
    (line i (lam x
      (glue
        (hcomp B j (((rev i) (at (h x) (rev j))) (i (g x)))
          (g (unglue (Glue B ((rev i) A e) (i B ((@ idEquiv l) B))) x)))
        ((rev i) (f x)) (i (g x)))))))
