-- Equivalences have contractible fibers. All definitions are terms.
(def (identity l)
  (pi (A (U l)) (-> A A))
  (lam A x x))

(def (idEquiv l)
  (pi (A (U l)) (Equiv A A))
  (lam A
    (pair ((@ identity l) A)
      (lam y
        (pair (pair y (line i y))
          (lam z
            (line i
              (pair (at (snd z) (rev i))
                (line j (at (snd z) (join (rev i) j)))))))))))

(def (ua l)
  (pi (A (U l)) (B (U l)) (e (Equiv A B)) (Path (U l) A B))
  (lam A B e
    (line i (Glue B ((rev i) A e) (i B ((@ idEquiv l) B))))))

-- The canonical map sends a path to transport. Contractibility moves
-- backwards from the identity at the right endpoint.
(def (pathToEquiv l)
  (pi (A (U l)) (B (U l)) (p (Path (U l) A B)) (Equiv A B))
  (lam A B p
    (with (move i)
      (ann (-> (at p i) B) (lam x (transp j (at p (join i j)) i x)))
      (pair (move 0)
        (transp k (IsEquiv (at p (rev k)) B (move (rev k)))
          0 (snd ((@ idEquiv l) B)))))))

-- Crossing both Glue faces leaves one constant transport in B.
(def (uaBeta l)
  (pi (A (U l)) (B (U l)) (e (Equiv A B)) (x A)
    (Path B (transport ((@ ua l) A B e) x) ((fst e) x)))
  (lam A B e x (line i (transp j B i ((fst e) x)))))

-- On the third face, use the remaining segment of the given path.
-- Its left end is pathToEquiv and its right end is the identity.
(def (uaEta l)
  (pi (A (U l)) (B (U l)) (p (Path (U l) A B))
    (Path (Path (U l) A B) ((@ ua l) A B ((@ pathToEquiv l) A B p)) p))
  (lam A B p
    (with (move i)
      (ann (-> (at p i) B) (lam x (transp j (at p (join i j)) i x)))
      (with (segment i)
        (pair (move i)
          (transp k
            (IsEquiv (at p (join i (rev k))) B (move (join i (rev k))))
            i (snd ((@ idEquiv l) B))))
        (line j i
          (Glue B
            ((rev i) A ((@ pathToEquiv l) A B p))
            (i B ((@ idEquiv l) B))
            (j (at p i) (segment i))))))))

-- A contraction fills any compatible boundary. Move every side out
-- from the first center and take the lid of the resulting box.
(def (contrPath l)
  (pi (A (U l)) (u (Contr A)) (v (Contr A)) (Path (Contr A) u v))
  (lam A u v
    (with (center i) (at ((snd u) (fst v)) i)
      (line i
        (pair (center i)
          (lam z
            (line j
              (hcomp A k
                (((rev i) (at ((snd u) (at ((snd u) z) j)) k))
                 (i       (at ((snd u) (at ((snd v) z) j)) k))
                 ((rev j) (at ((snd u) (center i)) k))
                 (j       (at ((snd u) z) k)))
                (fst u)))))))))

(def (isEquivPath k l)
  (pi (A (U k)) (B (U l)) (f (-> A B))
      (s (IsEquiv A B f)) (t (IsEquiv A B f))
    (Path (IsEquiv A B f) s t))
  (lam A B f s t
    (line i (lam y
      (at ((@ contrPath (max k l)) (Fiber A B f y) (s y) (t y)) i)))))

-- Lift each end to the intermediate fiber. There the two proofs are
-- joined by isEquivPath. Its diagonal has the prescribed endpoints.
(def (equivPath k l)
  (pi (A (U k)) (B (U l)) (s (Equiv A B)) (t (Equiv A B))
      (p (Path (-> A B) (fst s) (fst t)))
    (Path (Equiv A B) s t))
  (lam A B s t p
    (with (P i) (IsEquiv A B (at p i))
      (line i
        (pair (at p i)
          (at ((@ isEquivPath k l) A B (at p i)
                (transp j (P (meet i j)) (rev i) (snd s))
                (transp j (P (join i (rev j))) i (snd t)))
              i))))))

(def (uaSection l)
  (pi (A (U l)) (B (U l)) (e (Equiv A B))
    (Path (Equiv A B) ((@ pathToEquiv l) A B ((@ ua l) A B e)) e))
  (lam A B e
    ((@ equivPath l l) A B ((@ pathToEquiv l) A B ((@ ua l) A B e)) e
      (line i (lam x (at ((@ uaBeta l) A B e x) i))))))

-- Convert homotopy inverse data into a contraction of every fiber.
-- For z = (x,p) over y the two paths to y give paths out of g y
-- after applying g and correcting their other endpoints by eta.
-- The roof joins those corrected paths. Undo the corrections on the
-- boundary, apply f, then use eps on all four sides in B.
(def (isoToEquiv l m)
  (pi (A (U l)) (B (U m)) (f (-> A B)) (g (-> B A))
      (eta (pi (x A) (Path A (g (f x)) x)))
      (eps (pi (y B) (Path B (f (g y)) y)))
    (Equiv A B))
  (lam A B f g eta eps
    (pair f
      (lam y
        (pair (pair (g y) (eps y))
          (lam z
            (with (left j t)
              (hfill A k
                (((rev j) (at (eta (g y)) k)) (j (g y)))
                (g (at (eps y) j)) t)
            (with (right j t)
              (hfill A k
                (((rev j) (at (eta (fst z)) k)) (j (g y)))
                (g (at (snd z) j)) t)
            (with (roof i j)
              (hfill A k
                (((rev i) (left (rev k) 1)) (i (right (rev k) 1)))
                (g y) (rev j))
            (with (square i j)
              (hcomp A k
                (((rev i) (left j (rev k)))
                 (i       (right j (rev k)))
                 ((rev j) (at (eta (roof i 0)) (rev k)))
                 (j       (g y)))
                (roof i j))
            (line i
              (pair (roof i 0)
                (line j
                  (hcomp B k
                    (((rev i) (at (eps (at (eps y) j)) k))
                     (i       (at (eps (at (snd z) j)) k))
                     ((rev j) (at (eps (f (roof i 0))) k))
                     (j       (at (eps y) k)))
                    (f (square i j))))))))))))))))

-- This is the ordinary equivalence of types, retaining all higher
-- paths. Neither side is quotiented or assumed to be a set.
(def (univalence l)
  (pi (A (U l)) (B (U l))
    (Equiv (Path (U l) A B) (Equiv A B)))
  (lam A B
    ((@ isoToEquiv (+ l 1) l) (Path (U l) A B) (Equiv A B)
      ((@ pathToEquiv l) A B) ((@ ua l) A B)
      ((@ uaEta l) A B) ((@ uaSection l) A B))))

(def (univalenceProof l)
  (pi (A (U l)) (B (U l))
    (IsEquiv (Path (U l) A B) (Equiv A B) ((@ pathToEquiv l) A B)))
  (lam A B (snd ((@ univalence l) A B))))

-- A composite of paths in a universe is itself a computed type.
(def (compose l)
  (pi (A (U l)) (x A) (y A) (z A)
      (p (Path A x y)) (q (Path A y z)) (Path A x z))
  (lam A x y z p q (line i
    (hcomp A k (((rev i) x) (i (at q k))) (at p i)))))

-- Transport over a composite computes up to the residual transport
-- in the starting type. Varying that extent gives the path.
(def (transportCompose l)
  (pi (A (U l)) (B (U l)) (C (U l))
      (p (Path (U l) A B)) (q (Path (U l) B C)) (x A)
    (Path C (transport ((@ compose (+ l 1)) (U l) A B C p q) x)
            (transport q (transport p x))))
  (lam A B C p q x (line i (transport q (transport p (transp j A i x))))))
