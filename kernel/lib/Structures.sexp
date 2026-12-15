-- A structure consists of a carrier and the data attached to it.
(def (Structure l m)
  (pi (S (-> (U l) (U m))) (U (max (+ l 1) m)))
  (lam S (sigma (X (U l)) (S X))))

-- R describes preservation of the chosen data by an equivalence.
(def (Preservation l m n)
  (pi (S (-> (U l) (U m))) (U (max (max (+ l 1) m) (+ n 1))))
  (lam S (pi (X (U l)) (Y (U l)) (e (Equiv X Y)) (x (S X)) (y (S Y)) (U n))))

(def (StructuredEquiv l m n)
  (pi (S (-> (U l) (U m))) (R ((@ Preservation l m n) S))
      (a ((@ Structure l m) S)) (b ((@ Structure l m) S)) (U (max l n)))
  (lam S R a b (sigma (e (Equiv (fst a) (fst b)))
    (R (fst a) (fst b) e (snd a) (snd b)))))

-- Fix a structure and the identity on its carrier. There should be
-- a contractible space of targets with preservation data.
(def (Standard l m n)
  (pi (S (-> (U l) (U m))) (R ((@ Preservation l m n) S)) (U (max (+ l 1) (max m n))))
  (lam S R (pi (X (U l)) (x (S X))
    (Contr (sigma (y (S X)) (R X X ((@ idEquiv l) X) x y))))))

-- Use equivalence induction to replace the identity by any carrier map.
(def (changeTarget l m n)
  (pi (S (-> (U l) (U m))) (R ((@ Preservation l m n) S)) (c ((@ Standard l m n) S R))
      (X (U l)) (x (S X)) (Y (U l)) (e (Equiv X Y))
    (Contr (sigma (y (S Y)) (R X Y e x y))))
  (lam S R c X x
    ((@ equivJ l (max m n)) X
      (lam Y e (Contr (sigma (y (S Y)) (R X Y e x y)))) (c X x))))

-- Pair the carrier with its equivalence first. This gives a family of
-- contractible types over a contractible base. Then regroup the pairs.
(def (structuredTargets l m n)
  (pi (S (-> (U l) (U m))) (R ((@ Preservation l m n) S)) (c ((@ Standard l m n) S R))
      (a ((@ Structure l m) S))
    (Contr (sigma (b ((@ Structure l m) S)) ((@ StructuredEquiv l m n) S R a b))))
  (lam S R c a
    (with (X) (fst a)
    (with (x) (snd a)
    (with (T) ((@ Targets l) X)
    (with (F) (ann (-> T (U (max m n)))
      (lam t (sigma (y (S (fst t))) (R X (fst t) (snd t) x y))))
    (with (h) ((@ contrSigma (+ l 1) (max m n)) T F ((@ targetsContr l) X)
      (lam t ((@ changeTarget l m n) S R c X x (fst t) (snd t))))
    (with (group)
      (ann (-> (sigma (t T) (F t))
            (sigma (b ((@ Structure l m) S)) ((@ StructuredEquiv l m n) S R a b)))
        (lam z (pair (pair (fst (fst z)) (fst (snd z))) (pair (snd (fst z)) (snd (snd z))))))
      (pair (group (fst h)) (lam z
        (with (w) (pair (pair (fst (fst z)) (fst (snd z))) (pair (snd (fst z)) (snd (snd z))))
          (line i (group (at ((snd h) w) i))))))))))))))

-- Any uniform construction of a path from a structured equivalence
-- is itself an equivalence. Its forward map is the given construction.
(def (structureIdentity l m n)
  (pi (S (-> (U l) (U m))) (R ((@ Preservation l m n) S)) (c ((@ Standard l m n) S R))
      (a ((@ Structure l m) S))
      (make (pi (b ((@ Structure l m) S)) (-> ((@ StructuredEquiv l m n) S R a b)
        (Path ((@ Structure l m) S) a b))))
      (b ((@ Structure l m) S))
    (Equiv ((@ StructuredEquiv l m n) S R a b) (Path ((@ Structure l m) S) a b)))
  (lam S R c a
    (with (T) ((@ Structure l m) S)
      (with (I) ((@ StructuredEquiv l m n) S R a)
        ((@ fiberEquiv (max (+ l 1) m) (max l n) (max (+ l 1) m))
          T I (lam b (Path T a b))
          ((@ structuredTargets l m n) S R c a) ((@ basedContr (max (+ l 1) m)) T a))))))

-- Algebras with a seed and one endomorphism per input. The carrier
-- can have nontrivial higher paths and the actions need not commute.
(def (Operations k l)
  (pi (A (U k)) (X (U l)) (U (max k l)))
  (lam A X (sigma (seed X) (-> A X X))))
(def (Algebra k l)
  (pi (A (U k)) (U (max k (+ l 1))))
  (lam A ((@ Structure l (max k l)) ((@ Operations k l) A))))

(def (AlgebraLaws k l)
  (pi (A (U k))
    ((@ Preservation l (max k l) (max k l)) ((@ Operations k l) A)))
  (lam A X Y e u v
    (sigma (unit (Path Y ((fst e) (fst u)) (fst v)))
      (pi (a A) (x X) (Path Y ((fst e) ((snd u) a x)) ((snd v) a ((fst e) x)))))))

(def (AlgebraEquiv k l)
  (pi (A (U k)) (x ((@ Algebra k l) A)) (y ((@ Algebra k l) A)) (U (max k l)))
  (lam A ((@ StructuredEquiv l (max k l) (max k l))
    ((@ Operations k l) A) ((@ AlgebraLaws k l) A))))

-- At the identity, contract the seed and the action pointwise.
(def (algebraStandard k l)
  (pi (A (U k)) ((@ Standard l (max k l) (max k l))
    ((@ Operations k l) A) ((@ AlgebraLaws k l) A)))
  (lam A X u
    (pair (pair u (pair (line i (fst u)) (lam a x (line i ((snd u) a x)))))
      (lam z
        (with (p) (fst (snd z))
        (with (q) (snd (snd z))
          (line i (pair
            (pair (at p i) (lam a x (at (q a x) i)))
            (pair (line j (at p (meet i j))) (lam a x (line j (at (q a x) (meet i j)))))))))))))

-- The path on carriers is definitionally ua e. The preservation laws
-- lift the endpoints and each individual operation along it.
(def (algebraPath k l)
  (pi (A (U k)) (x ((@ Algebra k l) A)) (y ((@ Algebra k l) A))
    (-> ((@ AlgebraEquiv k l) A x y) (Path ((@ Algebra k l) A) x y)))
  (lam A x y m
    (with (e) (fst m)
    (with (seed) ((@ uaLine l) (fst x) (fst y) e (fst (snd x)) (fst (snd y)) (fst (snd m)))
      (line i
        (pair (at ((@ ua l) (fst x) (fst y) e) i)
          (pair (at seed i)
            (lam a (at ((@ uaEndo l) (fst x) (fst y) e
              ((snd (snd x)) a) ((snd (snd y)) a) ((snd (snd m)) a)) i)))))))))

(def (algebraIdentity k l)
  (pi (A (U k)) (x ((@ Algebra k l) A)) (y ((@ Algebra k l) A))
    (Equiv ((@ AlgebraEquiv k l) A x y) (Path ((@ Algebra k l) A) x y)))
  (lam A x
    ((@ structureIdentity l (max k l) (max k l))
      ((@ Operations k l) A) ((@ AlgebraLaws k l) A) ((@ algebraStandard k l) A) x
      ((@ algebraPath k l) A x))))
