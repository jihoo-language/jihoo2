(use universal)

-- Hubs indexed by the circle present the set truncation.
(data Circle (base) (loop (i base base)))
(def (N l) (pi (A (U l)) (U l))
  (lam A ((@ Hubs 0 l) Circle A)))
(def (point l) (pi (A (U l)) (-> A ((@ N l) A)))
  (lam A a ((@ incH 0 l) Circle A a)))

-- First fill a free loop by the hub of its classifying map.
-- The left edge lies at the hub. Move the three remaining edges
-- along the spoke at base to obtain a based contraction.
(def (contract l) (pi (A (U l)) (x ((@ N l) A)) (p (Path ((@ N l) A) x x))
    (Path (Path ((@ N l) A) x x) (line j x) p))
  (lam A x p
    (with (f) (ann (-> Circle ((@ N l) A))
      (lam t (elim Circle (v ((@ N l) A)) t
        (base x) (loop j (at p j)))))
    (with (ray k) ((@ spoke 0 l) Circle A base f k)
      (line i j
        (hcomp ((@ N l) A) k
          (((rev i) (ray k))
           (i (at p j))
           ((rev j) (ray (join i k)))
           (j (ray (join i k))))
          ((@ spoke 0 l) Circle A (loop j) f i)))))))

-- Path induction reduces two parallel paths to two loops.
(def (hubsSet l) (pi (A (U l)) ((@ IsSet l) ((@ N l) A)))
  (lam A x y p q
    (with (X) ((@ N l) A)
      ((transp i
        (pi (r (Path X x (at p i)))
          (Path (Path X x (at p i)) (line j (at p (meet i j))) r))
        0 ((@ contract l) A x)) q))))

-- In a set B, evaluation at base witnesses that B is Circle-local.
(def (circleLocal l)
  (pi (B (U l)) (set ((@ IsSet l) B)) ((@ IsLocal 0 l) Circle B))
  (lam B set
    (snd ((@ isoToEquiv l l) B (-> Circle B)
      ((@ constantMap 0 l) Circle B) (lam f (f base))
      (lam x (line i x))
      (lam f (line i (lam t
        (at (elim Circle (v (Path B (f base) (f v))) t
          (base (line k (f base)))
          (loop j (line k
            (at (set (f base) (f base) (line u (f base)) (line u (f (loop u)))) k j)))) i))))))))

(def (toSet l) (pi (A (U l)) (-> ((@ N l) A) ((@ SetTrunc l) A)))
  (lam A
    ((@ extendHubs 0 l l) Circle A ((@ SetTrunc l) A)
      ((@ circleLocal l) ((@ SetTrunc l) A) ((@ truncSet l) A))
      (lam x ((@ embed l) A x)))))
(def (toHubs l) (pi (A (U l)) (-> ((@ SetTrunc l) A) ((@ N l) A)))
  (lam A
    ((@ recSet l l) A ((@ N l) A) ((@ hubsSet l) A) ((@ point l) A))))

(def (restoreSet l)
  (pi (A (U l)) (x ((@ SetTrunc l) A))
    (Path ((@ SetTrunc l) A) ((@ toSet l) A ((@ toHubs l) A x)) x))
  (lam A
    ((@ indSetProp l l) A
      (lam x (Path ((@ SetTrunc l) A) ((@ toSet l) A ((@ toHubs l) A x)) x))
      (lam x ((@ truncSet l) A ((@ toSet l) A ((@ toHubs l) A x)) x))
      (lam a (line i ((@ embed l) A a))))))

-- The round trip and the identity belong to the same fiber of
-- restriction to the generators. Connect them through its center.
(def (restoreHubs l)
  (pi (A (U l)) (x ((@ N l) A))
    (Path ((@ N l) A) ((@ toHubs l) A ((@ toSet l) A x)) x))
  (lam A x
    (with (H) ((@ N l) A)
    (with (R) ((@ hubsUniversal 0 l l) Circle A H ((@ hubsLocal 0 l) Circle base A))
    (with (F) (Fiber (-> H H) (-> A H) (fst R) ((@ point l) A))
    (with (c) ((snd R) ((@ point l) A))
    (with (left) (ann F
      (pair (lam z ((@ toHubs l) A ((@ toSet l) A z))) (line i ((@ point l) A))))
    (with (right) (ann F (pair (lam z z) (line i ((@ point l) A))))
      (line i
        ((fst (at ((@ compose l) F left (fst c) right
          (line j (at ((snd c) left) (rev j))) ((snd c) right)) i)) x))))))))))

(def (comparison l)
  (pi (A (U l)) (Equiv ((@ N l) A) ((@ SetTrunc l) A)))
  (lam A ((@ isoToEquiv l l) ((@ N l) A) ((@ SetTrunc l) A)
    ((@ toSet l) A) ((@ toHubs l) A) ((@ restoreHubs l) A) ((@ restoreSet l) A))))

-- Transport across the universe path in both directions.
(data Bit (off) (on))
(def change (Path (U 0) ((@ N 0) Bit) ((@ SetTrunc 0) Bit))
  ((@ ua 0) ((@ N 0) Bit) ((@ SetTrunc 0) Bit) ((@ comparison 0) Bit)))
(same ((@ SetTrunc 0) Bit)
  (transport change ((@ point 0) Bit on))
  ((@ embed 0) Bit on))
(same ((@ N 0) Bit)
  (transp i (at change (rev i)) 0 ((@ embed 0) Bit off))
  ((@ point 0) Bit off))

-- Compute on a whole square. As the endpoint runs around Circle,
-- the spokes map to the square constructor of the set truncation.
(def S (U 0) ((@ SetTrunc 0) Circle))
(def dot S ((@ embed 0) Circle base))
(def image (Path S dot dot) (line j ((@ embed 0) Circle (loop j))))
(def plain (Path S dot dot) (line j dot))
(def square (U 0) (Path (Path S dot dot) plain image))
(same square
  (line i j ((@ toSet 0) Circle
    ((@ spoke 0 0) Circle Circle (loop j) ((@ point 0) Circle) i)))
  (line i j ((@ unique 0) Circle dot dot plain image i j)))
(same S ((@ toSet 0) Circle ((@ hub 0 0) Circle Circle ((@ point 0) Circle))) dot)
