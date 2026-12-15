(use univalence)

-- Integers with one zero. The constructor neg n represents -(1+n).
(hit Nat ()
  (zero ())
  (suc ((n self))))
(hit Int ()
  (pos ((n Nat)))
  (neg ((n Nat))))

(def next (-> Int Int)
  (lam z (ind Int (x Int) z
    (pos n (pos (suc n)))
    (neg n (ind Nat (x Int) n (zero (pos zero)) (suc m h (neg m)))))))
(def prev (-> Int Int)
  (lam z (ind Int (x Int) z
    (pos n (ind Nat (x Int) n (zero (neg zero)) (suc m h (pos m))))
    (neg n (neg (suc n))))))
(def cancelNext (pi (z Int) (Path Int (prev (next z)) z))
  (lam z (ind Int (x (Path Int (prev (next x)) x)) z
    (pos n (line i (pos n)))
    (neg n (ind Nat (k (Path Int (prev (next (neg k))) (neg k))) n
      (zero (line i (neg zero)))
      (suc m h (line i (neg (suc m)))))))))
(def cancelPrev (pi (z Int) (Path Int (next (prev z)) z))
  (lam z (ind Int (x (Path Int (next (prev x)) x)) z
    (pos n (ind Nat (k (Path Int (next (prev (pos k))) (pos k))) n
      (zero (line i (pos zero)))
      (suc m h (line i (pos (suc m))))))
    (neg n (line i (neg n))))))

-- Univalence turns the shift equivalence into a family on the circle.
(data Circle (base) (loop (i base base)))
(def Omega (U 0) (Path Circle base base))
(def still Omega (line i base))
(def ccw Omega (line i (loop i)))
(def cw Omega (line i (loop (rev i))))
(def shift (Equiv Int Int)
  ((@ isoToEquiv 0 0) Int Int next prev cancelNext cancelPrev))
(def orbit (Path (U 0) Int Int) ((@ ua 0) Int Int shift))
(def cover (-> Circle (U 0))
  (lam x (elim Circle (y (U 0)) x (base Int) (loop i (at orbit i)))))
(def encode (pi (x Circle) (p (Path Circle base x)) (cover x))
  (lam x p (transp i (cover (at p i)) 0 (pos zero))))
(def winding (-> Omega Int) (encode base))
(def append (-> Omega Omega Omega)
  ((@ compose 0) Circle base base base))

(same Int (winding ccw) (pos (suc zero)))
(same Int (winding cw) (neg zero))
(same Int (winding (append ccw cw)) (pos zero))
(same Int (winding (append (append ccw ccw) ccw)) (pos (suc (suc (suc zero)))))
(same Int (winding (append cw cw)) (neg (suc zero)))

-- Iterate either direction, then fold over all integers.
(def times (-> Omega Nat Omega)
  (lam p n (ind Nat (k Omega) n (zero still) (suc m h (append h p)))))
(def power (-> Int Omega)
  (lam z (ind Int (x Omega) z
    (pos n (times ccw n))
    (neg n (times cw (suc n))))))

-- The shift computes even when the starting loop is a variable.
(same (-> Omega Int)
  (lam p (winding (append p ccw)))
  (lam p (next (winding p))))
(same (-> Omega Int)
  (lam p (winding (append p cw)))
  (lam p (prev (winding p))))

(def countPower (pi (z Int) (Path Int (winding (power z)) z))
  (lam z (ind Int (x (Path Int (winding (power x)) x)) z
    (pos n (ind Nat (k (Path Int (winding (power (pos k))) (pos k))) n
      (zero (line i (pos zero)))
      (suc m h (line i (next (at h i))))))
    (neg n (ind Nat (k (Path Int (winding (power (neg k))) (neg k))) n
      (zero (line i (neg zero)))
      (suc m h (line i (prev (at h i)))))))))

-- Slide the right endpoint of a power once around the circle.
-- At negative powers run the reverse filler backwards.
(def step (pi (z Int)
    (PathP i (Path Circle base (loop i)) (power z) (power (next z))))
  (lam z
    (ind Int (x (PathP i (Path Circle base (loop i)) (power x) (power (next x)))) z
      (pos n (line i j
        (hfill Circle k (((rev j) base) (j (loop k))) (at (times ccw n) j) i)))
      (neg n (ind Nat (m
          (PathP i (Path Circle base (loop i)) (power (neg m)) (power (next (neg m))))) n
        (zero (line i j
          (hfill Circle k (((rev j) base) (j (loop (rev k)))) base (rev i))))
        (suc m h (line i j
          (hfill Circle k (((rev j) base) (j (loop (rev k))))
            (at (times cw (suc m)) j) (rev i)))))))))

-- Pull a code back to the initial fiber. The resulting step ends
-- at next (prev z), so correct the far side by the inverse law.
(def decode (pi (x Circle) (-> (cover x) (Path Circle base x)))
  (lam x (elim Circle (y (-> (cover y) (Path Circle base y))) x
    (base power)
    (loop i (lam z
      (hcomp (Path Circle base (loop i)) j
        (((rev i) (power z))
         (i (power (at (cancelPrev z) j))))
        (at (step (transp k (cover (loop (meet i (rev k)))) (rev i) z)) i)))))))

-- Vary the endpoint of an arbitrary path from base along the path
-- itself. The remaining goal at the constant path is reflexivity.
(def decodeEncode (pi (x Circle) (p (Path Circle base x))
    (Path (Path Circle base x) (decode x (encode x p)) p))
  (lam x p
    (with (start k) (ann (Path Circle base (at p k)) (line j (at p (meet k j))))
      (transp k
        (Path (Path Circle base (at p k))
          (decode (at p k) (encode (at p k) (start k))) (start k))
        0 (line i j base)))))

(def classification (Equiv Omega Int)
  ((@ isoToEquiv 0 0) Omega Int winding power (decodeEncode base) countPower))
(def loopSpace (Path (U 0) Omega Int)
  ((@ ua 0) Omega Int classification))
(same Int (transport loopSpace (append cw (append cw ccw))) (neg zero))
(same Omega (transp k (at loopSpace (rev k)) 0 (pos (suc (suc zero))))
  (append (append still ccw) ccw))

-- Every point of the total space can be reached from the origin.
-- Lift decode x z from zero, then correct its endpoint in the fiber.
(def roundTrip (-> Circle (U 0))
  (lam x (pi (z (cover x)) (Path (cover x) (encode x (decode x z)) z))))
(def encodeDecode (pi (x Circle) (roundTrip x))
  (lam x z ((transp i (roundTrip (at (decode x z) i)) 0 countPower) z)))
(def total (U 0) (sigma (x Circle) (cover x)))
(def origin total (pair base (pos zero)))
(def lift (pi (x Circle) (p (Path Circle base x))
    (Path total origin (pair x (encode x p))))
  (lam x p (line i (pair (at p i)
    (transp j (cover (at p (meet i j))) (rev i) (pos zero))))))
(def universalCover (Contr total)
  (pair origin (lam u
    ((@ compose 0) total origin (pair (fst u) (encode (fst u) (decode (fst u) (snd u)))) u
      (lift (fst u) (decode (fst u) (snd u)))
      (line i (pair (fst u) (at (encodeDecode (fst u) (snd u)) i)))))))

-- Repeated shifts give the usual signed addition. Appending any
-- loop adds its winding number to the current one.
(def iterate (-> (-> Int Int) Int Nat Int)
  (lam f a n (ind Nat (k Int) n (zero a) (suc m h (f h)))))
(def add (-> Int Int Int)
  (lam a b (ind Int (z Int) b
    (pos n (iterate next a n))
    (neg n (iterate prev a (suc n))))))
(def walk (-> Omega Int Int)
  (lam p a (transp i (cover (at p i)) 0 a)))
(def walkPower (pi (a Int) (b Int) (Path Int (walk (power b) a) (add a b)))
  (lam a b (ind Int (z (Path Int (walk (power z) a) (add a z))) b
    (pos n (ind Nat (k (Path Int (walk (power (pos k)) a) (add a (pos k)))) n
      (zero (line i a))
      (suc m h (line i (next (at h i))))))
    (neg n (ind Nat (k (Path Int (walk (power (neg k)) a) (add a (neg k)))) n
      (zero (line i (prev a)))
      (suc m h (line i (prev (at h i)))))))))
(def windingAppend (pi (p Omega) (q Omega)
    (Path Int (winding (append p q)) (add (winding p) (winding q))))
  (lam p q
    ((@ compose 0) Int (winding (append p q)) (walk (power (winding q)) (winding p))
        (add (winding p) (winding q))
      (line i (walk (at (decodeEncode base q) (rev i)) (winding p)))
      (walkPower (winding p) (winding q)))))
(check (Path Int (winding (append cw ccw)) (pos zero)) (windingAppend cw ccw))

-- A constructor comparison returns a proposition and a way of
-- turning a witness into a path. Matching signs compare magnitudes.
(use sets)
(data Empty)
(data Unit (unit))
(def Code (pi (A (U 0)) (x A) (y A) (U 1))
  (lam A x y
    (sigma (C (U 0)) (h (pi (u C) (v C) (Path C u v))) (-> C (Path A x y)))))
(def matchPoint (pi (A (U 0)) (x A) (Code A x x))
  (lam A x (pair Unit (pair
    (lam u v (elim Unit (a (Path Unit a v)) u
      (unit (elim Unit (b (Path Unit unit b)) v (unit (line i unit))))))
    (lam u (line i x))))))
(def mismatch (pi (A (U 0)) (x A) (y A) (Code A x y))
  (lam A x y (pair Empty (pair
    (lam u v (elim Empty (a (Path Empty a v)) u))
    (lam u (elim Empty (a (Path A x y)) u))))))
(def mapCode (pi (A (U 0)) (B (U 0)) (f (-> A B)) (x A) (y A)
    (-> (Code A x y) (Code B (f x) (f y))))
  (lam A B f x y c (pair (fst c)
    (pair (fst (snd c)) (lam u (line i (f (at ((snd (snd c)) u) i))))))))
(def natCode (pi (x Nat) (y Nat) (Code Nat x y))
  (lam x (ind Nat (a (pi (b Nat) (Code Nat a b))) x
    (zero (lam y (ind Nat (b (Code Nat zero b)) y
      (zero (matchPoint Nat zero))
      (suc n h (mismatch Nat zero (suc n))))))
    (suc m ih (lam y (ind Nat (b (Code Nat (suc m) b)) y
      (zero (mismatch Nat (suc m) zero))
      (suc n h (mapCode Nat Nat (lam k (suc k)) m n (ih n)))))))))
(def natRefl (pi (m Nat) (fst (natCode m m)))
  (lam m (ind Nat (k (fst (natCode k k))) m (zero unit) (suc n h h))))
(def intCode (pi (x Int) (y Int) (Code Int x y))
  (lam x y (ind Int (a (Code Int a y)) x
    (pos m (ind Int (b (Code Int (pos m) b)) y
      (pos n (mapCode Nat Int (lam k (pos k)) m n (natCode m n)))
      (neg n (mismatch Int (pos m) (neg n)))))
    (neg m (ind Int (b (Code Int (neg m) b)) y
      (pos n (mismatch Int (neg m) (pos n)))
      (neg n (mapCode Nat Int (lam k (neg k)) m n (natCode m n))))))))
(def intSet ((@ IsSet 0) Int)
  ((@ isSetByCodes 0 0) Int (lam x y (fst (intCode x y)))
    (lam x (ind Int (a (fst (intCode a a))) x (pos n (natRefl n)) (neg n (natRefl n))))
    (lam x y (fst (snd (intCode x y))))
    (lam x y (snd (snd (intCode x y))))))

-- Carry sethood back along the univalent classification.
(def loopSet ((@ IsSet 0) Omega)
  (transp i ((@ IsSet 0) (at loopSpace (rev i))) 0 intSet))

-- The usual set-truncated fundamental group has the same elements.
(def Pi1 (U 0) ((@ SetTrunc 0) Omega))
(def project (-> Omega Pi1) (lam p ((@ embed 0) Omega p)))
(def forget (-> Pi1 Omega) ((@ recSet 0 0) Omega Omega loopSet ((@ identity 0) Omega)))
(def restore (pi (z Pi1) (Path Pi1 (project (forget z)) z))
  ((@ indSetProp 0 0) Omega
    (lam z (Path Pi1 (project (forget z)) z))
    (lam z ((@ truncSet 0) Omega (project (forget z)) z))
    (lam p (line i (project p)))))
(def read (-> Pi1 Int) (lam z (winding (forget z))))
(def write (-> Int Pi1) (lam n (project (power n))))
(def fundamentalGroup (Equiv Pi1 Int)
  ((@ isoToEquiv 0 0) Pi1 Int read write
    (lam z ((@ compose 0) Pi1 (write (read z)) (project (forget z)) z
      (line i (project (at (decodeEncode base (forget z)) i))) (restore z)))
    countPower))
(def product (-> Pi1 Pi1 Pi1) (lam a b (project (append (forget a) (forget b)))))
(def productLaw (pi (a Pi1) (b Pi1)
    (Path Int (read (product a b)) (add (read a) (read b))))
  (lam a b (windingAppend (forget a) (forget b))))
(same Int ((fst fundamentalGroup) (product (project cw) (project cw))) (neg (suc zero)))
(check (Path Int (read (product (project ccw) (project cw))) (pos zero))
  (productLaw (project ccw) (project cw)))
