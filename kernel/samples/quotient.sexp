(use universal)

(data Bit (off) (on))
(data One (unit))
(data Empty)

-- The identity code is a proposition for each pair of bits.
(def code (-> Bit Bit (U 0))
  (lam x y (elim Bit (u (U 0)) x
    (off (elim Bit (v (U 0)) y (off One) (on Empty)))
    (on  (elim Bit (v (U 0)) y (off Empty) (on One))))))

(def diagonal (pi (x Bit) (code x x))
  (lam x (elim Bit (u (code u u)) x (off unit) (on unit))))
(def prop (-> (U 0) (U 0)) (lam A (pi (x A) (y A) (Path A x y))))
(def oneProp (prop One)
  (lam x y (elim One (a (Path One a y)) x
    (unit (elim One (b (Path One unit b)) y (unit (line i unit)))))))
(def emptyProp (prop Empty) (lam x y (elim Empty (a (Path Empty a y)) x)))
(def codeProp (pi (x Bit) (y Bit) (prop (code x y)))
  (lam x y (elim Bit (a (prop (code a y))) x
    (off (elim Bit (b (prop (code off b))) y (off oneProp) (on emptyProp)))
    (on  (elim Bit (b (prop (code on b))) y (off emptyProp) (on oneProp))))))

(def encode (pi (x Bit) (y Bit) (-> (Path Bit x y) (code x y)))
  (lam x y p (transp i (code x (at p i)) 0 (diagonal x))))
(def decode (pi (x Bit) (y Bit) (-> (code x y) (Path Bit x y)))
  (lam x y (elim Bit (a (-> (code a y) (Path Bit a y))) x
    (off (elim Bit (b (-> (code off b) (Path Bit off b))) y
      (off (lam u (line i off)))
      (on (lam u (elim Empty (v (Path Bit off on)) u)))))
    (on (elim Bit (b (-> (code on b) (Path Bit on b))) y
      (off (lam u (elim Empty (v (Path Bit on off)) u)))
      (on (lam u (line i on))))))))

-- Based path induction along the prefixes of p.
(def decodeEncode (pi (x Bit) (y Bit) (p (Path Bit x y))
    (Path (Path Bit x y) (decode x y (encode x y p)) p))
  (lam x y p
    (with (prefix i) (ann (Path Bit x (at p i)) (line j (at p (meet i j))))
      (transp i (Path (Path Bit x (at p i))
        (decode x (at p i) (encode x (at p i) (prefix i))) (prefix i)) 0
        (elim Bit (z (Path (Path Bit z z)
          (decode z z (encode z z (line j z))) (line j z))) x
          (off (line i j off))
          (on  (line i j on)))))))

(def bitSet ((@ IsSet 0) Bit)
  (lam x y p q
    (with (copy) (ann (-> (Path Bit x y) (Path Bit x y)) (lam u (decode x y (encode x y u))))
      ((@ compose 0) (Path Bit x y) p (copy p) q
        (line i (at (decodeEncode x y p) (rev i)))
        ((@ compose 0) (Path Bit x y) (copy p) (copy q) q
          (line i (decode x y (at (codeProp x y (encode x y p) (encode x y q)) i)))
          (decodeEncode x y q))))))

-- Quotient four inputs by equality of their first component.
(def Pair (U 0) (sigma (x Bit) Bit))
(def byFirst (-> Pair Pair (U 0)) (lam x y (Path Bit (fst x) (fst y))))
(def Q (U 0) ((@ SetQuot 0 0) Pair byFirst))
(def pick (-> Bit Q)
  (lam x ((@ class 0 0) Pair byFirst (pair x off))))
(def read (-> Q Bit)
  ((@ recQuot 0 0 0) Pair byFirst Bit bitSet (lam x (fst x)) (lam x y r r)))
(def pickRead (pi (q Q) (Path Q (pick (read q)) q))
  ((@ indQuotProp 0 0 0) Pair byFirst (lam q (Path Q (pick (read q)) q))
    (lam q ((@ quotSet 0 0) Pair byFirst (pick (read q)) q))
    (lam z (line i ((@ rel 0 0) Pair byFirst (pair (fst z) off) z (line j (fst z)) i)))))
(def collapse (Equiv Q Bit)
  ((@ isoToEquiv 0 0) Q Bit read pick pickRead (lam b (line i b))))
(def simplify (Path (U 0) Q Bit) ((@ ua 0) Q Bit collapse))
(eval Bit (transport simplify ((@ class 0 0) Pair byFirst (pair on off))))
(eval Bit (transport simplify ((@ class 0 0) Pair byFirst (pair on on))))
(eval Bit (transport simplify ((@ class 0 0) Pair byFirst (pair off on))))
(same Q (transp i (at simplify (rev i)) 0 off) (pick off))
(same (Path Bit on on)
  (line i (read ((@ rel 0 0) Pair byFirst (pair on on) (pair on off) (line k on) i)))
  (line i on))

-- Set truncation gives an actual path from the image of the loop
-- to reflexivity. Its two endpoints remain distinct by computation.
(data Circle (base) (loop (i base base)))
(def S (U 0) ((@ SetTrunc 0) Circle))
(def star S ((@ embed 0) Circle base))
(def arc (Path S star star) (line i ((@ embed 0) Circle (loop i))))
(def plain (Path S star star) (line i star))
(def flatten (Path (Path S star star) arc plain)
  ((@ truncSet 0) Circle star star arc plain))
(same (Path S star star) (at flatten 0) arc)
(same (Path S star star) (at flatten 1) plain)

-- An eliminator must act on the whole square, including its interior.
(def constant (-> S Bit)
  ((@ recSet 0 0) Circle Bit bitSet (lam x on)))
(def idle (Path Bit on on) (line i on))
(same (Path (Path Bit on on) idle idle)
  (line i j (constant (at flatten i j)))
  (bitSet on on idle idle))

-- The universal equivalence really acts by restriction to classes.
(def classify ((@ Invariant 0 0 0) Pair byFirst Bit)
  ((fst ((@ quotUniversal 0 0 0) Pair byFirst Bit bitSet)) read))
(eval Bit ((fst classify) (pair on off)))
(same (Path Bit on on)
  ((snd classify) (pair on off) (pair on on) (line i on))
  (line i on))
