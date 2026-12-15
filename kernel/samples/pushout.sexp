(use universal)

-- The suspension of a two-element type as a pushout.
(data One (unit))
(data Bit (off) (on))
(data Circle (base) (loop (i base base)))
(def point (-> Bit One) (lam x unit))
(def susp (U 0) ((@ Pushout 0 0 0) One One Bit point point))
(def north susp ((@ inl 0 0 0) One One Bit point point unit))
(def south susp ((@ inr 0 0 0) One One Bit point point unit))
(def meridian (-> Bit (Path susp north south))
  (lam b (line i ((@ push 0 0 0) One One Bit point point b i))))
(def out (-> susp Circle)
  ((@ glueMap 0 0 0 0) One One Bit point point Circle (lam x base) (lam x base)
    (lam b (elim Bit (w (Path Circle base base)) b
      (off (line i base)) (on (line i (loop i)))))))
(same (Path Circle base base) (line i (out (at (meridian on) i))) (line i (loop i)))
(same (Path Circle base base) (line i (out (at (meridian off) i))) (line i base))

-- Choose the northern point and return along the other meridian.
(def winding (Path susp north north)
  ((@ compose 0) susp north south north
    (meridian on) (line i (at (meridian off) (rev i)))))
(def back (-> Circle susp)
  (lam z (elim Circle (x susp) z
    (base north) (loop i (at winding i)))))
(def outBack (pi (x Circle) (Path Circle (out (back x)) x))
  (lam x (elim Circle (w (Path Circle (out (back w)) w)) x
    (base (line j base))
    (loop i (line j (hfill Circle k (((rev i) base) (i base)) (loop i) (rev j)))))))

-- The right edge of both squares runs along the off meridian.
(def square (pi (b Bit)
    (PathP i (Path susp (back (out (at (meridian b) i))) (at (meridian b) i))
      (line j north) (meridian off)))
  (lam b (elim Bit (u
      (PathP i (Path susp (back (out (at (meridian u) i))) (at (meridian u) i))
        (line j north) (meridian off))) b
    (off (line i j (at (meridian off) (meet i j))))
    (on (line i j
      (hfill susp k (((rev i) north) (i (at (meridian off) (rev k))))
        (at (meridian on) i) (rev j)))))))
(def backOut (pi (x susp) (Path susp (back (out x)) x))
  (lam x (ind ((@ Pushout 0 0 0) One One Bit point point)
      (w (Path susp (back (out w)) w)) x
    (inl u (elim One (z (Path susp north ((@ inl 0 0 0) One One Bit point point z)))
      u (unit (line j north))))
    (inr u (elim One (z (Path susp north ((@ inr 0 0 0) One One Bit point point z)))
      u (unit (meridian off))))
    (push b i (at (square b) i)))))

(def suspensionEquiv (Equiv susp Circle)
  ((@ isoToEquiv 0 0) susp Circle out back backOut outBack))
(def suspensionPath (Path (U 0) susp Circle)
  ((@ ua 0) susp Circle suspensionEquiv))
(eval Circle (transport suspensionPath south))
(same susp (transp i (at suspensionPath (rev i)) 0 base) north)
(same (Path Circle base base)
  (line i (transport suspensionPath (at (meridian on) i)))
  (line i (loop i)))

-- A canonical path between a function type and its cocone data.
(def choices (U 0) ((@ Cocone 0 0 0 0) One One Bit point point Circle))
(def classify (Equiv (-> susp Circle) choices)
  ((@ pushoutUniversal 0 0 0 0) One One Bit point point Circle))
(def given choices ((fst classify) out))
(same (Path Circle base base) ((snd (snd given)) on) (line i (loop i)))
(def classificationPath (Path (U 0) (-> susp Circle) choices)
  ((@ ua 0) (-> susp Circle) choices classify))
(eval Circle ((fst (transport classificationPath out)) unit))
