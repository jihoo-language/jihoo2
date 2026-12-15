(use univalence)
(data Bit (off) (on))
(data Circle (base) (loop (i base base)))
(def Triple (U 0) (sigma (x Bit) (y Bit) Bit))

-- Rotate the three inputs and then flip the last bit when both
-- controls are on. Give the proof for each operation separately.
(def rotate (-> Triple Triple)
  (lam t (pair (fst (snd t)) (pair (snd (snd t)) (fst t)))))
(def undo (-> Triple Triple)
  (lam t (pair (snd (snd t)) (pair (fst t) (fst (snd t))))))
(def rotation (Path (U 0) Triple Triple)
  ((@ ua 0) Triple Triple
    ((@ isoToEquiv 0 0) Triple Triple rotate undo
      (lam t (line i t)) (lam t (line i t)))))

(def flip (-> Bit Bit) (lam x (elim Bit (b Bit) x (off on) (on off))))
(def toggle (-> Bit Bit Bit Bit)
  (lam x y z (elim Bit (b Bit) x (off z)
    (on (elim Bit (b Bit) y (off z) (on (flip z)))))))
(def twice (pi (x Bit) (y Bit) (z Bit)
    (Path Bit (toggle x y (toggle x y z)) z))
  (lam x y z
    (elim Bit (a (Path Bit (toggle a y (toggle a y z)) z)) x
      (off (line i z))
      (on (elim Bit (b (Path Bit (toggle on b (toggle on b z)) z)) y
        (off (line i z))
        (on (elim Bit (c (Path Bit (flip (flip c)) c)) z
          (off (line i off)) (on (line i on)))))))))

(def control (-> Triple Triple)
  (lam t (pair (fst t) (pair (fst (snd t))
    (toggle (fst t) (fst (snd t)) (snd (snd t)))))))
(def involution (pi (t Triple) (Path Triple (control (control t)) t))
  (lam t (line i (pair (fst t) (pair (fst (snd t))
    (at (twice (fst t) (fst (snd t)) (snd (snd t))) i))))))
(def controlled (Path (U 0) Triple Triple)
  ((@ ua 0) Triple Triple
    ((@ isoToEquiv 0 0) Triple Triple control control involution involution)))

-- The classifier maps the circle generator to a composite universe path.
(def cover (-> Circle (U 0))
  (lam x (elim Circle (a (U 0)) x
    (base Triple)
    (loop i (at ((@ compose 1) (U 0) Triple Triple Triple rotation controlled) i)))))
(def journey (Path (U 0) Triple Triple) (line i (cover (loop i))))
(emit Bit journey)
