(use univalence)
(data Bit (off) (on))
(data Circle (base) (loop (i base base)))

(def flip (-> Bit Bit) (lam x (elim Bit (b Bit) x (off on) (on off))))
(def twice (pi (x Bit) (Path Bit (flip (flip x)) x))
  (lam x (elim Bit (z (Path Bit (flip (flip z)) z)) x
    (off (line k off)) (on (line k on)))))
(def turn (Path (U 0) Bit Bit)
  ((@ ua 0) Bit Bit ((@ isoToEquiv 0 0) Bit Bit flip flip twice twice)))

-- Transport an argument backwards, or a result forwards.
(same (-> Bit Bit)
  (transp i (-> (at turn i) Bit) 0 ((@ identity 0) Bit))
  flip)
(same (-> Bit Bit)
  (transp i (-> Bit (at turn i)) 0 ((@ identity 0) Bit))
  flip)
(eval Bit ((transp i (-> (at turn i) (at turn i)) 0 flip) on))

-- The second component can mention the first.
(same (sigma (x Bit) Bit)
  (transp i (sigma (x (at turn i)) (at turn i)) 0 (pair off on))
  (pair on off))
(def linked (sigma (x Bit) (Path Bit x x))
  (transp i (sigma (x (at turn i)) (Path (at turn i) x x))
    0 (pair off (line j off))))
(eval Bit (fst linked))
(eval Bit (at (snd linked) 1))
(eval (U 0) (transp i (U 0) 0 Circle))

-- Transport in a path type must retain its two endpoints.
(def loops (U 0) (Path Circle base base))
(def p loops (line j (loop j)))
(same loops (transp i loops 0 p)
  (line j (hcomp Circle i (((rev j) base) (j base)) (loop j))))

-- Computation on a formal composition of cells.
(def reflect (-> Circle Circle)
  (lam x (elim Circle (z Circle) x
    (base base) (loop i (loop (rev i))))))
(same Circle (reflect (hcomp Circle i () base))
  (hcomp Circle i () base))
(same (Path Circle (hcomp Circle i () base) base)
  (line j (reflect (hcomp Circle i ((j (loop i))) base)))
  (line j (hcomp Circle i ((j (loop (rev i)))) base)))
(same (-> Circle Circle)
  (hcomp (-> Circle Circle) i () reflect)
  (lam x (hcomp Circle i () (reflect x))))
(same loops
  (hcomp loops i () p)
  (line j (hcomp Circle i (((rev j) base) (j base)) (loop j))))
(same (sigma (x Circle) Circle)
  (hcomp (sigma (x Circle) Circle) i () (pair base base))
  (pair (hcomp Circle i () base) (hcomp Circle i () base)))

-- Composition and filling over a family that changes along the loop.
(eval Bit (comp i (at turn i) () off))
(check (PathP j (at turn j) off on)
  (line j (fill i (at turn i) () off j)))
(same loops (line j (fill i Circle ((j (loop i))) base j))
  (line j (hfill Circle i ((j (loop i))) base j)))
