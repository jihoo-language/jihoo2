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

(def turns (Path (U 0) Bit Bit)
  ((@ compose 1) (U 0) Bit Bit Bit turn turn))
(eval Bit (transport turns off))
(eval Bit (transp i (at turns (rev i)) 0 on))
(def three (Path (U 0) Bit Bit)
  ((@ compose 1) (U 0) Bit Bit Bit turns turn))
(eval Bit (transport three off))
(eval Bit (transp i (at three (rev i)) 0 on))

-- The wall j persists along the entire transport direction i.
(def unitBit (Equiv Bit Bit) ((@ idEquiv 0) Bit))
(same (Path Bit off off)
  (line j (transp i (Glue Bit ((rev i) Bit unitBit) (i Bit unitBit) (j Bit unitBit)) 0 off))
  (line j off))
(same (Path Bit off off)
  (line j (transp i (Glue Bit ((rev i) Bit unitBit) (i Bit unitBit) (j Bit unitBit)) j off))
  (line j off))
(same (Path Bit on on)
  (line j (transp i (hcomp (U 0) k (((rev i) Bit) (i Bit) (j Bit)) Bit) j on))
  (line j on))
-- Projection of a transport and a composition with no total patch.
(same (Path Bit off off)
  (line j (unglue (Glue Bit (j Bit unitBit))
    (transp i (Glue Bit ((rev i) Bit unitBit) (j Bit unitBit)) 0 off)))
  (line j off))
(same (Path Bit off off)
  (line j (unglue (Glue Bit (j Bit unitBit))
    (hcomp (Glue Bit (j Bit unitBit)) k () (glue off (j off)))))
  (line j off))

-- A universe wall is mapped to its base by backwards transport.
(same (Path Bit off off)
  (line j (unglue (hcomp (U 0) k ((j (at turn k))) Bit)
    (glue off (j on))))
  (line j off))
(same (Path Bit off off)
  (line j (unglue (hcomp (U 0) k ((j (at turn k))) Bit)
    (hcomp (hcomp (U 0) k ((j (at turn k))) Bit) h () (glue off (j on)))))
  (line j off))
(same (Path Bit off off)
  (line j (unglue (hcomp (U 0) k ((j Bit)) Bit)
    (transp i (hcomp (U 0) k (((rev i) Bit) (j Bit)) Bit) 0 off)))
  (line j off))

-- A diagonal dimension substitution can turn one patch into two.
(def sector (Path (U 0) (Glue Bit) Bit)
  (line j (Glue Bit (j Bit unitBit))))
(check (PathP i (at sector (join i (rev i))) off off)
  (line i (glue off ((join i (rev i)) off))))
-- Restricting a square to its diagonal can make a patch impossible.
(def wedge (PathP i (Path (U 0) (Glue Bit) (at sector i))
             (line j (Glue Bit)) sector)
  (line i j (Glue Bit ((meet i j) Bit unitBit))))
(check (PathP i (at wedge i (rev i)) (glue off) (glue off))
  (line i (glue off)))

-- An empty face keeps its interval expression, even when the body
-- can never be observed after a dimension substitution.
(same (Path (U 0) (Glue Bit) (Glue Bit))
  (line i (at wedge i (rev i)))
  (line i (Glue Bit ((meet i (rev i)) Bit unitBit))))
(same (Path Circle (hcomp Circle k () base) (hcomp Circle k () base))
  (line i (hcomp Circle k (((meet i (rev i)) (loop k))) base))
  (line i (hcomp Circle k (((meet i (rev i)) base)) base)))

-- Keep the full extent when only one clause needs a value.
(check (PathP j (Path (U 0) (Glue Bit ((meet j (rev j)) Bit unitBit)) Bit)
    sector sector)
  (line j i (Glue Bit ((join i (meet j (rev j))) Bit unitBit))))
-- Partial values need to cover the full extent of their expected type.
(same (Path (Path Bit off off) (line i off) (line i off))
  (line j i (unglue (Glue Bit ((join i (meet j (rev j))) Bit unitBit))
              (glue off (i off))))
  (line j i off))

-- A system may be reordered or subdivided. Values still have to agree
-- on the whole of every common face, including the filling coordinate.
(same (Path (U 0) Bit Bit)
  (line i (at sector (join i (rev i))))
  (line i (Glue Bit ((rev i) Bit unitBit) (i Bit unitBit) (i Bit unitBit))))
(same loops ((@ compose 0) Circle base base base p p)
  (line i (hcomp Circle k ((i (loop k)) ((rev i) base)) (loop i))))
(same (PathP i (at sector (join i (rev i))) off off)
  (line i (glue off ((join i (rev i)) off)))
  (line i (ann (Glue Bit ((rev i) Bit unitBit) (i Bit unitBit))
               (glue off ((rev i) off) (i off)))))
(check (PathP i (Glue Bit ((rev i) Bit unitBit) (i Bit unitBit)) off off)
  (line i (glue off (i off) ((rev i) off))))
(check (PathP i (hcomp (U 0) k (((rev i) Bit) (i Bit) (i Bit)) Bit) on on)
  (line i (glue on ((join i (rev i)) on))))

-- Render inaccessible walls without inventing a body.
(eval (Path (U 0) (Glue Bit) (Glue Bit))
  (line i (Glue Bit ((meet i (rev i))))))
(eval (Path Circle (hcomp Circle k () base) (hcomp Circle k () base))
  (line i (hcomp Circle k (((meet i (rev i)))) base)))
