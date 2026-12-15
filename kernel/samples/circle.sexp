(use univalence)

(data Bit (off) (on))
(data Circle (base) (loop (i base base)))

(def flip (-> Bit Bit)
  (lam x (elim Bit (b Bit) x (off on) (on off))))

(def twice (pi (x Bit) (Path Bit (flip (flip x)) x))
  (lam x (elim Bit (b (Path Bit (flip (flip b)) b)) x
    (off (line k off)) (on (line k on)))))

(def swap (Equiv Bit Bit)
  ((@ isoToEquiv 0 0) Bit Bit flip flip twice twice))

-- A type family over the circle with nonidentity monodromy.
(def cover (-> Circle (U 0))
  (lam x (elim Circle (z (U 0)) x
    (base Bit)
    (loop i (at ((@ ua 0) Bit Bit swap) i)))))

(def turn (Path (U 0) Bit Bit) (line i (cover (loop i))))
(def back (Path (U 0) Bit Bit) (line i (cover (loop (rev i)))))

(eval Bit (transport turn off))
(eval Bit (transport turn on))
(eval Bit (transport back on))
(same Bit (transport back (transport turn off)) off)

-- An actual dependent eliminator into the cover would need a point
-- fixed by the flip. Its pullback along two turns has trivial action.
(check (Path (Path (U 0) Bit Bit)
         ((@ ua 0) Bit Bit ((@ pathToEquiv 0) Bit Bit turn)) turn)
       ((@ uaEta 0) Bit Bit turn))

-- Specialize the general theorem to a higher inductive type and to
-- a universe. Neither proof needs a list of elements.
(check (IsEquiv (Path (U 0) Circle Circle) (Equiv Circle Circle)
         ((@ pathToEquiv 0) Circle Circle))
       ((@ univalenceProof 0) Circle Circle))
(check (Equiv (Path (U 1) (U 0) (U 0)) (Equiv (U 0) (U 0)))
       ((@ univalence 1) (U 0) (U 0)))

-- A proposed contraction of the generating loop would give an
-- element of the empty type by transport from the singleton.
(data Empty)
(data One (unit))
(def detect (-> Bit (U 0))
  (lam b (elim Bit (v (U 0)) b (off One) (on Empty))))
(def nontrivial
  (-> (Path (Path Circle base base) (line i base) (line i (loop i))) Empty)
  (lam p (transp j (detect (transp i (cover (at p j i)) 0 off)) 0 unit)))

-- Univalence also transports points on a nonconstant loop. This
-- computation compares the entire line in a free dimension.
(def reflect (-> Circle Circle)
  (lam x (elim Circle (z Circle) x
    (base base)
    (loop i (loop (rev i))))))

(def involution (pi (x Circle) (Path Circle (reflect (reflect x)) x))
  (lam x (elim Circle (z (Path Circle (reflect (reflect z)) z)) x
    (base (line j base))
    (loop i (line j (loop i))))))

(def mirror (Path (U 0) Circle Circle)
  ((@ ua 0) Circle Circle
    ((@ isoToEquiv 0 0) Circle Circle reflect reflect involution involution)))
(same (Path Circle base base)
  (line i (transport mirror (loop i)))
  (line i (loop (rev i))))
