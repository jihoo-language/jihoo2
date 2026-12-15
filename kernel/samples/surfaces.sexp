(use univalence)

-- The generator of S² has four constant edges. Its interior is
-- still available to a dependent eliminator.
(data Sphere
  (pole)
  (surf (i pole pole) (j pole pole)))

(def squareType (U 0)
  (Path (Path Sphere pole pole) (line i pole) (line i pole)))
(def generator squareType (line i j (surf i j)))

(def transpose (-> Sphere Sphere)
  (lam p (elim Sphere (z Sphere) p
    (pole pole)
    (surf i j (surf j i)))))

(def twice (pi (p Sphere) (Path Sphere (transpose (transpose p)) p))
  (lam p
    (elim Sphere (z (Path Sphere (transpose (transpose z)) z)) p
      (pole (line k pole))
      (surf i j (line k (surf i j))))))

(def swapSurface (Path (U 0) Sphere Sphere)
  ((@ ua 0) Sphere Sphere
    ((@ isoToEquiv 0 0) Sphere Sphere transpose transpose twice twice)))

(same squareType
  (line i j (transport swapSurface (at generator i j)))
  (line i j (surf j i)))
(check (Path squareType generator generator)
  (line k i j (at (twice (surf i j)) k)))

-- A torus has a genuinely varying boundary in each direction.
(data Torus
  (origin)
  (east (i origin origin))
  (north (j origin origin))
  (tile (i (north j) (north j)) (j (east i) (east i))))

(def turn (-> Torus Torus)
  (lam p (elim Torus (z Torus) p
    (origin origin)
    (east i (north i))
    (north j (east j))
    (tile i j (tile j i)))))

(def turningTwice (pi (x Torus) (Path Torus (turn (turn x)) x))
  (lam p
    (elim Torus (z (Path Torus (turn (turn z)) z)) p
      (origin (line k origin))
      (east i (line k (east i)))
      (north j (line k (north j)))
      (tile i j (line k (tile i j))))))

(same (PathP i (Path Torus (north i) (north i))
        (line j (east j)) (line j (east j)))
  (line i j (turn (tile i j)))
  (line i j (tile j i)))

-- Constructors can bind more than two independent coordinates.
(data Sphere3 (o) (volume (i o o) (j o o) (k o o)))
(def still (Path Sphere3 o o) (line i o))
(def face (Path (Path Sphere3 o o) still still) (line j still))
(check (Path (Path (Path Sphere3 o o) still still) face face)
  (line i j k (volume i j k)))
