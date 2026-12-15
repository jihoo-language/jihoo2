(use univalence)

-- The dependent path above ua is determined by a path in the target.
(def (lift l)
  (pi (A (U l)) (B (U l)) (e (Equiv A B)) (x A) (y B)
      (p (Path B ((fst e) x) y))
    (PathP i (at ((@ ua l) A B e) i) x y))
  (lam A B e x y p
    (line i (glue (at p i) ((rev i) x) (i y)))))

(def (project l)
  (pi (A (U l)) (B (U l)) (e (Equiv A B)) (x A) (y B)
      (q (PathP i (at ((@ ua l) A B e) i) x y))
    (Path B ((fst e) x) y))
  (lam A B e x y q
    (line i
      (unglue (Glue B ((rev i) A e) (i B ((@ idEquiv l) B))) (at q i)))))

(def (roundtrip l)
  (pi (A (U l)) (B (U l)) (e (Equiv A B)) (x A) (y B)
      (p (Path B ((fst e) x) y))
    (Path (Path B ((fst e) x) y)
      ((@ project l) A B e x y ((@ lift l) A B e x y p)) p))
  (lam A B e x y p (line j p)))

(data Circle (base) (loop (i base base)))
(def orbit (Path Circle base base) (line i (loop i)))
(same (Path Circle base base)
  ((@ project 0) Circle Circle ((@ idEquiv 0) Circle) base base
    ((@ lift 0) Circle Circle ((@ idEquiv 0) Circle) base base orbit))
  orbit)
