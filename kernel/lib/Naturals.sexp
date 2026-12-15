-- Peano numbers and a proof that all parallel paths coincide.
(hit Nat ()
  (zero ())
  (suc ((n self))))

-- A code packages a proposition and a way of decoding it to a path.
(data Nat.Empty)
(data Nat.Unit (Nat.unit))
(def Code (pi (A (U 0)) (x A) (y A) (U 1))
  (lam A x y
    (sigma (C (U 0)) (h (pi (u C) (v C) (Path C u v))) (-> C (Path A x y)))))
(def matchPoint (pi (A (U 0)) (x A) (Code A x x))
  (lam A x (pair Nat.Unit (pair
    (lam u v (elim Nat.Unit (a (Path Nat.Unit a v)) u
      (Nat.unit (elim Nat.Unit (b (Path Nat.Unit Nat.unit b)) v (Nat.unit (line i Nat.unit))))))
    (lam u (line i x))))))
(def mismatch (pi (A (U 0)) (x A) (y A) (Code A x y))
  (lam A x y (pair Nat.Empty (pair
    (lam u v (elim Nat.Empty (a (Path Nat.Empty a v)) u))
    (lam u (elim Nat.Empty (a (Path A x y)) u))))))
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
  (lam m (ind Nat (k (fst (natCode k k))) m (zero Nat.unit) (suc n h h))))

(def natSet ((@ IsSet 0) Nat)
  ((@ isSetByCodes 0 0) Nat (lam x y (fst (natCode x y))) natRefl
    (lam x y (fst (snd (natCode x y))))
    (lam x y (snd (snd (natCode x y))))))
