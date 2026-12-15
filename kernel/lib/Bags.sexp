-- Finite multisets. Insertions commute up to a path and any two
-- parallel paths coincide. Repeated insertions still count separately.
(hit (Bag l) ((A (U l)))
  (emptyB ())
  (insert ((a A) (x self)))
  (swapB ((a A) (b A) (x self))
    (i (insert a (insert b x)) (insert b (insert a x))))
  (squashB ((x self) (y self) (p (Path self x y)) (q (Path self x y)))
    (i (at p j) (at q j)) (j x y)))

(def (bagSet l)
  (pi (A (U l)) ((@ IsSet l) ((@ Bag l) A)))
  (lam A x y p q (line i j ((@ squashB l) A x y p q i j))))

-- A set with a commuting family of endomorphisms admits a fold.
(def (Commutes l m)
  (pi (A (U l)) (B (U m)) (step (-> A B B)) (U (max l m)))
  (lam A B step (pi (a A) (b A) (x B)
    (Path B (step a (step b x)) (step b (step a x))))))

(def (foldBag l m)
  (pi (A (U l)) (B (U m)) (set ((@ IsSet m) B)) (e B)
      (step (-> A B B)) (comm ((@ Commutes l m) A B step))
    (-> ((@ Bag l) A) B))
  (lam A B set e step comm x
    (ind ((@ Bag l) A) (w B) x
      (emptyB e)
      (insert a x ih (step a ih))
      (swapB a b x ih i (at (comm a b ih) i))
      (squashB x y p q u v r s i j (at (set u v r s) i j)))))

-- Induction into propositions needs only the two point methods.
(def (indBagProp l m)
  (pi (A (U l)) (P (-> ((@ Bag l) A) (U m)))
      (prop (pi (x ((@ Bag l) A)) (u (P x)) (v (P x)) (Path (P x) u v)))
      (e (P ((@ emptyB l) A)))
      (step (pi (a A) (x ((@ Bag l) A)) (h (P x)) (P ((@ insert l) A a x))))
      (z ((@ Bag l) A)) (P z))
  (lam A P prop e step z
    (ind ((@ Bag l) A) (w (P w)) z
      (emptyB e)
      (insert a x ih (step a x ih))
      (swapB a b x ih i
        (with (u) ((@ insert l) A a x)
        (with (v) ((@ insert l) A b x)
          (at ((@ propLine l m) ((@ Bag l) A) P prop
            ((@ insert l) A a v) ((@ insert l) A b u)
            (line k ((@ swapB l) A a b x k))
            (step a v (step b x ih)) (step b u (step a x ih))) i))))
      (squashB x y p q u v r s i j
        (at ((@ propSquare l m) ((@ Bag l) A) P prop x y p q
          ((@ bagSet l) A x y p q) u v r s) i j)))))

-- The equations for a map that commutes with empty and insert.
(def (BagLaws l m)
  (pi (A (U l)) (B (U m)) (e B) (step (-> A B B))
      (f (-> ((@ Bag l) A) B)) (U (max l m)))
  (lam A B e step f
    (sigma (unit (Path B (f ((@ emptyB l) A)) e))
      (pi (a A) (x ((@ Bag l) A))
        (Path B (f ((@ insert l) A a x)) (step a (f x)))))))

-- The space of maps together with their laws is contractible.
(def (bagUniversal l m)
  (pi (A (U l)) (B (U m)) (set ((@ IsSet m) B)) (e B)
      (step (-> A B B)) (comm ((@ Commutes l m) A B step))
    (Contr (sigma (f (-> ((@ Bag l) A) B)) ((@ BagLaws l m) A B e step f))))
  (lam A B set e step comm
    (with (F) (-> ((@ Bag l) A) B)
    (with (L) ((@ BagLaws l m) A B e step)
    (with (g) ((@ foldBag l m) A B set e step comm)
    (with (eqs) (ann (L g) (pair (line j e) (lam a x (line j (step a (g x))))))
    (with (prop)
      (ann (pi (f F) (u (L f)) (v (L f)) (Path (L f) u v))
        (lam f u v (line i (pair
          (at (set (f ((@ emptyB l) A)) e (fst u) (fst v)) i)
          (lam a x (at (set (f ((@ insert l) A a x)) (step a (f x))
            ((snd u) a x) ((snd v) a x)) i))))))
      (pair (pair g eqs) (lam z
        (with (f) (fst z)
        (with (laws) (snd z)
        (with (path)
          (ann (Path F g f) (line i (lam x
            (at ((@ indBagProp l m) A
              (lam y (Path B (g y) (f y))) (lam y (set (g y) (f y)))
              (line j (at (fst laws) (rev j)))
              (lam a y ih
                ((@ compose m) B (step a (g y)) (step a (f y)) (f ((@ insert l) A a y))
                  (line j (step a (at ih j)))
                  (line j (at ((snd laws) a y) (rev j)))))
              x) i))))
          (line i (pair (at path i)
            (at ((@ propLine (max l m) (max l m)) F L prop g f path eqs laws) i)))))))))))))))
