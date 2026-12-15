-- A W-type with a dependent family of branch domains.
(hit (W l m) ((A (U l)) (B (-> A (U m))))
  (sup ((a A) (children (-> (B a) self)))))
(def (foldW l m n)
  (pi (A (U l)) (B (-> A (U m))) (C (U n))
      (op (pi (a A) (-> (-> (B a) C) C))) (-> ((@ W l m) A B) C))
  (lam A B C op z
    (ind ((@ W l m) A B) (w C) z
      (sup a children ih (op a ih)))))
(data Bit (off) (on))
(data Empty)
(data One (unit))
(def arity (-> Bit (U 0))
  (lam b (elim Bit (x (U 0)) b (off Empty) (on One))))
(def Tree (U 0) ((@ W 0 0) Bit arity))
(def leaf Tree ((@ sup 0 0) Bit arity off (lam e (elim Empty (v Tree) e))))
(def unary (-> Tree Tree)
  (lam t ((@ sup 0 0) Bit arity on (lam x t))))
(def toggle (-> Bit Bit) (lam x (elim Bit (v Bit) x (off on) (on off))))
(def parity (-> Tree Bit)
  ((@ foldW 0 0 0) Bit arity Bit
    (lam b (elim Bit (z (-> (-> (arity z) Bit) Bit)) b
      (off (lam f off))
      (on (lam f (toggle (f unit))))))))
(eval Bit (parity (unary (unary (unary leaf)))))
(eval Bit (parity (unary (unary leaf))))

-- A genuinely dependent motive. The branch hypothesis is a
-- function that proves the equality for each immediate child.
(def copy (-> Tree Tree)
  ((@ foldW 0 0 0) Bit arity Tree
    (lam b children ((@ sup 0 0) Bit arity b children))))
(def copyPath (pi (x Tree) (Path Tree (copy x) x))
  (lam t (ind ((@ W 0 0) Bit arity) (x (Path Tree (copy x) x)) t
    (sup a children ih (line i
      ((@ sup 0 0) Bit arity a (lam k (at (ih k) i))))))))
(same Tree (at (copyPath (unary leaf)) 1) (unary leaf))

-- The domain of a branch may vary between constructors. The
-- earlier field carries the index used in its boundary application.
(hit (Fan l m) ((A (U l)) (B (-> A (U m))))
  (tip ((a A)))
  (center ((a A) (f (-> (B a) self))))
  (ray ((a A) (b (B a)) (f (-> (B a) self)))
    (i (center a f) (f b))))
(def F (U 0) ((@ Fan 0 0) Bit arity))
(def rim (-> One F) (lam x ((@ tip 0 0) Bit arity off)))
(def apex F ((@ center 0 0) Bit arity on rim))
(def edge (Path F apex (rim unit))
  (line i ((@ ray 0 0) Bit arity on unit rim i)))
(same F (at edge 0) apex)
(same F (at edge 1) (rim unit))
