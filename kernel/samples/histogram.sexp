(use bags)
(use naturals)
(data Bit (off) (on))

-- The histogram of a multiset of bits consists of two natural numbers.
(def B (U 0) ((@ Bag 0) Bit))
(def empty B ((@ emptyB 0) Bit))
(def put (-> Bit B B) (lam a x ((@ insert 0) Bit a x)))
(def Counts (U 0) (sigma (left Nat) Nat))
(def countsSet ((@ IsSet 0) Counts)
  (lam x y p q (line i j (pair
    (at (natSet (fst x) (fst y) (line k (fst (at p k))) (line k (fst (at q k)))) i j)
    (at (natSet (snd x) (snd y) (line k (snd (at p k))) (line k (snd (at q k)))) i j)))))

(def bump (-> Bit Counts Counts)
  (lam a x (elim Bit (b Counts) a
    (off (pair (suc (fst x)) (snd x)))
    (on  (pair (fst x) (suc (snd x)))))))
(def commute ((@ Commutes 0 0) Bit Counts bump)
  (lam a b x
    (with (C) (ann (-> Bit Bit (U 0))
      (lam u v (Path Counts (bump u (bump v x)) (bump v (bump u x)))))
    (elim Bit (u (C u b)) a
      (off (elim Bit (v (C off v)) b
        (off (line i (bump off (bump off x))))
        (on  (line i (bump off (bump on x))))))
      (on (elim Bit (v (C on v)) b
        (off (line i (bump on (bump off x))))
        (on  (line i (bump on (bump on x))))))))))
(def histogram (-> B Counts)
  ((@ foldBag 0 0) Bit Counts countsSet (pair zero zero) bump commute))

-- Read the histogram in canonical order, with all the off bits first.
(def prepend (-> Bit Nat B B)
  (lam a n x (ind Nat (m B) n (zero x) (suc k h (put a h)))))
(def expand (-> Counts B)
  (lam c (prepend off (fst c) (prepend on (snd c) empty))))

-- Slide one on bit to the front, using one swap per off bit.
(def slide (pi (n Nat) (x B)
    (Path B (prepend off n (put on x)) (put on (prepend off n x))))
  (lam n x
    (ind Nat (m (Path B (prepend off m (put on x)) (put on (prepend off m x)))) n
      (zero (line i (put on x)))
      (suc k ih
        ((@ compose 0) B (put off (prepend off k (put on x)))
          (put off (put on (prepend off k x))) (put on (put off (prepend off k x)))
          (line i (put off (at ih i)))
          (line i ((@ swapB 0) Bit off on (prepend off k x) i)))))))
(def expandBump (pi (a Bit) (c Counts) (Path B (expand (bump a c)) (put a (expand c))))
  (lam a c (elim Bit (b (Path B (expand (bump b c)) (put b (expand c)))) a
    (off (line i (put off (expand c))))
    (on (slide (fst c) (prepend on (snd c) empty))))))

(def recover (pi (x B) (Path B (expand (histogram x)) x))
  ((@ indBagProp 0 0) Bit
    (lam x (Path B (expand (histogram x)) x))
    (lam x ((@ bagSet 0) Bit (expand (histogram x)) x))
    (line i empty)
    (lam a x ih
      ((@ compose 0) B (expand (bump a (histogram x)))
        (put a (expand (histogram x))) (put a x)
        (expandBump a (histogram x))
        (line i (put a (at ih i)))))))

-- Counting a canonical expansion recovers both coordinates.
(def ones (pi (n Nat)
    (Path Counts (histogram (prepend on n empty)) (pair zero n)))
  (lam n (ind Nat (m (Path Counts (histogram (prepend on m empty)) (pair zero m))) n
    (zero (line i (pair zero zero)))
    (suc k ih (line i (bump on (at ih i)))))))
(def countExpansion (pi (c Counts) (Path Counts (histogram (expand c)) c))
  (lam c
    (ind Nat (m (Path Counts (histogram (expand (pair m (snd c)))) (pair m (snd c)))) (fst c)
      (zero (ones (snd c)))
      (suc k ih (line i (bump off (at ih i)))))))

(def classify (Equiv B Counts)
  ((@ isoToEquiv 0 0) B Counts histogram expand recover countExpansion))
(def representation (Path (U 0) B Counts)
  ((@ ua 0) B Counts classify))

-- The forward direction forgets order and retains multiplicity.
(def sample B (put on (put off (put on empty))))
(def sorted B (put off (put on (put on empty))))
(def one Nat (suc zero))
(def two Nat (suc one))
(def result Counts (pair one two))

(same Counts (transport representation sample) result)
(same Counts (transport representation sorted) result)
(same B (transp i (at representation (rev i)) 0 result) sorted)
(check (Path B sorted sample) (recover sample))
(same (Path Counts result result)
  (line i (transport representation ((@ swapB 0) Bit on off (put on empty) i)))
  (line i result))

-- The center of the universal property computes the same histogram.
(def functions (U 0)
  (sigma (f (-> B Counts)) ((@ BagLaws 0 0) Bit Counts (pair zero zero) bump f)))
(def uniqueFold (Contr functions)
  ((@ bagUniversal 0 0) Bit Counts countsSet (pair zero zero) bump commute))
(same (-> B Counts) (fst (fst uniqueFold)) histogram)
(same Counts ((fst (fst uniqueFold)) sample) result)

-- Lift the change of carrier to a path preserving the whole interface.
(use structures)
(def Alg (U 1) ((@ Algebra 0 0) Bit))
(def multisets Alg (pair B (pair empty put)))
(def counters Alg (pair Counts (pair (pair zero zero) bump)))
(def implementation ((@ AlgebraEquiv 0 0) Bit multisets counters)
  (pair classify (pair (line i (pair zero zero))
    (lam a x (line i (bump a (histogram x)))))))
(def change (Path Alg multisets counters)
  ((fst ((@ algebraIdentity 0 0) Bit multisets counters)) implementation))
(same (Path (U 0) B Counts)
  (line i (fst (at change i))) representation)

-- One polymorphic client of both representations.
(def client (pi (a Alg) (fst a))
  (lam a
    (with (seed) (fst (snd a))
    (with (step) (snd (snd a))
      (step on (step off (step on seed)))))))
(same B (client multisets) sample)
(same Counts (client counters) result)
(def trace (PathP i (at representation i) sample result)
  (line i (client (at change i))))
(same (Path Counts result result)
  ((@ uaProject 0) B Counts classify sample result trace)
  (line i result))
(same (PathP i (at representation i) sample result)
  trace ((@ uaLine 0) B Counts classify sample result (line i result)))
