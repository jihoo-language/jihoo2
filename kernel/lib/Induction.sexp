-- Fix the source. The total space of target types equipped with
-- an equivalence from the source contracts to the identity.
(def (Targets l)
  (pi (A (U l)) (U (+ l 1)))
  (lam A (sigma (B (U l)) (Equiv A B))))
(def (atId l)
  (pi (A (U l)) ((@ Targets l) A))
  (lam A (pair A ((@ idEquiv l) A))))

-- Move the identity forward along the initial segments of ua e.
-- On the last face choose e by extending the computation law.
(def (targetsContr l)
  (pi (A (U l)) (Contr ((@ Targets l) A)))
  (lam A
    (pair ((@ atId l) A)
      (lam z
        (with (X i) (at ((@ ua l) A (fst z) (snd z)) i)
        (with (f i) (ann (-> A (X i))
          (lam x (transp k (X (meet i k)) (rev i) x)))
        (with (e i) (ann (Equiv A (X i)) (pair (f i)
          (transp k (IsEquiv A (X (meet i k)) (f (meet i k)))
            (rev i) (snd ((@ idEquiv l) A)))))
        (with (finish)
          ((@ equivPath l l) A (fst z) (e 1) (snd z)
            (line i (lam x (at ((@ uaBeta l) A (fst z) (snd z) x) i))))
          (line i
            (pair (X i)
              (hcomp (Equiv A (X i)) k
                (((rev i) ((@ idEquiv l) A)) (i (at finish k)))
                (e i))))))))))))

-- Prove a property of arbitrary equivalences by proving it at the identity.
(def (equivJ l m)
  (pi (A (U l)) (P (pi (B (U l)) (-> (Equiv A B) (U m))))
      (d (P A ((@ idEquiv l) A))) (B (U l)) (e (Equiv A B)) (P B e))
  (lam A P d B e
    (with (p) ((snd ((@ targetsContr l) A)) (pair B e))
      (transp i (P (fst (at p i)) (snd (at p i))) 0 d))))
