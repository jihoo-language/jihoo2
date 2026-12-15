-- The reverse orientation of the univalence equivalence.
(def (uaEquiv l)
  (pi (A (U l)) (B (U l))
    (Equiv (Equiv A B) (Path (U l) A B)))
  (lam A B
    ((@ isoToEquiv l (+ l 1)) (Equiv A B) (Path (U l) A B)
      ((@ ua l) A B) ((@ pathToEquiv l) A B)
      ((@ uaSection l) A B) ((@ uaEta l) A B))))

-- Two ways to draw a type path with the same transport action
-- agree. Apply ua to the entire path of equivalences. The two uaEta
-- paths correct the left and right sides of the resulting square.
(def (transportExt l)
  (pi (A (U l)) (B (U l)) (p (Path (U l) A B)) (q (Path (U l) A B))
      (h (pi (x A) (Path B (transport p x) (transport q x))))
    (Path (Path (U l) A B) p q))
  (lam A B p q h
    (with (e) ((@ equivPath l l) A B
      ((@ pathToEquiv l) A B p) ((@ pathToEquiv l) A B q)
      (line i (lam x (at (h x) i))))
      (line i
        (hcomp (Path (U l) A B) j
          (((rev i) (at ((@ uaEta l) A B p) j))
           (i (at ((@ uaEta l) A B q) j)))
          ((@ ua l) A B (at e i)))))))

(def (uaId l)
  (pi (A (U l))
    (Path (Path (U l) A A) ((@ ua l) A A ((@ idEquiv l) A)) (line j A)))
  (lam A
    ((@ transportExt l) A A ((@ ua l) A A ((@ idEquiv l) A)) (line j A)
      (lam x (line k (transp i A 0 x))))))

-- Compose by transporting the equivalence structure to the usual
-- composite function. This exposes the forward action definitionally.
(def (uaChain l)
  (pi (A (U l)) (B (U l)) (C (U l)) (e (Equiv A B)) (f (Equiv B C))
    (Path (U l) A C))
  (lam A B C e f
    ((@ compose (+ l 1)) (U l) A B C ((@ ua l) A B e) ((@ ua l) B C f))))
(def (chainBeta l)
  (pi (A (U l)) (B (U l)) (C (U l)) (e (Equiv A B)) (f (Equiv B C)) (x A)
    (Path C (transport ((@ uaChain l) A B C e f) x) ((fst f) ((fst e) x))))
  (lam A B C e f x
    (line i (transp j C i ((fst f) (transp j B i ((fst e) (transp j A i x))))))))
(def (composeEquiv l)
  (pi (A (U l)) (B (U l)) (C (U l)) (e (Equiv A B)) (f (Equiv B C))
    (Equiv A C))
  (lam A B C e f
    (pair (lam x ((fst f) ((fst e) x)))
      (transp i (IsEquiv A C (ann (-> A C) (lam x (at ((@ chainBeta l) A B C e f x) i))))
        0 (snd ((@ pathToEquiv l) A C ((@ uaChain l) A B C e f)))))))
(def (uaCompose l)
  (pi (A (U l)) (B (U l)) (C (U l)) (e (Equiv A B)) (f (Equiv B C))
    (Path (Path (U l) A C)
      ((@ ua l) A C ((@ composeEquiv l) A B C e f)) ((@ uaChain l) A B C e f)))
  (lam A B C e f
    ((@ transportExt l) A C
      ((@ ua l) A C ((@ composeEquiv l) A B C e f)) ((@ uaChain l) A B C e f)
      (lam x
        (line i (transp k C 0
          ((fst f) (transp j B (rev i) ((fst e) (transp j A (rev i) x))))))))))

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

-- Contract any based loop in a contractible type while keeping the
-- base point fixed. Run the contraction at each point of the loop.
(def (contractLoop l)
  (pi (A (U l)) (c (Contr A)) (x A) (p (Path A x x))
    (Path (Path A x x) (line i x) p))
  (lam A c x p
    (with (ray i) (at ((snd c) x) i)
      (line i j
        (hcomp A k
          (((rev i) (ray k))
           (i (at p j))
           ((rev j) (ray (join i k)))
           (j (ray (join i k))))
          (at ((snd c) (at p j)) i))))))

(def (equivJBeta l m)
  (pi (A (U l)) (P (pi (B (U l)) (-> (Equiv A B) (U m))))
      (d (P A ((@ idEquiv l) A)))
    (Path (P A ((@ idEquiv l) A)) ((@ equivJ l m) A P d A ((@ idEquiv l) A)) d))
  (lam A P d
    (with (c) ((@ targetsContr l) A)
    (with (z) ((@ atId l) A)
    (with (p t i) (at ((@ contractLoop (+ l 1)) ((@ Targets l) A) c z ((snd c) z)) (rev t) i)
      (line t (transp i (P (fst (p t i)) (snd (p t i))) t d)))))))
