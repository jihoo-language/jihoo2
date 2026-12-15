-- A bit flip and a change of type between constant lines and bits.
(path negate (ua bit bit flip flip))
(path sample
  (ua (line bit) bit
    (lam (line bit) (dapp (var 0) 0))
    (lam bit (dlam (var 0)))))
(infer sample)
(check negate yes no)
(run (trans sample negate) (dlam no))
(square bit bit (trans negate negate) (refl bit))

-- The two disjoint walls can have different target types.
(fill bit (((rev (i 0)) negate) ((i 0) (reverse sample))) (0) yes)
(fill bit (((rev (i 0)) negate) ((i 0) (reverse sample))) (1) yes)
