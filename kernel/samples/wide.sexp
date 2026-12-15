-- Each square quantifies over all 2^64 inputs.
(path invert (block 6 (ua bit bit flip flip)))
(square (block 6 bit) (block 6 bit)
  (trans invert invert) (refl (block 6 bit)))

-- The 32 control bits need no case split. Each checked toggle is its own inverse.
(path toggles (block 5 (toggle bit (lam bit (var 0)))))
(square (block 5 (prod bit bit)) (block 5 (prod bit bit))
  (trans toggles toggles) (refl (block 5 (prod bit bit))))

-- Another predicate computes the same control through an extra call.
-- Compare the output fields independently, splitting only their own controls.
(path other (block 5 (toggle bit (lam bit (app (lam bit (var 0)) (var 0))))))
(square (block 5 (prod bit bit)) (block 5 (prod bit bit))
  (trans toggles other) (refl (block 5 (prod bit bit))))

-- Check a proposed involution against a structural swap.
(path exchange
  (ua (block 6 bit) (block 6 bit)
    (lam (block 6 bit) (pair (snd (var 0)) (fst (var 0)) (block 5 bit)))
    (lam (block 6 bit) (pair (snd (var 0)) (fst (var 0)) (block 5 bit)))))
(square (block 6 bit) (block 6 bit)
  exchange (swap (block 5 bit) (block 5 bit)))
