-- Rotate (x,y,z) into (y,z,x), then toggle the last bit when both
-- controls are set. The inverse goes through the steps in reverse.
(path group (assoc bit bit bit))
(path rotate (trans (swap bit (prod bit bit)) group))
(path controlled
  (toggle (prod bit bit)
    (lam (prod bit bit)
      (lam (univ 0) (lam (var 0) (lam (var 1)
        (app (app (app (fst (var 3)) (var 2))
          (app (app (app (snd (var 3)) (var 2)) (var 1)) (var 0)))
          (var 0))))))))
(path action (trans rotate (trans (trans (reverse group) controlled) group)))
(emit action)
