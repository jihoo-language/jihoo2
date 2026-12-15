-- An ordinary telescope indexes both a loop and a square.
(hit (Tile l m) ((A (U l)) (B (-> A (U m))))
  (corner ((x A) (y (B x))))
  (edge ((x A) (y (B x))) (i (corner x y) (corner x y)))
  (sheet ((x A) (y (B x)))
    (i (edge x y j) (edge x y j)) (j (corner x y) (corner x y))))

(data Circle (base) (loop (i base base)))
(def (trace l m)
  (pi (A (U l)) (B (-> A (U m))) (-> ((@ Tile l m) A B) Circle))
  (lam A B x (ind ((@ Tile l m) A B) (z Circle) x
    (corner a b base)
    (edge a b i (loop i))
    (sheet a b i j (loop j)))))

(def loops (-> Circle (U 0)) (lam x (Path Circle x x)))
(def p (loops base) (line i (loop i)))
(def tile (U 0) ((@ Tile 0 0) Circle loops))
(def dot tile ((@ corner 0 0) Circle loops base p))
(def side (Path tile dot dot)
  (line i ((@ edge 0 0) Circle loops base p i)))
(def face (Path (Path tile dot dot) side side)
  (line i j ((@ sheet 0 0) Circle loops base p i j)))
(same (Path (loops base) p p)
  (line i j ((@ trace 0 0) Circle loops (at face i j)))
  (line i j (loop j)))

-- A boundary may use a previous constructor on recursive inputs.
(hit (Tree l) ((A (U l)))
  (leaf ((a A)))
  (fork ((x self) (y self)))
  (swap ((x self) (y self)) (i (fork x y) (fork y x))))
(def (fold l m)
  (pi (A (U l)) (B (U m)) (f (-> A B)) (op (-> B B B))
      (comm (pi (x B) (y B) (Path B (op x y) (op y x))))
      (-> ((@ Tree l) A) B))
  (lam A B f op comm t (ind ((@ Tree l) A) (w B) t
    (leaf a (f a))
    (fork x y u v (op u v))
    (swap x y u v i (at (comm u v) i)))))

(def first ((@ Tree 0) Circle) ((@ leaf 0) Circle base))
(def second ((@ Tree 0) Circle) ((@ fork 0) Circle first first))
(def project (-> ((@ Tree 0) Circle) Circle)
  ((@ fold 0 0) Circle Circle (lam x x)
    (lam x y base) (lam x y (line i (loop i)))))
(same (loops base)
  (line j (project ((@ swap 0) Circle first second j)))
  p)
(eval Circle (project ((@ swap 0) Circle second first 0)))

-- Transport in the dependent second field follows the first field.
(def (label l m)
  (pi (A (U l)) (B (-> A (U m))) (-> ((@ Tile l m) A B) A))
  (lam A B x (ind ((@ Tile l m) A B) (z A) x
    (corner a b a)
    (edge a b i a)
    (sheet a b i j a))))
(def (evidence l m)
  (pi (A (U l)) (B (-> A (U m))) (x ((@ Tile l m) A B))
    (B ((@ label l m) A B x)))
  (lam A B x (ind ((@ Tile l m) A B) (z (B ((@ label l m) A B z))) x
    (corner a b b)
    (edge a b i b)
    (sheet a b i j b))))

(use univalence)
(data Bit (off) (on))
(def flip (-> Bit Bit) (lam x (elim Bit (b Bit) x (off on) (on off))))
(def twice (pi (x Bit) (Path Bit (flip (flip x)) x))
  (lam x (elim Bit (z (Path Bit (flip (flip z)) z)) x
    (off (line k off)) (on (line k on)))))
(def turn (Path (U 0) Bit Bit)
  ((@ ua 0) Bit Bit ((@ isoToEquiv 0 0) Bit Bit flip flip twice twice)))
(def constLoops (-> Bit (U 0)) (lam x (Path Bit x x)))
(def carried ((@ Tile 0 0) Bit constLoops)
  (transp i ((@ Tile 0 0) (at turn i) (lam x (Path (at turn i) x x))) 0
    ((@ corner 0 0) Bit constLoops off (line k off))))
(same Bit ((@ label 0 0) Bit constLoops carried) on)
(same (Path Bit on on) ((@ evidence 0 0) Bit constLoops carried) (line i on))

-- Homogeneous composition with a dependent field.
(hit (Box l m) ((A (U l)) (B (-> A (U m))))
  (box ((a A) (b (B a)))))
(def B (U 0) ((@ Box 0 0) Bit constLoops))
(def packed B ((@ box 0 0) Bit constLoops off (line i off)))
(same B (hcomp B i () packed) packed)
(same (Path B packed packed)
  (line j (hcomp B i ((j packed)) packed)) (line j packed))

-- The common outer constructor alone does not freeze its fields.
(def C (U 0) ((@ Box 0 0) Circle (lam z Circle)))
(def start C ((@ box 0 0) Circle (lam z Circle) base base))
(def end C ((@ box 0 0) Circle (lam z Circle)
  (hcomp Circle i () base) (hcomp Circle i () base)))
(same C (hcomp C i () start) end)
(same (Path C end start)
  (line j (hcomp C i ((j ((@ box 0 0) Circle (lam z Circle) (loop i) base))) start))
  (line j ((@ box 0 0) Circle (lam z Circle)
    (hcomp Circle i ((j (loop i))) base) (hcomp Circle i ((j base)) base))))

(hit Nat () (zero ()) (suc ((n self))))
(def two Nat (suc (suc zero)))
(def add (-> Nat Nat Nat) (lam x y (ind Nat (z Nat) x
  (zero y) (suc n ih (suc ih)))))
(same Nat (add two two) (suc (suc two)))
(same Nat (hcomp Nat i () two) two)
