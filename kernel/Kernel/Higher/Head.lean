import Kernel.Higher.Reduction

/-! Demand-driven head evaluation. The depth limit is a resource
bound. Reaching it does not justify either equality or inequality. -/
namespace Jihoo.Higher

abbrev Result := Except String
abbrev Reduced (W : World) (u : Term) := { v // Red W u v }

abbrev Evidence (P : Prop) := { _u : Unit // P }

def allOf {α : Type} {P : α → Prop}
    (test : (x : α) → Result (Evidence (P x))) :
    (xs : List α) → Result (Evidence (∀ x ∈ xs, P x))
  | [] => .ok ⟨(), by simp⟩
  | x :: xs => do
    let a ← test x
    let b ← allOf test xs
    return ⟨(), by
      intro t h
      rcases List.mem_cons.mp h with e | mem
      · exact e ▸ a.property
      · exact b.property t mem⟩

private def stationary {W : World} (ev : (t : Term) → Result (Reduced W t)) (i : Nat)
    (v : Point) (w : Term) : Result (Evidence (∀ t ∈ w.sides, Red W t (.cell i v))) :=
  allOf (P := fun t => Red W t (.cell i v)) (fun t => do
    let ⟨u,h⟩ ← ev t
    if e : u = .cell i v then return ⟨(),e ▸ h⟩
    else throw "nonconstant wall") w.sides

private def fieldsOn {W : World} (ev : (t : Term) → Result (Reduced W t)) (k : Nat) :
    (walls : List (Dim × Term)) → Result { v // FieldsOn W k walls v }
  | [] => .ok ⟨_,.nil⟩
  | (r,t) :: rest => do
    if e : r.faces = [] then return ⟨_,.empty e (← fieldsOn ev k rest).property⟩
    let ⟨.intro _ j _ [],h⟩ ← ev t | throw "neutral side"
    if e : j = k then
      let next ← fieldsOn ev k rest
      return ⟨_, .cons (e ▸ h) next.property⟩
    throw "different side constructor"

private def keep {W : World} (u : Term) : Result (Reduced W u) := .ok ⟨u,.refl⟩

private def onward {W : World} {u v : Term} (h : Red W u v)
    (ev : (a : Term) → Result (Reduced W a)) : Result (Reduced W u) := do
  let ⟨y, k⟩ ← ev v
  return ⟨y, h.trans k⟩

def head (W : World) : Nat → (u : Term) → Result (Reduced W u)
  | 0, _ => .error "head reduction depth exceeded"
  | n+1, .ref i _ =>
    match h : W.defs[i]? with
    | some _ => onward (.delta h) (head W n)
    | none => keep _
  | n+1, .ann _ _ => onward .ann (head W n)
  | n+1, .app f _ => do
    match ← head W n f with
    | ⟨.lam _, h⟩ => onward ((Red.app h).trans .beta) (head W n)
    | ⟨_, h⟩ => return ⟨_,.app h⟩
  | n+1, .fst p => do
    match ← head W n p with
    | ⟨.pair _ _, h⟩ => onward ((Red.fst h).trans .first) (head W n)
    | ⟨_, h⟩ => return ⟨_,.fst h⟩
  | n+1, .snd p => do
    match ← head W n p with
    | ⟨.pair _ _, h⟩ => onward ((Red.snd h).trans .second) (head W n)
    | ⟨_, h⟩ => return ⟨_,.snd h⟩
  | n+1, .atp p r _ _ => do
    if h : r = Dim.zero then return ← onward (h ▸ Red.left) (head W n)
    if h : r = Dim.one then return ← onward (h ▸ Red.right) (head W n)
    match ← head W n p with
    | ⟨.line _, h⟩ => onward ((Red.atp h).trans .dbeta) (head W n)
    | ⟨_, h⟩ => return ⟨_,.atp h⟩
  | n+1, .coe a r x => do
    if h : r = Dim.one then return ← onward (h ▸ Red.full) (head W n)
    match ← head W n a with
    | ⟨.hit _, h⟩ => onward ((Red.coe h).trans .constant) (head W n)
    | ⟨.univ _, h⟩ => onward ((Red.coe h).trans .universe) (head W n)
    | ⟨.family _ [] .nil,h⟩ => onward ((Red.coe h).trans .closed) (head W n)
    | ⟨.family i us ps,h⟩ =>
      let ⟨y,hy⟩ ← head W n x
      match e : Term.moveData? W (.family i us ps) r y with
      | some _ => onward ((Red.coe h).trans (.moveData hy e)) (head W n)
      | none => return ⟨_,.coe h⟩
    | ⟨.pi ..,h⟩ => return ⟨_,(Red.coe h).trans .coePi⟩
    | ⟨.sigma ..,h⟩ => return ⟨_,(Red.coe h).trans .coeSigma⟩
    | ⟨.path ..,h⟩ => return ⟨_,(Red.coe h).trans .coePath⟩
    | ⟨b, h⟩ =>
      if e : r = Dim.zero then
        match z : b.across? x with
        | some _ => return ← onward (e ▸ ((Red.coe h).trans (.cross z))) (head W n)
        | none => pure ()
      match z : b.liftFace? r x with
      | some _ => onward ((Red.coe h).trans (.liftFace z)) (head W n)
      | none => return ⟨_,.coe h⟩
  | n+1, .fill .. => onward .fill (head W n)
  | n+1, .hfill a w x r => do
    if h : r = Dim.zero then return ← onward (h ▸ Red.cap) (head W n)
    match h : w.active? with
    | some t =>
      match e : t.applyLine? r with
      | some _ => onward (.wall h e) (head W n)
      | none => keep _
    | none =>
      if r ≠ Dim.one then return ← onward .shorten (head W n)
      match ← head W n a with
      | ⟨.pi ..,h⟩ => return ⟨_,(Red.hfill h).trans .fillPi⟩
      | ⟨.sigma ..,h⟩ => return ⟨_,(Red.hfill h).trans .fillSigma⟩
      | ⟨.path ..,h⟩ => return ⟨_,(Red.hfill h).trans .fillPath⟩
      | ⟨.family i _ _,h⟩ =>
        match z : W.signatures[i]? with
        | some s =>
          if flat : ∀ c ∈ s.constructors, c.arity = 0 then
            if let ⟨.intro _ k _ [],hx⟩ ← head W n x then
              match e : s.constructors[k]? with
              | some _ =>
                if let .ok sides := fieldsOn (head W n) k w.sections then
                  return ⟨_, (Red.hfill h).trans (.ordinary z flat e hx sides.property)⟩
              | none => pure ()
        | none => pure ()
        return ⟨_,.hfill h⟩
      | ⟨.hit i,h⟩ =>
        match k : W.shapes[i]? with
        | some S =>
          if flat : ∀ c ∈ S, c.arity = 0 then
            if let ⟨.cell j p, hx⟩ ← head W n x then
              if e : i = j then
                if let .ok sides := stationary (head W n) i p w then
                  return ⟨_,(Red.hfill h).trans (.discrete k flat (e ▸ hx) sides.property)⟩
        | none => pure ()
        return ⟨_,.hfill h⟩
      | ⟨_,h⟩ => return ⟨_,.hfill h⟩
  | n+1, .glue _ w =>
    match h : w.active? with
    | some (.pair _ _) => onward (.glue h) (head W n)
    | _ => keep _
  | n+1, .pack _ w _ =>
    match h : w.active? with
    | some _ => onward (.pack h) (head W n)
    | none => keep _
  | n+1, .unglue a x => do
    match t : a.faceMap? x with
    | some _ => return ← onward (.onFace t) (head W n)
    | none => pure ()
    match ← head W n x with
    | ⟨.pack _ _ _, h⟩ => onward ((Red.unpack h).trans .unglue) (head W n)
    | ⟨y, h⟩ =>
      match t : y.project? with
      | some _ => onward ((Red.unpack h).trans (.project t)) (head W n)
      | none => return ⟨_,.unpack h⟩
  | n+1, .intro d k xs ds =>
    match h : Term.boundary? W d k xs ds with
    | some _ => onward (.boundary h) (head W n)
    | none => keep _
  | n+1, .ind d m w x => do
    match ← head W n x with
    | ⟨.intro _ k xs ds, h⟩ =>
      match z : Term.induction? W d m w k xs ds with
      | some _ => onward ((Red.ind h).trans (.recurse z)) (head W n)
      | none => return ⟨_,.ind h⟩
    | ⟨.hfill _ _ _ r,h⟩ =>
      match hd : d with
      | .family i _ _ =>
        match z : W.signatures[i]? with
        | some s =>
          if hi : s.constructors.any (fun c => c.arity > 0) then
            if hr : r = Dim.one then
              return ← onward ((Red.ind h).trans (hd ▸ hr ▸ Red.indFill z hi)) (head W n)
        | none => pure ()
      | _ => pure ()
      return ⟨_, .ind h⟩
    | ⟨_,h⟩ => return ⟨_, .ind h⟩
  | _+1, .cell i p =>
    match h : W.shapes[i]? with
    | some S => .ok ⟨_,.cell h (Shape.reduces S p)⟩
    | none => keep _
  | n+1, .elim i _ w x => do
    match ← head W n x with
    | ⟨.cell j p, h⟩ =>
      if e : i = j then
        match k : w.method? p with
        | some _ => return ← onward ((Red.elim (e ▸ h)).trans (.method k)) (head W n)
        | none => pure ()
      return ⟨_,.elim h⟩
    | ⟨.hfill (.hit j) _ _ _, h⟩ =>
      if e : i = j then
        match k : W.shapes[i]? with
        | some S =>
          if a : S.any (fun c => c.arity > 0) then
            return ← onward ((Red.elim (e ▸ h)).trans (.elimFill k a)) (head W n)
        | none => pure ()
      return ⟨_,.elim h⟩
    | ⟨_, h⟩ => return ⟨_,.elim h⟩
  | _+1, u => keep u

end Jihoo.Higher
