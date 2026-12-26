import Std.Data.HashMap
/-! The frontier search as a program (core Lean only, so that it can be compiled). -/
namespace Integ

/-- One step of the sweep: which slot the new vertex takes, which slots hold its earlier neighbours,
which slots are forgotten afterwards. -/
structure Step where
  slot : Nat
  nb : List Nat
  clr : List Nat

/-- A frontier: slot `p` holds `(label, size)`; label `0` means nothing is recorded. -/
abbrev Fr := List (Nat × Nat)

@[inline] def Fr.at (s : Fr) (p : Nat) : Nat × Nat := s.getD p (0, 0)

/-- Join the piece in slot `p` with the piece in the last slot `w`. -/
def joinS (w : Nat) (s : Fr) (p : Nat) : Fr :=
  let a := s.at p
  let b := s.at w
  if a.1 = 0 ∨ b.1 = 0 ∨ a.1 = b.1 then s
  else
    let k := a.2 + b.2
    s.map fun e => if e.1 = a.1 ∨ e.1 = b.1 then (b.1, k) else e

/-- Rename labels: the label of a piece becomes one more than the first slot showing it. -/
def canon (s : Fr) : Fr :=
  let l := s.map Prod.fst
  s.map fun e => if e.1 = 0 then (0, 0) else (l.idxOf e.1 + 1, e.2)

def forget (s : Fr) (l : List Nat) : Fr := l.foldl (fun s p => s.set p (0, 0)) s

/-- New vertex deleted. -/
def delS (st : Step) (s : Fr) : Fr := canon (forget s (st.slot :: st.clr))

/-- New vertex kept, before the size test: slot `w` is an extra slot for the new vertex. -/
def keepS (w : Nat) (st : Step) (s : Fr) : Fr := st.nb.foldl (joinS w) (s ++ [(w + 1, 1)])

def keepT (w : Nat) (st : Step) (s : Fr) : Fr :=
  canon (forget ((s.set st.slot (s.at w)).take w) st.clr)

/-! ### Packing a frontier into one number (correctness is tested at run time) -/
def encode (w J : Nat) (s : Fr) : Nat :=
  let sz := s.zipIdx.foldr (fun (e, i) acc => if e.1 = i + 1 then acc * (J + 1) + e.2 else acc) 0
  s.foldr (fun e acc => acc * (w + 1) + e.1) sz

def decLabels (w : Nat) : Nat → Nat → List Nat × Nat
  | 0, c => ([], c)
  | k + 1, c => let r := decLabels w k (c / (w + 1)); (c % (w + 1) :: r.1, r.2)

def decSizes (J : Nat) : List Nat → Nat → Nat → Array Nat → Fr
  | [], _, _, _ => []
  | x :: l, i, c, a =>
    if x = 0 then (0, 0) :: decSizes J l (i + 1) c (a.push 0)
    else if x = i + 1 then
      let k := c % (J + 1); (x, k) :: decSizes J l (i + 1) (c / (J + 1)) (a.push k)
    else let k := a.getD (x - 1) 0; (x, k) :: decSizes J l (i + 1) c (a.push k)

def decode (w J c : Nat) : Fr := let r := decLabels w w c; decSizes J r.1 0 r.2 #[]

abbrev Tab := Std.HashMap Nat Nat

/-- Insert, keeping the smaller cost; `none` if the packed number does not unpack to `s`. -/
def put (w J : Nat) (m : Option Tab) (s : Fr) (c : Nat) : Option Tab :=
  match m with
  | none => none
  | some m =>
    let k := encode w J s
    if decode w J k = s then
      match m[k]? with
      | none => some (m.insert k c)
      | some d => if c < d then some (m.insert k c) else some m
    else none

/-- Successors of one frontier. `ah` is a proved bound for what lies ahead, `B` the budget. -/
def expand (w J B ah : Nat) (st : Step) (m : Option Tab) (kc : Nat × Nat) : Option Tab :=
  let s := decode w J kc.1
  let m1 := if kc.2 + 1 + ah ≤ B then put w J m (delS st s) (kc.2 + 1) else m
  if kc.2 + ah ≤ B then
    let u := keepS w st s
    if (u.at w).2 ≤ J then put w J m1 (keepT w st u) kc.2 else m1
  else m1

def level (w J B ah : Nat) (st : Step) (m : Tab) : Option Tab :=
  m.toList.foldl (expand w J B ah st) (some ∅)

/-- `true` if the table becomes empty at some level. -/
def refute (w J B : Nat) : List (Step × Nat) → Tab → Bool
  | [], _ => false
  | (st, ah) :: l, m =>
    match level w J B ah st m with
    | none => false
    | some m' => if m'.isEmpty then true else refute w J B l m'

def emptyFr (w : Nat) : Fr := List.replicate w (0, 0)

def startTab (w J : Nat) : Option Tab := put w J (some ∅) (emptyFr w) 0

/-- Checks the whole list of bounds. `l` pairs step `t` with the bound claimed for `{t+1, ...}`;
`b` is the bound claimed for `{t, ...}`. -/
def check (w J : Nat) : Nat → List (Step × Nat) → Bool
  | b, [] => b = 0
  | b, (st, ah) :: l =>
    check w J ah l &&
      (decide (b ≤ ah) || (decide (b = ah + 1) &&
        match startTab w J with
        | none => false
        | some m => refute w J ah ((st, ah) :: l) m))


/-- Row by row sweep of the `n × n` board. -/
def sqStep (n t : Nat) : Step :=
  let r := t / n; let c := t % n
  ⟨c, (if r = 0 then [] else [c]) ++ (if c = 0 then [] else [c - 1]), []⟩

/-- Triangle of side `n`: rows `r = n-1, ..., 0`, row `r` has positions `0, ..., r`. -/
def triPos (n : Nat) : List (Nat × Nat) :=
  (List.range n).flatMap fun i => (List.range (n - i)).map fun c => (n - 1 - i, c)

def triStep (n : Nat) (rc : Nat × Nat) : Step :=
  let r := rc.1; let c := rc.2
  ⟨c, (if r + 1 = n then [] else [c, c + 1]) ++ (if c = 0 then [] else [c - 1]),
    if c = r ∧ r + 1 < n then [r + 1] else []⟩

def sqSteps (n : Nat) : List Step := (List.range (n * n)).map (sqStep n)
def triSteps (n : Nat) : List Step := (triPos n).map (triStep n)

end Integ
