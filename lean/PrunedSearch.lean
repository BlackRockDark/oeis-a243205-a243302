import Search.Checker
/-! The frontier search with one more rule: a state is thrown away when another state with the same
labels, no larger pieces and no larger cost is kept. Which states to throw away is chosen by code that
nothing is proved about; every single removal is then tested by `pruneOK`. -/
namespace Integ

/-- `a` is at least as good as `b`: same labels, and no recorded size is larger. -/
def domFr (a b : Fr) : Bool :=
  a.length == b.length && (a.zip b).all fun e => e.1.1 == e.2.1 && decide (e.1.2 ≤ e.2.2)

/-- Entry `(k, d)` is in `m'`, or the named entry of `m'` is at least as good. -/
def coveredBy (w J : Nat) (m' : Tab) (D : Std.HashMap Nat Nat) (kd : Nat × Nat) : Bool :=
  match m'[kd.1]? with
  | some d' => decide (d' ≤ kd.2)
  | none =>
    match D[kd.1]? with
    | none => false
    | some k' =>
      match m'[k']? with
      | none => false
      | some d' => decide (d' ≤ kd.2) && domFr (decode w J k') (decode w J kd.1)

def pruneOK (w J : Nat) (m m' : Tab) (D : Std.HashMap Nat Nat) : Bool :=
  m.toList.all (coveredBy w J m' D)

/-! ### The unverified choice -/

structure Ent where
  key : Nat
  cost : Nat
  pack : UInt64
  tot : Nat

/-- Cost and sizes in the bytes of one word (sizes in the order in which `encode` packs them). -/
def packSizes (J : Nat) : Nat → Nat → UInt64 → UInt64 → Nat → UInt64 × Nat
  | 0, _, _, acc, t => (acc, t)
  | f + 1, z, sh, acc, t =>
    if z = 0 then (acc, t)
    else packSizes J f (z / (J + 1)) (sh + 8) (acc ||| ((z % (J + 1)).toUInt64 <<< sh)) (t + z % (J + 1))

def guardBits : UInt64 := 0x8080808080808080

partial def findDom (a : Array Ent) (x : UInt64) (i : Nat) : Option Nat :=
  if h : i < a.size then
    if ((x ||| guardBits) - a[i].pack) &&& guardBits == guardBits then some a[i].key
    else findDom a x (i + 1)
  else none

def chooseBucket (b : Array Ent) (acc : Tab × Std.HashMap Nat Nat) : Tab × Std.HashMap Nat Nat :=
  let b := b.qsort fun x y => x.tot < y.tot
  let r := b.foldl (init := ((#[] : Array Ent), acc.1, acc.2)) fun (kept, m, D) e =>
    match findDom kept e.pack 0 with
    | some k => (kept, m, D.insert e.key k)
    | none => (kept.push e, m.insert e.key e.cost, D)
  r.2

def choose (w J : Nat) (m : Tab) : Tab × Std.HashMap Nat Nat :=
  let q := (w + 1) ^ w
  let bs : Std.HashMap Nat (Array Ent) := m.fold (init := ∅) fun bs k d =>
    let (p, t) := packSizes J 7 (k / q) 8 d.toUInt64 d
    bs.alter (k % q) fun o => some ((o.getD #[]).push ⟨k, d, p, t⟩)
  bs.fold (init := (∅, ∅)) fun acc _ b => chooseBucket b acc

/-- Prune, and test the result; `none` if the test fails. -/
def prune (w J : Nat) (m : Tab) : Option Tab :=
  let r := choose w J m
  if pruneOK w J m r.1 r.2 then some r.1 else none

/-- `true` if the table becomes empty at some level. -/
def refuteP (w J B : Nat) : List (Step × Nat) → Tab → Bool
  | [], _ => false
  | (st, ah) :: l, m =>
    match level w J B ah st m with
    | none => false
    | some m1 => if m1.isEmpty then true else
      match prune w J m1 with
      | none => false
      | some m2 => refuteP w J B l m2

/-- As `check`, with the pruned search. -/
def checkP (w J : Nat) : Nat → List (Step × Nat) → Bool
  | b, [] => b = 0
  | b, (st, ah) :: l =>
    checkP w J ah l &&
      (decide (b ≤ ah) || (decide (b = ah + 1) &&
        match startTab w J with
        | none => false
        | some m => refuteP w J ah ((st, ah) :: l) m))

end Integ
