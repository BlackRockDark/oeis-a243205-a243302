import Integ.Defs
import Integ.Sweep
/-! From the sweep to the statements about boards. -/
namespace Integ
open Finset
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}

theorem chunk_comp {S A : Finset V} (h : Chunk G (· ∉ S) A) :
    ∃ c : (G.induce {v | v ∉ S}).ConnectedComponent, ∀ v ∈ A, ∃ hv : v ∈ {v | v ∉ S},
      (G.induce {v | v ∉ S}).connectedComponentMk ⟨v, hv⟩ = c := by
  induction h with
  | single v h =>
    refine ⟨(G.induce {v | v ∉ S}).connectedComponentMk ⟨v, h⟩, ?_⟩
    intro x hx; obtain rfl := Finset.mem_singleton.1 hx; exact ⟨h, rfl⟩
  | join A B a b _ _ ha hb hab iA iB =>
    obtain ⟨c, hc⟩ := iA
    obtain ⟨d, hd⟩ := iB
    obtain ⟨ka, ea⟩ := hc a ha
    obtain ⟨kb, eb⟩ := hd b hb
    have : c = d := by
      rw [← ea, ← eb, SimpleGraph.ConnectedComponent.eq]
      exact SimpleGraph.Adj.reachable (by simpa using hab)
    subst this
    exact ⟨c, fun x hx => (Finset.mem_union.1 hx).elim (hc x) (hd x)⟩

theorem le_largest (S : Finset V) (c : (G.induce {v | v ∉ S}).ConnectedComponent) :
    c.supp.ncard ≤ largest G S := by
  unfold largest
  exact le_ciSup (f := fun c : (G.induce {v | v ∉ S}).ConnectedComponent => c.supp.ncard)
    (Set.finite_range _).bddAbove c

theorem kept_iff {S : Finset V} (x : {v | v ∉ S}) : x.val ∉ S := x.prop

theorem chunk_le {S A : Finset V} (h : Chunk G (· ∉ S) A) : A.card ≤ largest G S := by
  classical
  obtain ⟨c, hc⟩ := chunk_comp h
  have h1 : (A : Set V) ⊆ Subtype.val '' c.supp := by
    intro v hv
    obtain ⟨k, e⟩ := hc v hv
    exact ⟨⟨v, k⟩, e, rfl⟩
  have h2 : A.card ≤ c.supp.ncard := by
    rw [← Set.ncard_coe_finset A, ← Set.ncard_image_of_injective c.supp Subtype.val_injective]
    exact Set.ncard_le_ncard h1 (Set.toFinite _)
  exact h2.trans (le_largest S c)

theorem dels_le (S : Finset V) (num : ℕ → V) (N : ℕ)
    (inj : ∀ i < N, ∀ j < N, num i = num j → i = j) : dels (· ∉ S) num 0 N ≤ S.card := by
  classical
  unfold dels
  refine Finset.card_le_card_of_injOn num ?_ ?_
  · intro i hi
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, not_not] at hi
    exact hi.2
  · intro i hi j hj e
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_Ico] at hi hj
    have a := hi.1
    have b := hj.1
    exact inj i a.2 j b.2 e

/-- A certificate: for this piece size `J`, at least `b` deletions are needed. -/
def Cert (w : ℕ) (steps : List Step) (J b : ℕ) : Prop :=
  ∃ L : List ℕ, L.length = steps.length ∧ check w J b (steps.zip L) = true

theorem lower_total {w T : ℕ} {steps : List Step} {num : ℕ → V}
    (P : Plan G num (fun i => steps.getD i ⟨0, [], []⟩) w steps.length)
    (h0 : ∃ b, T ≤ b ∧ Cert w steps 1 b)
    (h : ∀ J, 1 ≤ J → J < T → ∃ b, T ≤ b + J ∧ Cert w steps J b) :
    ∀ x ∈ totals G, T ≤ x := by
  rintro _ ⟨S, rfl⟩
  dsimp only
  have use : ∀ J b, largest G S ≤ J → Cert w steps J b → b ≤ S.card := by
    rintro J b hJ ⟨L, hL, hc⟩
    exact (lower_bound (kept := (· ∉ S)) steps L b hL P hc
      (fun A hA => (chunk_le hA).trans hJ)).trans (dels_le S num _ P.inj)
  rcases Nat.lt_or_ge (largest G S) T with hlt | hge
  · rcases Nat.eq_zero_or_pos (largest G S) with hz | hp
    · obtain ⟨b, h1, h2⟩ := h0
      have := use 1 b (by omega) h2; omega
    · obtain ⟨b, h1, h2⟩ := h _ hp hlt
      have := use _ b le_rfl h2; omega
  · omega

/-- Upper bound from a deletion set and a labelling that is constant along kept edges. -/
theorem upper_total (S : Finset V) (lab : V → ℕ) (j : ℕ)
    (h1 : ∀ u v, u ∉ S → v ∉ S → G.Adj u v → lab u = lab v)
    (h2 : ∀ u, u ∉ S → (univ.filter fun v => v ∉ S ∧ lab v = lab u).card ≤ j) :
    largest G S ≤ j := by
  classical
  unfold largest
  refine ciSup_le' fun c => ?_
  induction c using SimpleGraph.ConnectedComponent.ind with
  | _ u =>
  have key : ∀ x y : {v | v ∉ S}, (G.induce {v | v ∉ S}).Reachable x y → lab x = lab y := by
    rintro x y ⟨p⟩
    induction p with
    | nil => rfl
    | cons e _ ih => exact (h1 _ _ (kept_iff _) (kept_iff _) (by simpa using e)).trans ih
  refine le_trans ?_ (h2 u.val (kept_iff u))
  rw [← Set.ncard_image_of_injective _ Subtype.val_injective, ← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard ?_ (Set.toFinite _)
  rintro _ ⟨x, hx, rfl⟩
  simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
  exact ⟨kept_iff x, key x u (SimpleGraph.ConnectedComponent.exact hx)⟩

/-! ### The two families of boards -/

def sqNum (n : ℕ) (hn : 0 < n) (t : ℕ) : Fin n × Fin n :=
  (⟨t / n % n, Nat.mod_lt _ hn⟩, ⟨t % n, Nat.mod_lt _ hn⟩)

def triNum (n : ℕ) (hn : 0 < n) (t : ℕ) : TriPt n :=
  let rc := (triPos n).getD t (0, 0)
  ⟨⟨rc.1 % n, Nat.mod_lt _ hn⟩, ⟨rc.2 % (rc.1 % n + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩⟩

/-- The conditions of `Plan` as a finite check. -/
def planOK (G : SimpleGraph V) [DecidableRel G.Adj] (num : ℕ → V) (steps : List Step) (w : ℕ) :
    Bool :=
  let f := fun i => steps.getD i ⟨0, [], []⟩
  decide (((List.range steps.length).map num).Nodup) &&
  (List.range steps.length).all fun t => decide ((f t).slot < w) &&
    (f t).nb.all fun p => decide (p < w) && decide (G.Adj (num (hold f t p)) (num t))

theorem plan_of_ok [DecidableRel G.Adj] {num : ℕ → V} {steps : List Step} {w : ℕ}
    (h : planOK G num steps w = true) :
    Plan G num (fun i => steps.getD i ⟨0, [], []⟩) w steps.length := by
  unfold planOK at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, fun t ht => (h2 t ht).1, fun t ht p hp => (h2 t ht).2 p hp⟩
  intro i hi j hj e
  exact List.inj_on_of_nodup_map h1 (List.mem_range.2 hi) (List.mem_range.2 hj) e

end Integ
