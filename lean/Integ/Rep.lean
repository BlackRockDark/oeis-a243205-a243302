import Integ.Core
/-! Frontiers describe families of disjoint connected chunks; each program step keeps this true. -/
namespace Integ
open Finset
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {kept : V → Prop}

theorem Chunk.of_mem_kept {A : Finset V} (h : Chunk G kept A) : ∀ v ∈ A, kept v := by
  induction h with
  | single v h => intro x hx; rw [Finset.mem_singleton] at hx; exact hx ▸ h
  | join A B a b _ _ _ _ _ iA iB =>
    intro x hx; rcases Finset.mem_union.1 hx with h | h
    · exact iA x h
    · exact iB x h

/-- `h p` is the vertex held in slot `p`; all chunks lie in `R`. -/
def Rep (G : SimpleGraph V) (kept : V → Prop) (h : ℕ → V) (R : Set V) (s : Fr) : Prop :=
  ∃ A : ℕ → Finset V,
    (∀ p, (s.at p).1 ≠ 0 →
      Chunk G kept (A p) ∧ h p ∈ A p ∧ (s.at p).2 ≤ (A p).card ∧ ∀ v ∈ A p, v ∈ R) ∧
    (∀ p q, (s.at p).1 ≠ 0 → (s.at q).1 ≠ 0 →
      ((s.at p).1 = (s.at q).1 → A p = A q) ∧ ((s.at p).1 ≠ (s.at q).1 → Disjoint (A p) (A q)))

variable {h : ℕ → V} {R : Set V} {s : Fr}

theorem at_ge {p : ℕ} (hp : ¬ p < s.length) : s.at p = (0, 0) := by
  unfold Fr.at; exact List.getD_eq_default _ _ (not_lt.1 hp)

theorem at_lt_of_ne {p : ℕ} (hp : (s.at p).1 ≠ 0) : p < s.length := by
  by_contra hc
  exact hp (by rw [at_ge hc])

/-- Forgetting slots and renaming labels injectively is harmless. -/
theorem Rep.relabel {s' : Fr} (H : Rep G kept h R s)
    (h0 : ∀ p, (s'.at p).1 ≠ 0 → (s.at p).1 ≠ 0 ∧ (s'.at p).2 = (s.at p).2)
    (h1 : ∀ p q, (s'.at p).1 ≠ 0 → (s'.at q).1 ≠ 0 →
      ((s'.at p).1 = (s'.at q).1 ↔ (s.at p).1 = (s.at q).1)) : Rep G kept h R s' := by
  obtain ⟨A, hA, hB⟩ := H
  refine ⟨A, fun p hp => ?_, fun p q hp hq => ?_⟩
  · obtain ⟨a, b⟩ := h0 p hp
    rw [b]; exact hA p a
  · rw [Ne, h1 p q hp hq]
    exact hB p q (h0 p hp).1 (h0 q hq).1

theorem at_set (s : Fr) (p q : ℕ) (e : ℕ × ℕ) (hp : p < s.length) :
    (Fr.at (s.set p e) q) = if q = p then e else s.at q := by
  unfold Fr.at
  by_cases hq : q = p
  · subst hq; simp [List.getD_eq_getElem?_getD, hp]
  · simp [List.getD_eq_getElem?_getD, List.getElem?_set, hq, Ne.symm hq]

theorem at_set0 (s : Fr) (p q : ℕ) :
    (Fr.at (s.set p (0, 0)) q) = if q = p then (0, 0) else s.at q := by
  by_cases hp : p < s.length
  · exact at_set s p q _ hp
  · rw [List.set_eq_of_length_le (not_lt.1 hp)]
    split_ifs with hq
    · subst hq; exact at_ge hp
    · rfl

theorem Rep.set0 (H : Rep G kept h R s) (p : ℕ) : Rep G kept h R (s.set p (0, 0)) := by
  refine H.relabel (fun q hq => ?_) (fun q r hq hr => ?_)
  · rw [at_set0] at hq ⊢; split_ifs at hq ⊢ with hc
    · exact absurd rfl hq
    · exact ⟨hq, rfl⟩
  · rw [at_set0] at hq hr ⊢; rw [at_set0]
    split_ifs at hq hr ⊢ <;> first | exact absurd rfl hq | exact absurd rfl hr | exact Iff.rfl

theorem Rep.forget (H : Rep G kept h R s) (l : List ℕ) : Rep G kept h R (forget s l) := by
  induction l generalizing s with
  | nil => exact H
  | cons p l ih => exact ih (H.set0 p)

theorem at_canon (s : Fr) (p : ℕ) :
    (canon s).at p = if (s.at p).1 = 0 then (0, 0)
      else ((s.map Prod.fst).idxOf (s.at p).1 + 1, (s.at p).2) := by
  unfold canon Fr.at
  by_cases hp : p < s.length
  · simp [List.getD_eq_getElem?_getD, hp]
  · simp [List.getD_eq_getElem?_getD, hp]

theorem Rep.canon (H : Rep G kept h R s) : Rep G kept h R (canon s) := by
  refine H.relabel (fun q hq => ?_) (fun q r hq hr => ?_)
  · rw [at_canon] at hq ⊢; split_ifs at hq ⊢ with hc
    · exact absurd rfl hq
    · exact ⟨hc, rfl⟩
  · rw [at_canon] at hq hr ⊢; rw [at_canon]
    split_ifs at hq hr ⊢ with h1 h2
    all_goals first | exact absurd rfl hq | exact absurd rfl hr | skip
    have m : ∀ q, (s.at q).1 ≠ 0 → (s.at q).1 ∈ s.map Prod.fst := by
      intro q hq
      have hl := at_lt_of_ne hq
      rw [List.mem_map]
      exact ⟨s[q], List.getElem_mem hl, by simp [Fr.at, List.getD_eq_getElem?_getD, hl]⟩
    simp only [Nat.add_right_cancel_iff]
    constructor
    · intro e; exact (List.idxOf_inj (m q h1)).1 e
    · intro e; rw [e]

theorem at_joinS (w : ℕ) (s : Fr) (p q : ℕ) :
    (joinS w s p).at q =
      if (s.at p).1 = 0 ∨ (s.at w).1 = 0 ∨ (s.at p).1 = (s.at w).1 then s.at q
      else if (s.at q).1 = (s.at p).1 ∨ (s.at q).1 = (s.at w).1 then
        ((s.at w).1, (s.at p).2 + (s.at w).2) else s.at q := by
  unfold joinS
  by_cases hc : (s.at p).1 = 0 ∨ (s.at w).1 = 0 ∨ (s.at p).1 = (s.at w).1
  · simp only [hc, ite_true]
  · simp only [hc, ite_false]
    push Not at hc
    by_cases hq : q < s.length
    · simp [Fr.at, List.getD_eq_getElem?_getD, hq]
    · have : s.at q = (0, 0) := at_ge hq
      rw [this]
      have h1 : ¬ ((0 : ℕ) = (s.at p).1 ∨ (0 : ℕ) = (s.at w).1) := by
        rintro (h | h)
        · exact hc.1 h.symm
        · exact hc.2.1 h.symm
      simp only [h1, ite_false]
      unfold Fr.at
      rw [List.getD_eq_default]; simpa using hq

theorem joinS_label (w : ℕ) (s : Fr) (p : ℕ) : ((joinS w s p).at w).1 = (s.at w).1 := by
  rw [at_joinS]; split_ifs with h1 h2
  · rfl
  · rfl
  · exact absurd (Or.inr rfl) h2

theorem joinS_length (w : ℕ) (s : Fr) (p : ℕ) : (joinS w s p).length = s.length := by
  unfold joinS; dsimp only; split_ifs <;> simp

theorem Rep.joinS (H : Rep G kept h R s) (w p : ℕ) (hadj : G.Adj (h p) (h w)) :
    Rep G kept h R (joinS w s p) := by
  by_cases hc : (s.at p).1 = 0 ∨ (s.at w).1 = 0 ∨ (s.at p).1 = (s.at w).1
  · have : Integ.joinS w s p = s := by unfold Integ.joinS; simp only [hc, ite_true]
    rw [this]; exact H
  obtain ⟨A, hA, hB⟩ := H
  have hat := at_joinS w s p
  simp only [hc, ite_false] at hat
  push Not at hc
  obtain ⟨hp, hw, hpw⟩ := hc
  have ap := hA p hp
  have aw := hA w hw
  have hd : Disjoint (A p) (A w) := (hB p w hp hw).2 hpw
  let M : ℕ → Prop := fun q => (s.at q).1 = (s.at p).1 ∨ (s.at q).1 = (s.at w).1
  have hM : ∀ q, M q → (Integ.joinS w s p).at q = ((s.at w).1, (s.at p).2 + (s.at w).2) := by
    intro q hq; rw [hat q, ite_eq_left hq]
  have hN : ∀ q, ¬ M q → (Integ.joinS w s p).at q = s.at q := by
    intro q hq; rw [hat q, ite_eq_right hq]
  have hz : ∀ q, M q → (s.at q).1 ≠ 0 := by
    rintro q (h | h)
    · rw [h]; exact hp
    · rw [h]; exact hw
  classical
  refine ⟨fun q => if M q then A p ∪ A w else A q, fun q hq => ?_, fun q r hq hr => ?_⟩
  · by_cases m : M q
    · simp only [m, ite_true, hM q m]
      refine ⟨.join _ _ _ _ ap.1 aw.1 ap.2.1 aw.2.1 hadj, ?_, ?_, ?_⟩
      · rcases m with m | m
        · rw [← (hB q p (by rw [m]; exact hp) hp).1 m]
          exact Finset.mem_union_left _ (hA q (by rw [m]; exact hp)).2.1
        · rw [← (hB q w (by rw [m]; exact hw) hw).1 m]
          exact Finset.mem_union_right _ (hA q (by rw [m]; exact hw)).2.1
      · rw [Finset.card_union_of_disjoint hd]; exact Nat.add_le_add ap.2.2.1 aw.2.2.1
      · intro v hv; rcases Finset.mem_union.1 hv with hv | hv
        · exact ap.2.2.2 v hv
        · exact aw.2.2.2 v hv
    · rw [hN q m] at hq
      simp only [m, ite_false, hN q m]
      exact hA q hq
  · by_cases mq : M q <;> by_cases mr : M r
    · simp only [mq, mr, ite_true, hM q mq, hM r mr]; exact ⟨fun _ => trivial, fun h => absurd rfl h⟩
    · rw [hN r mr] at hr
      simp only [mq, mr, ite_true, ite_false, hM q mq, hN r mr]
      have m1 : (s.at p).1 ≠ (s.at r).1 := fun e => mr (Or.inl e.symm)
      have m2 : (s.at w).1 ≠ (s.at r).1 := fun e => mr (Or.inr e.symm)
      exact ⟨fun e => absurd e m2, fun _ =>
        Finset.disjoint_union_left.2 ⟨(hB p r hp hr).2 m1, (hB w r hw hr).2 m2⟩⟩
    · rw [hN q mq] at hq
      simp only [mq, mr, ite_true, ite_false, hM r mr, hN q mq]
      have m1 : (s.at q).1 ≠ (s.at p).1 := fun e => mq (Or.inl e)
      have m2 : (s.at q).1 ≠ (s.at w).1 := fun e => mq (Or.inr e)
      exact ⟨fun e => absurd e m2, fun _ =>
        Finset.disjoint_union_right.2 ⟨(hB q p hq hp).2 m1, (hB q w hq hw).2 m2⟩⟩
    · rw [hN q mq] at hq; rw [hN r mr] at hr
      simp only [mq, mr, ite_false, hN q mq, hN r mr]
      exact hB q r hq hr

/-- A new kept vertex `v` enters in the extra slot `w`. -/
theorem Rep.push (H : Rep G kept h R s) {w : ℕ} (hl : s.length = w)
    (hlab : ∀ p, (s.at p).1 ≤ w) {v : V} (hv : kept v) (hR : v ∉ R) :
    Rep G kept (Function.update h w v) (insert v R) (s ++ [(w + 1, 1)]) := by
  obtain ⟨A, hA, hB⟩ := H
  have a1 : ∀ p, p ≠ w → Fr.at (s ++ [(w + 1, 1)]) p = s.at p := by
    intro p hp
    unfold Fr.at
    rcases lt_or_gt_of_ne hp with hp | hp
    · rw [List.getD_append _ _ _ _ (hl ▸ hp : p < s.length)]
    · rw [List.getD_eq_default _ _ (by rw [List.length_append]; simp; omega),
        List.getD_eq_default _ _ (by omega)]
  have a2 : Fr.at (s ++ [(w + 1, 1)]) w = (w + 1, 1) := by
    subst hl; simp [Fr.at, List.getD_eq_getElem?_getD]
  refine ⟨Function.update A w {v}, fun p hp => ?_, fun p q hp hq => ?_⟩
  · by_cases e : p = w
    · subst e
      simp only [Function.update_self, a2, Finset.card_singleton, Finset.mem_singleton]
      exact ⟨.single v hv, trivial, le_refl _, fun x hx => hx ▸ Set.mem_insert _ _⟩
    · rw [a1 p e] at hp ⊢
      simp only [Function.update_of_ne e]
      obtain ⟨b1, b2, b3, b4⟩ := hA p hp
      exact ⟨b1, b2, b3, fun x hx => Set.mem_insert_of_mem _ (b4 x hx)⟩
  · have dis : ∀ p, p ≠ w → (s.at p).1 ≠ 0 → Disjoint (A p) {v} := by
      intro p _ hp
      rw [Finset.disjoint_singleton_right]
      exact fun hm => hR ((hA p hp).2.2.2 v hm)
    by_cases e : p = w <;> by_cases f : q = w
    · subst e; subst f; simp
    · subst e
      rw [a1 q f] at hq ⊢
      simp only [Function.update_self, Function.update_of_ne f, a2]
      have := hlab q
      exact ⟨fun h => by omega, fun _ => (dis q f hq).symm⟩
    · subst f
      rw [a1 p e] at hp ⊢
      simp only [Function.update_self, Function.update_of_ne e, a2]
      have := hlab p
      exact ⟨fun h => by omega, fun _ => dis p e hp⟩
    · rw [a1 p e] at hp ⊢; rw [a1 q f] at hq ⊢
      simp only [Function.update_of_ne e, Function.update_of_ne f]
      exact hB p q hp hq

/-- The extra slot `w` is moved to slot `c`. -/
theorem Rep.move (H : Rep G kept h R s) {w c : ℕ} (hc : c < w) (hl : s.length = w + 1)
    (h' : ℕ → V) (hh : ∀ p, p < w → h' p = if p = c then h w else h p) :
    Rep G kept h' R ((s.set c (s.at w)).take w) := by
  obtain ⟨A, hA, hB⟩ := H
  have key : ∀ p, p < w → Fr.at ((s.set c (s.at w)).take w) p = s.at (if p = c then w else p) := by
    intro p hp
    have : Fr.at ((s.set c (s.at w)).take w) p = Fr.at (s.set c (s.at w)) p := by
      unfold Fr.at; simp [List.getD_eq_getElem?_getD, hp]
    rw [this, at_set _ _ _ _ (by omega)]
    split_ifs <;> rfl
  have lt : ∀ p, (Fr.at ((s.set c (s.at w)).take w) p).1 ≠ 0 → p < w := by
    intro p hp; have := at_lt_of_ne hp; simp at this; omega
  refine ⟨fun p => A (if p = c then w else p), fun p hp => ?_, fun p q hp hq => ?_⟩
  · have hpw := lt p hp
    rw [key p hpw] at hp ⊢
    have := hA _ hp
    rw [hh p hpw]
    change Chunk G kept (A (if p = c then w else p)) ∧ _ ∈ A (if p = c then w else p) ∧
      _ ≤ (A (if p = c then w else p)).card ∧ ∀ v ∈ A (if p = c then w else p), v ∈ R
    split_ifs at this ⊢ <;> exact this
  · have hpw := lt p hp
    have hqw := lt q hq
    rw [key p hpw] at hp ⊢; rw [key q hqw] at hq ⊢
    exact hB _ _ hp hq

/-- Holder and region may change where nothing is recorded. -/
theorem Rep.mono (H : Rep G kept h R s) {h' : ℕ → V} {R' : Set V} (hR : R ⊆ R')
    (hh : ∀ p, (s.at p).1 ≠ 0 → h' p = h p) : Rep G kept h' R' s := by
  obtain ⟨A, hA, hB⟩ := H
  refine ⟨A, fun p hp => ?_, hB⟩
  obtain ⟨a, b, c, d⟩ := hA p hp
  exact ⟨a, hh p hp ▸ b, c, fun v hv => hR (d v hv)⟩

end Integ
