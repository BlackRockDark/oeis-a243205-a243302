import Integ.Sound
/-! The sweep is right: `check` proves lower bounds for the number of deleted vertices. -/
namespace Integ
open Finset
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {kept : V → Prop}

theorem foldl_joinS (w : ℕ) (h : ℕ → V) (R : Set V) (l : List ℕ) (s : Fr)
    (H : Rep G kept h R s) (hl : ∀ p ∈ l, G.Adj (h p) (h w)) :
    Rep G kept h R (l.foldl (joinS w) s) ∧ (l.foldl (joinS w) s).length = s.length ∧
      ((l.foldl (joinS w) s).at w).1 = (s.at w).1 := by
  induction l generalizing s with
  | nil => exact ⟨H, rfl, rfl⟩
  | cons p l ih =>
    obtain ⟨a, b, c⟩ := ih (joinS w s p) (H.joinS w p (hl p (by simp)))
      (fun q hq => hl q (by simp [hq]))
    exact ⟨a, b.trans (joinS_length _ _ _), c.trans (joinS_label _ _ _)⟩

theorem keepS_rep {h : ℕ → V} {R : Set V} {s : Fr} (H : Rep G kept h R s) {w : ℕ} (st : Step)
    (hl : s.length = w) (hlab : ∀ p, (s.at p).1 ≤ w) {v : V} (hv : kept v) (hR : v ∉ R)
    (hn : ∀ p ∈ st.nb, p < w ∧ G.Adj (h p) v) :
    Rep G kept (Function.update h w v) (insert v R) (keepS w st s) ∧
      (keepS w st s).length = w + 1 ∧ ((keepS w st s).at w).1 = w + 1 := by
  have := foldl_joinS w (Function.update h w v) (insert v R) st.nb (s ++ [(w + 1, 1)])
    (H.push hl hlab hv hR) (by
      intro p hp
      obtain ⟨a, b⟩ := hn p hp
      rw [Function.update_self, Function.update_of_ne a.ne]; exact b)
  refine ⟨this.1, by rw [keepS, this.2.1]; simp [hl], ?_⟩
  rw [keepS, this.2.2]; subst hl; simp [Fr.at, List.getD_eq_getElem?_getD]

/-- The vertex number held in slot `p` just before step `t`. -/
def hold (st : ℕ → Step) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | t + 1, p => if p = (st t).slot then t else hold st t p

open Classical in
/-- Number of deleted vertices among `num a, ..., num (b-1)`. -/
noncomputable def dels (kept : V → Prop) (num : ℕ → V) (a b : ℕ) : ℕ :=
  ((Finset.Ico a b).filter fun i => ¬ kept (num i)).card

theorem dels_self (num : ℕ → V) (a : ℕ) : dels kept num a a = 0 := by simp [dels]

theorem dels_add (num : ℕ → V) {a b c : ℕ} (h1 : a ≤ b) (h2 : b ≤ c) :
    dels kept num a b + dels kept num b c = dels kept num a c := by
  classical
  unfold dels
  rw [← Finset.Ico_union_Ico_eq_Ico h1 h2, Finset.filter_union, Finset.card_union_of_disjoint]
  exact Finset.disjoint_filter_filter (Finset.Ico_disjoint_Ico_consecutive a b c)

theorem dels_kept (num : ℕ → V) {t : ℕ} (h : kept (num t)) : dels kept num t (t + 1) = 0 := by
  classical simp [dels, Finset.filter_singleton, h]
theorem dels_del (num : ℕ → V) {t : ℕ} (h : ¬ kept (num t)) : dels kept num t (t + 1) = 1 := by
  classical simp [dels, Finset.filter_singleton, h]

/-- Everything the program needs to know about the order of the vertices. -/
structure Plan (G : SimpleGraph V) (num : ℕ → V) (st : ℕ → Step) (w N : ℕ) : Prop where
  inj : ∀ i < N, ∀ j < N, num i = num j → i = j
  slot : ∀ t < N, (st t).slot < w
  nb : ∀ t < N, ∀ p ∈ (st t).nb, p < w ∧ G.Adj (num (hold st t p)) (num t)

variable {num : ℕ → V} {st : ℕ → Step} {ah : ℕ → ℕ} {w N J : ℕ}

/-- The state of the sweep that starts at `t0`, just before step `t`. -/
def Good (G : SimpleGraph V) (kept : V → Prop) (num : ℕ → V) (st : ℕ → Step) (t0 t : ℕ) : Fr → Prop :=
  Rep G kept (fun p => num (hold st t p)) (num '' Set.Ico t0 t)

theorem good_del {t0 t : ℕ} {s : Fr} (H : Good G kept num st t0 t s) :
    Good G kept num st t0 (t + 1) (delS (st t) s) := by
  have h0 : Rep G kept (fun p => num (hold st (t + 1) p)) (num '' Set.Ico t0 (t + 1))
      (s.set (st t).slot (0, 0)) := by
    refine (H.set0 (st t).slot).mono (Set.image_mono (Set.Ico_subset_Ico_right (Nat.le_succ t))) ?_
    intro p hp
    rw [at_set0] at hp
    by_cases e : p = (st t).slot
    · simp [e] at hp
    · simp [hold, e]
  exact (h0.forget (st t).clr).canon

theorem good_keep (P : Plan G num st w N) (hJ : ∀ A, Chunk G kept A → A.card ≤ J) {t0 t : ℕ}
    (h0 : t0 ≤ t) (ht : t < N) {s : Fr}
    (hl : s.length = w) (hlab : ∀ p, (s.at p).1 ≤ w) (hv : kept (num t))
    (H : Good G kept num st t0 t s) :
    ((keepS w (st t) s).at w).2 ≤ J ∧
      Good G kept num st t0 (t + 1) (keepT w (st t) (keepS w (st t) s)) := by
  have hR : num t ∉ num '' Set.Ico t0 t := by
    rintro ⟨i, hi, e⟩
    have := P.inj i (hi.2.trans ht) t ht e
    have := hi.2; omega
  obtain ⟨a, b, c⟩ := keepS_rep H (st t) hl hlab hv hR (P.nb t ht)
  constructor
  · obtain ⟨A, hA, -⟩ := a
    obtain ⟨x, -, y, -⟩ := hA w (by rw [c]; omega)
    exact y.trans (hJ _ x)
  · have m := a.move (P.slot t ht) b (fun p => num (hold st (t + 1) p)) (by
      intro p hp
      by_cases e : p = (st t).slot
      · simp [hold, e]
      · simp [hold, e, Function.update_of_ne hp.ne])
    refine Rep.canon (Rep.forget (m.mono ?_ fun _ _ => rfl) _)
    rintro x (rfl | ⟨i, hi, rfl⟩)
    · exact ⟨t, ⟨h0, Nat.lt_succ_self t⟩, rfl⟩
    · exact ⟨i, ⟨hi.1, hi.2.trans (Nat.lt_succ_self t)⟩, rfl⟩

/-- The rest of the plan from step `t` on. -/
def rest (st : ℕ → Step) (ah : ℕ → ℕ) (N t : ℕ) : List (Step × ℕ) :=
  (List.range' t (N - t)).map fun i => (st i, ah i)

theorem rest_lt {t : ℕ} (h : t < N) : rest st ah N t = (st t, ah t) :: rest st ah N (t + 1) := by
  unfold rest
  obtain ⟨k, hk⟩ : ∃ k, N - t = k + 1 := ⟨N - t - 1, by omega⟩
  rw [hk, List.range'_succ, show N - (t + 1) = k by omega]; rfl

theorem rest_ge {t : ℕ} (h : N ≤ t) : rest st ah N t = [] := by
  unfold rest; rw [Nat.sub_eq_zero_of_le h]; rfl

theorem refute_sound (P : Plan G num st w N) (hJ : ∀ A, Chunk G kept A → A.card ≤ J) {t0 B : ℕ}
    (hB : dels kept num t0 N ≤ B) (k : ℕ) : ∀ t, t + k = N → t0 ≤ t →
    (∀ i, t ≤ i → i < N → ah i ≤ dels kept num (i + 1) N) → ∀ m : Tab,
    Has w J m (Good G kept num st t0 t) (dels kept num t0 t) →
    refute w J B (rest st ah N t) m = false := by
  induction k with
  | zero => intro t ht _ _ m _; rw [rest_ge (by omega)]; rfl
  | succ k ih =>
    intro t ht h0 hah m ⟨key, d, hk, hd, hP⟩
    have htN : t < N := by omega
    rw [rest_lt htN]
    unfold refute
    cases hm : level w J B (ah t) (st t) m with
    | none => rfl
    | some m' =>
      have sp := level_spec hm hk
      have e1 := dels_add (kept := kept) num h0 (Nat.le_succ t)
      have e2 := dels_add (kept := kept) num (h0.trans (Nat.le_succ t)) (Nat.succ_le_of_lt htN)
      have e3 := hah t (le_refl _) htN
      simp only [Nat.succ_eq_add_one] at e1 e2
      have new : Has w J m' (Good G kept num st t0 (t + 1)) (dels kept num t0 (t + 1)) := by
        by_cases hv : kept (num t)
        · rw [dels_kept num hv] at e1
          obtain ⟨g1, g2⟩ := good_keep P hJ h0 htN (decode_length w J key)
            (decode_label w J key) hv hP
          obtain ⟨a, b, c, x, y⟩ := sp.2 (by omega) g1 _ g2
          exact ⟨a, b, c, by omega, y⟩
        · rw [dels_del num hv] at e1
          obtain ⟨a, b, c, x, y⟩ := sp.1 (by omega) _ (good_del hP)
          exact ⟨a, b, c, by omega, y⟩
      have ne : m'.isEmpty = false := by
        obtain ⟨a, b, c, -⟩ := new
        rw [Std.HashMap.isEmpty_eq_false_iff_exists_mem]
        exact ⟨a, Std.HashMap.mem_iff_isSome_getElem?.2 (by rw [c]; rfl)⟩
      simp only [ne, Bool.false_eq_true, ite_false]
      exact ih (t + 1) (by omega) (by omega) (fun i hi => hah i (by omega)) m' new

theorem good_empty (t : ℕ) : Good G kept num st t t (emptyFr w) := by
  have : ∀ p, (Fr.at (emptyFr w) p) = (0, 0) := by
    intro p; unfold Fr.at emptyFr
    by_cases h : p < w <;> simp [List.getD_eq_getElem?_getD, List.getElem?_replicate, h]
  exact ⟨fun _ => ∅, fun p hp => absurd (by rw [this]) hp, fun p _ hp => absurd (by rw [this]) hp⟩

theorem check_sound (P : Plan G num st w N) (hJ : ∀ A, Chunk G kept A → A.card ≤ J) (k : ℕ) :
    ∀ t b, t + k = N → check w J b (rest st ah N t) = true →
      b ≤ dels kept num t N ∧ ∀ i, t ≤ i → i < N → ah i ≤ dels kept num (i + 1) N := by
  induction k with
  | zero =>
    intro t b ht hc
    rw [rest_ge (by omega)] at hc
    simp only [check, decide_eq_true_eq] at hc
    exact ⟨by omega, fun i h1 h2 => by omega⟩
  | succ k ih =>
    intro t b ht hc
    have htN : t < N := by omega
    rw [rest_lt htN] at hc
    unfold check at hc
    rw [Bool.and_eq_true] at hc
    obtain ⟨c1, c2⟩ := hc
    obtain ⟨i1, i2⟩ := ih (t + 1) (ah t) (by omega) c1
    have all : ∀ i, t ≤ i → i < N → ah i ≤ dels kept num (i + 1) N := by
      intro i h1 h2
      rcases Nat.eq_or_lt_of_le h1 with rfl | h1
      · exact i1
      · exact i2 i h1 h2
    refine ⟨?_, all⟩
    have mono := dels_add (kept := kept) num (Nat.le_succ t) (Nat.succ_le_of_lt htN)
    simp only [Nat.succ_eq_add_one] at mono
    rw [Bool.or_eq_true, Bool.and_eq_true] at c2
    rcases c2 with c2 | ⟨c2, c3⟩
    · have := of_decide_eq_true c2; omega
    · have hb := of_decide_eq_true c2
      by_contra hlt
      cases hm : startTab w J with
      | none => rw [hm] at c3; exact absurd c3 (by simp)
      | some m =>
        rw [hm] at c3
        dsimp only at c3
        rw [← rest_lt htN] at c3
        obtain ⟨_, _, _, h⟩ := put_spec hm
        have := refute_sound (kept := kept) (ah := ah) P hJ (t0 := t) (B := ah t) (by omega) (k + 1) t ht
          (le_refl _) all m (by rw [dels_self]; exact h _ (good_empty t))
        rw [this] at c3; exact absurd c3 (by simp)

/-- **Main soundness theorem.** -/
theorem lower_bound (steps : List Step) (L : List ℕ) (b : ℕ) (hL : L.length = steps.length)
    (P : Plan G num (fun i => steps.getD i ⟨0, [], []⟩) w steps.length)
    (hc : check w J b (steps.zip L) = true) (hJ : ∀ A, Chunk G kept A → A.card ≤ J) :
    b ≤ dels kept num 0 steps.length := by
  have e : steps.zip L = rest (fun i => steps.getD i ⟨0, [], []⟩) (fun i => L.getD i 0)
      steps.length 0 := by
    unfold rest
    apply List.ext_getElem
    · simp [hL]
    · intro i h1 h2
      have a : i < steps.length := by simp [hL] at h1; exact h1
      have a' : i < L.length := hL ▸ a
      simp [List.getD_eq_getElem?_getD, a, a']
  rw [e] at hc
  exact (check_sound P hJ steps.length 0 b (by omega) hc).1

end Integ
