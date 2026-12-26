import Integ.Bridge
import PrunedSearch
/-! The pruned search is right as well. -/
namespace Integ
open Finset
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {kept : V → Prop}

theorem domFr_spec {a b : Fr} (h : domFr a b = true) (p : ℕ) :
    (a.at p).1 = (b.at p).1 ∧ (a.at p).2 ≤ (b.at p).2 := by
  unfold domFr at h
  rw [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨hl, h⟩ := h
  by_cases hp : p < a.length
  · have hq : p < b.length := hl ▸ hp
    have := h (a[p], b[p]) (by
      rw [List.mem_iff_getElem]
      exact ⟨p, by simp [hp, hq], by simp⟩)
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at this
    simpa [Fr.at, List.getD_eq_getElem?_getD, hp, hq] using this
  · rw [at_ge hp, at_ge (hl ▸ hp)]; exact ⟨rfl, le_refl _⟩

/-- Recording smaller sizes keeps the description true. -/
theorem Rep.shrink {h : ℕ → V} {R : Set V} {s s' : Fr} (H : Rep G kept h R s)
    (hd : ∀ p, (s'.at p).1 = (s.at p).1 ∧ (s'.at p).2 ≤ (s.at p).2) : Rep G kept h R s' := by
  obtain ⟨A, hA, hB⟩ := H
  refine ⟨A, fun p hp => ?_, fun p q hp hq => ?_⟩
  · rw [(hd p).1] at hp
    obtain ⟨a, b, c, d⟩ := hA p hp
    exact ⟨a, b, (hd p).2.trans c, d⟩
  · rw [(hd p).1] at hp ⊢; rw [(hd q).1] at hq ⊢
    exact hB p q hp hq

theorem prune_spec {w J : ℕ} {m m' : Tab} (h : prune w J m = some m') {P : Fr → Prop} {c : ℕ}
    (hP : ∀ a b, domFr a b = true → P b → P a) (H : Has w J m P c) : Has w J m' P c := by
  obtain ⟨k, d, hk, hd, hp⟩ := H
  unfold prune at h
  dsimp only at h
  split_ifs at h with hok
  obtain rfl := Option.some.inj h
  unfold pruneOK at hok
  rw [List.all_eq_true] at hok
  have := hok (k, d) (Std.HashMap.mem_toList_iff_getElem?_eq_some.2 hk)
  unfold coveredBy at this
  dsimp only at this
  split at this
  · rename_i d' e
    exact ⟨k, d', e, (of_decide_eq_true this).trans hd, hp⟩
  · split at this
    · exact absurd this (by simp)
    · rename_i k' _
      split at this
      · exact absurd this (by simp)
      · rename_i d' e
        rw [Bool.and_eq_true] at this
        exact ⟨k', d', e, (of_decide_eq_true this.1).trans hd, hP _ _ this.2 hp⟩

variable {num : ℕ → V} {st : ℕ → Step} {ah : ℕ → ℕ} {w N J : ℕ}

theorem good_shrink {t0 t : ℕ} {a b : Fr} (h : domFr a b = true) (H : Good G kept num st t0 t b) :
    Good G kept num st t0 t a := Rep.shrink H (domFr_spec h)

theorem refuteP_sound (P : Plan G num st w N) (hJ : ∀ A, Chunk G kept A → A.card ≤ J) {t0 B : ℕ}
    (hB : dels kept num t0 N ≤ B) (k : ℕ) : ∀ t, t + k = N → t0 ≤ t →
    (∀ i, t ≤ i → i < N → ah i ≤ dels kept num (i + 1) N) → ∀ m : Tab,
    Has w J m (Good G kept num st t0 t) (dels kept num t0 t) →
    refuteP w J B (rest st ah N t) m = false := by
  induction k with
  | zero => intro t ht _ _ m _; rw [rest_ge (by omega)]; rfl
  | succ k ih =>
    intro t ht h0 hah m ⟨key, d, hk, hd, hP⟩
    have htN : t < N := by omega
    rw [rest_lt htN]
    unfold refuteP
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
      cases hp : prune w J m' with
      | none => rfl
      | some m2 =>
        exact ih (t + 1) (by omega) (by omega) (fun i hi => hah i (by omega)) m2
          (prune_spec hp (fun _ _ => good_shrink) new)

theorem checkP_sound (P : Plan G num st w N) (hJ : ∀ A, Chunk G kept A → A.card ≤ J) (k : ℕ) :
    ∀ t b, t + k = N → checkP w J b (rest st ah N t) = true →
      b ≤ dels kept num t N ∧ ∀ i, t ≤ i → i < N → ah i ≤ dels kept num (i + 1) N := by
  induction k with
  | zero =>
    intro t b ht hc
    rw [rest_ge (by omega)] at hc
    simp only [checkP, decide_eq_true_eq] at hc
    exact ⟨by omega, fun i h1 h2 => by omega⟩
  | succ k ih =>
    intro t b ht hc
    have htN : t < N := by omega
    rw [rest_lt htN] at hc
    unfold checkP at hc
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
        have := refuteP_sound (kept := kept) (ah := ah) P hJ (t0 := t) (B := ah t) (by omega)
          (k + 1) t ht
          (le_refl _) all m (by rw [dels_self]; exact h _ (good_empty t))
        rw [this] at c3; exact absurd c3 (by simp)

/-- **Main soundness theorem.** -/
theorem lower_boundP (steps : List Step) (L : List ℕ) (b : ℕ) (hL : L.length = steps.length)
    (P : Plan G num (fun i => steps.getD i ⟨0, [], []⟩) w steps.length)
    (hc : checkP w J b (steps.zip L) = true) (hJ : ∀ A, Chunk G kept A → A.card ≤ J) :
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
  exact (checkP_sound P hJ steps.length 0 b (by omega) hc).1


/-- A certificate for the pruned search: at least `b` deletions for piece size `J`. -/
def CertP (w : ℕ) (steps : List Step) (J b : ℕ) : Prop :=
  ∃ L : List ℕ, L.length = steps.length ∧ checkP w J b (steps.zip L) = true

theorem lower_totalP [Fintype V] {w T : ℕ} {steps : List Step} {num : ℕ → V}
    (P : Plan G num (fun i => steps.getD i ⟨0, [], []⟩) w steps.length)
    (h0 : ∃ b, T ≤ b ∧ CertP w steps 1 b)
    (h : ∀ J, 1 ≤ J → J < T → ∃ b, T ≤ b + J ∧ CertP w steps J b) :
    ∀ x ∈ totals G, T ≤ x := by
  rintro _ ⟨S, rfl⟩
  dsimp only
  have use : ∀ J b, largest G S ≤ J → CertP w steps J b → b ≤ S.card := by
    rintro J b hJ ⟨L, hL, hc⟩
    exact (lower_boundP (kept := (· ∉ S)) steps L b hL P hc
      (fun A hA => (chunk_le hA).trans hJ)).trans (dels_le S num _ P.inj)
  rcases Nat.lt_or_ge (largest G S) T with hlt | hge
  · rcases Nat.eq_zero_or_pos (largest G S) with hz | hp
    · obtain ⟨b, h1, h2⟩ := h0
      have := use 1 b (by omega) h2; omega
    · obtain ⟨b, h1, h2⟩ := h _ hp hlt
      have := use _ b le_rfl h2; omega
  · omega

end Integ
