import Integ.Rep
/-! The program is right: a refuted budget really is too small. -/
namespace Integ
open Finset
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {kept : V → Prop}

/-! ### Tables -/

/-- `m` holds an entry that unpacks to a frontier with property `P`, at cost at most `c`. -/
def Has (w J : ℕ) (m : Tab) (P : Fr → Prop) (c : ℕ) : Prop :=
  ∃ k d : ℕ, m[k]? = some d ∧ d ≤ c ∧ P (decode w J k)

def Le (m m' : Tab) : Prop := ∀ k d : ℕ, m[k]? = some d → ∃ d', m'[k]? = some d' ∧ d' ≤ d

theorem Le.refl (m : Tab) : Le m m := fun _ d h => ⟨d, h, le_refl _⟩
theorem Le.trans {a b c : Tab} (h1 : Le a b) (h2 : Le b c) : Le a c := by
  intro k d h
  obtain ⟨d', h', l⟩ := h1 k d h
  obtain ⟨d'', h'', l'⟩ := h2 k d' h'
  exact ⟨d'', h'', l'.trans l⟩
theorem Has.le {w J : ℕ} {m m' : Tab} {P : Fr → Prop} {c : ℕ} (h : Has w J m P c) (l : Le m m') :
    Has w J m' P c := by
  obtain ⟨k, d, a, b, p⟩ := h
  obtain ⟨d', a', b'⟩ := l k d a
  exact ⟨k, d', a', b'.trans b, p⟩

theorem put_spec {w J : ℕ} {m : Option Tab} {s : Fr} {c : ℕ} {m' : Tab}
    (h : put w J m s c = some m') :
    ∃ m0, m = some m0 ∧ Le m0 m' ∧ ∀ P : Fr → Prop, P s → Has w J m' P c := by
  unfold put at h
  cases m with
  | none => simp at h
  | some m0 =>
    refine ⟨m0, rfl, ?_⟩
    dsimp only at h
    by_cases hd : decode w J (encode w J s) = s
    · rw [ite_eq_left hd] at h
      have ins : ∀ d0 : Option ℕ, m0[encode w J s]? = d0 → (∀ d, d0 = some d → c < d) →
          m' = m0.insert (encode w J s) c →
          Le m0 m' ∧ ∀ P : Fr → Prop, P s → Has w J m' P c := by
        rintro d0 hd0 hlt rfl
        constructor
        · intro k d hk
          by_cases e : encode w J s = k
          · subst e
            exact ⟨c, by simp, (hlt d (hd0 ▸ hk)).le⟩
          · exact ⟨d, by rw [Std.HashMap.getElem?_insert]; simp [e, hk], le_refl _⟩
        · intro P hP
          exact ⟨encode w J s, c, by simp, le_refl _, hd.symm ▸ hP⟩
      cases hk : m0[encode w J s]? with
      | none =>
        rw [hk] at h
        exact ins none hk (by simp) (Option.some.inj h).symm
      | some d =>
        rw [hk] at h
        dsimp only at h
        by_cases hcd : c < d
        · rw [ite_eq_left hcd] at h
          exact ins _ hk (by rintro _ ⟨⟩; exact hcd) (Option.some.inj h).symm
        · rw [ite_eq_right hcd] at h
          obtain rfl := Option.some.inj h
          exact ⟨Le.refl _, fun P hP => ⟨_, d, hk, not_lt.1 hcd, hd.symm ▸ hP⟩⟩
    · rw [ite_eq_right hd] at h; exact absurd h (by simp)

theorem expand_spec {w J B ah : ℕ} {st : Step} {m : Option Tab} {kc : ℕ × ℕ} {m' : Tab}
    (h : expand w J B ah st m kc = some m') :
    ∃ m0, m = some m0 ∧ Le m0 m' ∧
      (kc.2 + 1 + ah ≤ B → ∀ P : Fr → Prop, P (delS st (decode w J kc.1)) →
        Has w J m' P (kc.2 + 1)) ∧
      (kc.2 + ah ≤ B → ((keepS w st (decode w J kc.1)).at w).2 ≤ J →
        ∀ P : Fr → Prop, P (keepT w st (keepS w st (decode w J kc.1))) → Has w J m' P kc.2) := by
  unfold expand at h
  dsimp only at h
  -- the table after the first insertion
  have first : ∀ m1, (if kc.2 + 1 + ah ≤ B then put w J m (delS st (decode w J kc.1)) (kc.2 + 1)
      else m) = some m1 → ∃ m0, m = some m0 ∧ Le m0 m1 ∧
      (kc.2 + 1 + ah ≤ B → ∀ P : Fr → Prop, P (delS st (decode w J kc.1)) →
        Has w J m1 P (kc.2 + 1)) := by
    intro m1 h1
    by_cases c1 : kc.2 + 1 + ah ≤ B
    · rw [ite_eq_left c1] at h1
      obtain ⟨m0, a, b, c⟩ := put_spec h1
      exact ⟨m0, a, b, fun _ => c⟩
    · rw [ite_eq_right c1] at h1
      exact ⟨m1, h1, Le.refl _, fun c => absurd c c1⟩
  by_cases c2 : kc.2 + ah ≤ B
  · rw [ite_eq_left c2] at h
    by_cases c3 : ((keepS w st (decode w J kc.1)).at w).2 ≤ J
    · rw [ite_eq_left c3] at h
      obtain ⟨m1, a, b, c⟩ := put_spec h
      obtain ⟨m0, a0, b0, c0⟩ := first m1 a
      exact ⟨m0, a0, b0.trans b, fun x P hP => (c0 x P hP).le b, fun _ _ => c⟩
    · rw [ite_eq_right c3] at h
      obtain ⟨m0, a0, b0, c0⟩ := first m' h
      exact ⟨m0, a0, b0, c0, fun _ x => absurd x c3⟩
  · rw [ite_eq_right c2] at h
    obtain ⟨m0, a0, b0, c0⟩ := first m' h
    exact ⟨m0, a0, b0, c0, fun x => absurd x c2⟩

theorem foldl_spec {w J B ah : ℕ} {st : Step} (l : List (ℕ × ℕ)) {m : Option Tab} {m' : Tab}
    (h : l.foldl (expand w J B ah st) m = some m') :
    ∃ m0, m = some m0 ∧ Le m0 m' ∧ ∀ kc ∈ l, ∃ m1 m2, expand w J B ah st (some m1) kc = some m2 ∧
      Le m2 m' := by
  induction l generalizing m with
  | nil => exact ⟨m', h, Le.refl _, by simp⟩
  | cons a l ih =>
    obtain ⟨m1, h1, l1, r⟩ := ih h
    obtain ⟨m0, h0, l0, -⟩ := expand_spec h1
    refine ⟨m0, h0, l0.trans l1, fun kc hk => ?_⟩
    rcases List.mem_cons.1 hk with rfl | hk
    · exact ⟨m0, m1, h0 ▸ h1, l1⟩
    · exact r kc hk

theorem level_spec {w J B ah : ℕ} {st : Step} {m m' : Tab} (h : level w J B ah st m = some m')
    {k d : ℕ} (hk : m[k]? = some d) :
    (d + 1 + ah ≤ B → ∀ P : Fr → Prop, P (delS st (decode w J k)) → Has w J m' P (d + 1)) ∧
      (d + ah ≤ B → ((keepS w st (decode w J k)).at w).2 ≤ J →
        ∀ P : Fr → Prop, P (keepT w st (keepS w st (decode w J k))) → Has w J m' P d) := by
  obtain ⟨_, _, _, r⟩ := foldl_spec _ h
  obtain ⟨m1, m2, e, l⟩ := r (k, d) (Std.HashMap.mem_toList_iff_getElem?_eq_some.2 hk)
  obtain ⟨_, _, _, a, b⟩ := expand_spec e
  exact ⟨fun x P hP => (a x P hP).le l, fun x y P hP => (b x y P hP).le l⟩

/-! ### Labels and lengths of unpacked frontiers -/

theorem decLabels_spec (w k c : ℕ) :
    (decLabels w k c).1.length = k ∧ ∀ x ∈ (decLabels w k c).1, x ≤ w := by
  induction k generalizing c with
  | zero => simp [decLabels]
  | succ k ih =>
    simp only [decLabels, List.length_cons, List.mem_cons]
    refine ⟨by rw [(ih _).1], ?_⟩
    rintro x (rfl | hx)
    · exact Nat.lt_succ_iff.1 (Nat.mod_lt _ (Nat.succ_pos w))
    · exact (ih _).2 x hx

theorem decSizes_map (J : ℕ) (l : List ℕ) (i c : ℕ) (a : Array ℕ) :
    (decSizes J l i c a).map Prod.fst = l := by
  induction l generalizing i c a with
  | nil => rfl
  | cons x l ih =>
    unfold decSizes
    split_ifs with h1 h2
    · simp [ih, h1]
    · simp [ih]
    · simp [ih]

theorem decode_length (w J c : ℕ) : (decode w J c).length = w := by
  have := congrArg List.length (decSizes_map J (decLabels w w c).1 0 (decLabels w w c).2 #[])
  rw [List.length_map, (decLabels_spec w w c).1] at this
  exact this

theorem decode_label (w J c p : ℕ) : ((decode w J c).at p).1 ≤ w := by
  by_cases hp : p < (decode w J c).length
  · have hm : ((decode w J c).at p).1 ∈ (decode w J c).map Prod.fst := by
      rw [List.mem_map]
      exact ⟨(decode w J c)[p], List.getElem_mem hp, by
        simp [Fr.at, List.getD_eq_getElem?_getD, hp]⟩
    have e : (decode w J c).map Prod.fst = (decLabels w w c).1 := decSizes_map _ _ _ _ _
    rw [e] at hm
    exact (decLabels_spec w w c).2 _ hm
  · rw [at_ge hp]; exact Nat.zero_le _

end Integ
