import Integ.Bridge
import Run.Sq9
/-! # The board `square 9` has integrity 29. -/
namespace Integ
open Finset

/-- An optimal pattern: `0` = deleted; equal positive numbers = same piece. -/
def picSq9 : List (List ℕ) :=
  [
    [1, 1, 1, 1, 1, 0, 2, 2, 2],
    [1, 1, 1, 1, 0, 2, 2, 2, 2],
    [1, 1, 1, 0, 3, 0, 2, 2, 2],
    [0, 1, 0, 3, 3, 3, 0, 2, 2],
    [4, 0, 3, 3, 3, 3, 3, 0, 2],
    [4, 4, 0, 3, 3, 3, 0, 5, 0],
    [4, 4, 4, 0, 3, 0, 5, 5, 5],
    [4, 4, 4, 4, 0, 5, 5, 5, 5],
    [4, 4, 4, 0, 5, 5, 5, 5, 5]]

def labSq9 (p : Fin 9 × Fin 9) : ℕ := (picSq9.getD p.1.val []).getD p.2.val 0

theorem planSq9 : planOK (square 9) (sqNum 9 (by decide)) (sqSteps 9) 9 = true := by
  decide +kernel

theorem square_9_lower : ∀ x ∈ totals (square 9), 29 ≤ x := by
  refine lower_total (plan_of_ok planSq9) ⟨40, by decide, Sq9.L1, Sq9.len1, Sq9.ok1⟩ ?_
  intro J h1 h2
  interval_cases J
  · exact ⟨40, by decide, Sq9.L1, Sq9.len1, Sq9.ok1⟩
  · exact ⟨27, by decide, Sq9.L2, Sq9.len2, Sq9.ok2⟩
  · exact ⟨26, by decide, Sq9.L3, Sq9.len3, Sq9.ok3⟩
  · exact ⟨25, by decide, Sq9.L4, Sq9.len4, Sq9.ok4⟩
  · exact ⟨24, by decide, Sq9.L5, Sq9.len5, Sq9.ok5⟩
  · exact ⟨23, by decide, Sq9.L6, Sq9.len6, Sq9.ok6⟩
  · exact ⟨22, by decide, Sq9.L7, Sq9.len7, Sq9.ok7⟩
  · exact ⟨21, by decide, Sq9.L8, Sq9.len8, Sq9.ok8⟩
  · exact ⟨20, by decide, Sq9.L9, Sq9.len9, Sq9.ok9⟩
  · exact ⟨19, by decide, Sq9.L10, Sq9.len10, Sq9.ok10⟩
  · exact ⟨18, by decide, Sq9.L11, Sq9.len11, Sq9.ok11⟩
  · exact ⟨17, by decide, Sq9.L12, Sq9.len12, Sq9.ok12⟩
  · exact ⟨16, by decide, Sq9.L13, Sq9.len13, Sq9.ok13⟩
  · exact ⟨15, by decide, Sq9.L14, Sq9.len14, Sq9.ok14⟩
  · exact ⟨14, by decide, Sq9.L15, Sq9.len15, Sq9.ok15⟩
  · exact ⟨13, by decide, Sq9.L16, Sq9.len16, Sq9.ok16⟩
  · exact ⟨12, by decide, Sq9.L17, Sq9.len17, Sq9.ok17⟩
  · exact ⟨11, by decide, Sq9.L18, Sq9.len18, Sq9.ok18⟩
  · exact ⟨10, by decide, Sq9.L19, Sq9.len19, Sq9.ok19⟩
  · exact ⟨9, by decide, Sq9.L20, Sq9.len20, Sq9.ok20⟩
  · exact ⟨8, by decide, Sq9.L21, Sq9.len21, Sq9.ok21⟩
  · exact ⟨7, by decide, Sq9.L22, Sq9.len22, Sq9.ok22⟩
  · exact ⟨6, by decide, Sq9.L23, Sq9.len23, Sq9.ok23⟩
  · exact ⟨5, by decide, Sq9.L24, Sq9.len24, Sq9.ok24⟩
  · exact ⟨4, by decide, Sq9.L25, Sq9.len25, Sq9.ok25⟩
  · exact ⟨3, by decide, Sq9.L26, Sq9.len26, Sq9.ok26⟩
  · exact ⟨2, by decide, Sq9.L27, Sq9.len27, Sq9.ok27⟩
  · exact ⟨1, by decide, Sq9.L28, Sq9.len28, Sq9.ok28⟩

theorem square_9_upper : 29 ∈ totals (square 9) := by
  have a : (univ.filter fun p => labSq9 p = 0).card = 16 := by decide +kernel
  have b : largest (square 9) (univ.filter fun p => labSq9 p = 0) ≤ 13 := by
    refine upper_total _ labSq9 13 ?_ ?_
    · have h : ∀ u v, labSq9 u ≠ 0 → labSq9 v ≠ 0 → (square 9).Adj u v →
          labSq9 u = labSq9 v := by decide +kernel
      intro u v hu hv; exact h u v (by simpa using hu) (by simpa using hv)
    · have h : ∀ u, labSq9 u ≠ 0 →
          (univ.filter fun v => labSq9 v ≠ 0 ∧ labSq9 v = labSq9 u).card ≤ 13 := by
        decide +kernel
      intro u hu
      have := h u (by simpa using hu)
      simpa using this
  have c := square_9_lower _ ⟨univ.filter fun p => labSq9 p = 0, rfl⟩
  refine ⟨univ.filter fun p => labSq9 p = 0, ?_⟩
  dsimp only at c ⊢
  omega

/-- **The least possible total for `square 9` is 29.** -/
theorem square_9 : IsLeast (totals (square 9)) 29 := ⟨square_9_upper, square_9_lower⟩

end Integ
