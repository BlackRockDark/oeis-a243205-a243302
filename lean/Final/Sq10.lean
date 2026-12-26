import Integ.Bridge
import Run.Sq10
/-! # The board `square 10` has integrity 36. -/
namespace Integ
open Finset

/-- An optimal pattern: `0` = deleted; equal positive numbers = same piece. -/
def picSq10 : List (List ℕ) :=
  [
    [1, 1, 1, 1, 1, 1, 1, 1, 0, 2],
    [1, 0, 0, 1, 1, 1, 0, 0, 2, 2],
    [0, 3, 3, 0, 1, 0, 2, 2, 2, 2],
    [3, 3, 3, 3, 0, 4, 0, 2, 2, 2],
    [3, 3, 3, 0, 4, 4, 4, 0, 2, 2],
    [3, 3, 0, 4, 4, 4, 4, 4, 0, 2],
    [3, 0, 5, 0, 4, 4, 4, 0, 6, 0],
    [0, 5, 5, 5, 0, 4, 0, 6, 6, 6],
    [5, 5, 5, 5, 5, 0, 6, 6, 6, 6],
    [5, 5, 5, 5, 0, 6, 6, 6, 6, 6]]

def labSq10 (p : Fin 10 × Fin 10) : ℕ := (picSq10.getD p.1.val []).getD p.2.val 0

theorem planSq10 : planOK (square 10) (sqNum 10 (by decide)) (sqSteps 10) 10 = true := by
  decide +kernel

theorem square_10_lower : ∀ x ∈ totals (square 10), 36 ≤ x := by
  refine lower_total (plan_of_ok planSq10) ⟨50, by decide, Sq10.L1, Sq10.len1, Sq10.ok1⟩ ?_
  intro J h1 h2
  interval_cases J
  · exact ⟨50, by decide, Sq10.L1, Sq10.len1, Sq10.ok1⟩
  · exact ⟨34, by decide, Sq10.L2, Sq10.len2, Sq10.ok2⟩
  · exact ⟨33, by decide, Sq10.L3, Sq10.len3, Sq10.ok3⟩
  · exact ⟨32, by decide, Sq10.L4, Sq10.len4, Sq10.ok4⟩
  · exact ⟨31, by decide, Sq10.L5, Sq10.len5, Sq10.ok5⟩
  · exact ⟨30, by decide, Sq10.L6, Sq10.len6, Sq10.ok6⟩
  · exact ⟨29, by decide, Sq10.L7, Sq10.len7, Sq10.ok7⟩
  · exact ⟨28, by decide, Sq10.L8, Sq10.len8, Sq10.ok8⟩
  · exact ⟨27, by decide, Sq10.L9, Sq10.len9, Sq10.ok9⟩
  · exact ⟨26, by decide, Sq10.L10, Sq10.len10, Sq10.ok10⟩
  · exact ⟨25, by decide, Sq10.L11, Sq10.len11, Sq10.ok11⟩
  · exact ⟨24, by decide, Sq10.L12, Sq10.len12, Sq10.ok12⟩
  · exact ⟨23, by decide, Sq10.L13, Sq10.len13, Sq10.ok13⟩
  · exact ⟨22, by decide, Sq10.L14, Sq10.len14, Sq10.ok14⟩
  · exact ⟨21, by decide, Sq10.L15, Sq10.len15, Sq10.ok15⟩
  · exact ⟨20, by decide, Sq10.L16, Sq10.len16, Sq10.ok16⟩
  · exact ⟨19, by decide, Sq10.L17, Sq10.len17, Sq10.ok17⟩
  · exact ⟨18, by decide, Sq10.L18, Sq10.len18, Sq10.ok18⟩
  · exact ⟨17, by decide, Sq10.L19, Sq10.len19, Sq10.ok19⟩
  · exact ⟨16, by decide, Sq10.L20, Sq10.len20, Sq10.ok20⟩
  · exact ⟨15, by decide, Sq10.L21, Sq10.len21, Sq10.ok21⟩
  · exact ⟨14, by decide, Sq10.L22, Sq10.len22, Sq10.ok22⟩
  · exact ⟨13, by decide, Sq10.L23, Sq10.len23, Sq10.ok23⟩
  · exact ⟨12, by decide, Sq10.L24, Sq10.len24, Sq10.ok24⟩
  · exact ⟨11, by decide, Sq10.L25, Sq10.len25, Sq10.ok25⟩
  · exact ⟨10, by decide, Sq10.L26, Sq10.len26, Sq10.ok26⟩
  · exact ⟨9, by decide, Sq10.L27, Sq10.len27, Sq10.ok27⟩
  · exact ⟨8, by decide, Sq10.L28, Sq10.len28, Sq10.ok28⟩
  · exact ⟨7, by decide, Sq10.L29, Sq10.len29, Sq10.ok29⟩
  · exact ⟨6, by decide, Sq10.L30, Sq10.len30, Sq10.ok30⟩
  · exact ⟨5, by decide, Sq10.L31, Sq10.len31, Sq10.ok31⟩
  · exact ⟨4, by decide, Sq10.L32, Sq10.len32, Sq10.ok32⟩
  · exact ⟨3, by decide, Sq10.L33, Sq10.len33, Sq10.ok33⟩
  · exact ⟨2, by decide, Sq10.L34, Sq10.len34, Sq10.ok34⟩
  · exact ⟨1, by decide, Sq10.L35, Sq10.len35, Sq10.ok35⟩

theorem square_10_upper : 36 ∈ totals (square 10) := by
  have a : (univ.filter fun p => labSq10 p = 0).card = 23 := by decide +kernel
  have b : largest (square 10) (univ.filter fun p => labSq10 p = 0) ≤ 13 := by
    refine upper_total _ labSq10 13 ?_ ?_
    · have h : ∀ u v, labSq10 u ≠ 0 → labSq10 v ≠ 0 → (square 10).Adj u v →
          labSq10 u = labSq10 v := by decide +kernel
      intro u v hu hv; exact h u v (by simpa using hu) (by simpa using hv)
    · have h : ∀ u, labSq10 u ≠ 0 →
          (univ.filter fun v => labSq10 v ≠ 0 ∧ labSq10 v = labSq10 u).card ≤ 13 := by
        decide +kernel
      intro u hu
      have := h u (by simpa using hu)
      simpa using this
  have c := square_10_lower _ ⟨univ.filter fun p => labSq10 p = 0, rfl⟩
  refine ⟨univ.filter fun p => labSq10 p = 0, ?_⟩
  dsimp only at c ⊢
  omega

/-- **The least possible total for `square 10` is 36.** -/
theorem square_10 : IsLeast (totals (square 10)) 36 := ⟨square_10_upper, square_10_lower⟩

end Integ
