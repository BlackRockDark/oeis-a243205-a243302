import Integ.Bridge
import Run.Sq11
/-! # The board `square 11` has integrity 41. -/
namespace Integ
open Finset

/-- An optimal pattern: `0` = deleted; equal positive numbers = same piece. -/
def picSq11 : List (List ℕ) :=
  [
    [1, 1, 1, 1, 1, 1, 0, 2, 2, 2, 2],
    [1, 1, 1, 1, 1, 1, 0, 2, 2, 2, 2],
    [1, 1, 1, 1, 0, 0, 2, 2, 2, 2, 2],
    [1, 1, 1, 0, 3, 3, 0, 2, 2, 2, 2],
    [0, 1, 0, 3, 3, 3, 3, 0, 2, 2, 2],
    [4, 0, 3, 3, 3, 3, 3, 3, 0, 0, 0],
    [4, 4, 0, 3, 3, 3, 3, 0, 5, 5, 5],
    [4, 4, 4, 0, 3, 3, 3, 0, 5, 5, 5],
    [4, 4, 4, 4, 0, 3, 0, 5, 5, 5, 5],
    [4, 4, 4, 4, 4, 0, 5, 5, 5, 5, 5],
    [4, 4, 4, 4, 4, 0, 5, 5, 5, 5, 5]]

def labSq11 (p : Fin 11 × Fin 11) : ℕ := (picSq11.getD p.1.val []).getD p.2.val 0

theorem planSq11 : planOK (square 11) (sqNum 11 (by decide)) (sqSteps 11) 11 = true := by
  decide +kernel

theorem square_11_lower : ∀ x ∈ totals (square 11), 41 ≤ x := by
  refine lower_total (plan_of_ok planSq11) ⟨60, by decide, Sq11.L1, Sq11.len1, Sq11.ok1⟩ ?_
  intro J h1 h2
  interval_cases J
  · exact ⟨60, by decide, Sq11.L1, Sq11.len1, Sq11.ok1⟩
  · exact ⟨39, by decide, Sq11.L2, Sq11.len2, Sq11.ok2⟩
  · exact ⟨38, by decide, Sq11.L3, Sq11.len3, Sq11.ok3⟩
  · exact ⟨37, by decide, Sq11.L4, Sq11.len4, Sq11.ok4⟩
  · exact ⟨36, by decide, Sq11.L5, Sq11.len5, Sq11.ok5⟩
  · exact ⟨35, by decide, Sq11.L6, Sq11.len6, Sq11.ok6⟩
  · exact ⟨34, by decide, Sq11.L7, Sq11.len7, Sq11.ok7⟩
  · exact ⟨33, by decide, Sq11.L8, Sq11.len8, Sq11.ok8⟩
  · exact ⟨32, by decide, Sq11.L9, Sq11.len9, Sq11.ok9⟩
  · exact ⟨31, by decide, Sq11.L10, Sq11.len10, Sq11.ok10⟩
  · exact ⟨30, by decide, Sq11.L11, Sq11.len11, Sq11.ok11⟩
  · exact ⟨29, by decide, Sq11.L12, Sq11.len12, Sq11.ok12⟩
  · exact ⟨28, by decide, Sq11.L13, Sq11.len13, Sq11.ok13⟩
  · exact ⟨27, by decide, Sq11.L14, Sq11.len14, Sq11.ok14⟩
  · exact ⟨26, by decide, Sq11.L15, Sq11.len15, Sq11.ok15⟩
  · exact ⟨25, by decide, Sq11.L16, Sq11.len16, Sq11.ok16⟩
  · exact ⟨24, by decide, Sq11.L17, Sq11.len17, Sq11.ok17⟩
  · exact ⟨23, by decide, Sq11.L18, Sq11.len18, Sq11.ok18⟩
  · exact ⟨22, by decide, Sq11.L19, Sq11.len19, Sq11.ok19⟩
  · exact ⟨21, by decide, Sq11.L20, Sq11.len20, Sq11.ok20⟩
  · exact ⟨20, by decide, Sq11.L21, Sq11.len21, Sq11.ok21⟩
  · exact ⟨19, by decide, Sq11.L22, Sq11.len22, Sq11.ok22⟩
  · exact ⟨18, by decide, Sq11.L23, Sq11.len23, Sq11.ok23⟩
  · exact ⟨17, by decide, Sq11.L24, Sq11.len24, Sq11.ok24⟩
  · exact ⟨16, by decide, Sq11.L25, Sq11.len25, Sq11.ok25⟩
  · exact ⟨15, by decide, Sq11.L26, Sq11.len26, Sq11.ok26⟩
  · exact ⟨14, by decide, Sq11.L27, Sq11.len27, Sq11.ok27⟩
  · exact ⟨13, by decide, Sq11.L28, Sq11.len28, Sq11.ok28⟩
  · exact ⟨12, by decide, Sq11.L29, Sq11.len29, Sq11.ok29⟩
  · exact ⟨11, by decide, Sq11.L30, Sq11.len30, Sq11.ok30⟩
  · exact ⟨10, by decide, Sq11.L31, Sq11.len31, Sq11.ok31⟩
  · exact ⟨9, by decide, Sq11.L32, Sq11.len32, Sq11.ok32⟩
  · exact ⟨8, by decide, Sq11.L33, Sq11.len33, Sq11.ok33⟩
  · exact ⟨7, by decide, Sq11.L34, Sq11.len34, Sq11.ok34⟩
  · exact ⟨6, by decide, Sq11.L35, Sq11.len35, Sq11.ok35⟩
  · exact ⟨5, by decide, Sq11.L36, Sq11.len36, Sq11.ok36⟩
  · exact ⟨4, by decide, Sq11.L37, Sq11.len37, Sq11.ok37⟩
  · exact ⟨3, by decide, Sq11.L38, Sq11.len38, Sq11.ok38⟩
  · exact ⟨2, by decide, Sq11.L39, Sq11.len39, Sq11.ok39⟩
  · exact ⟨1, by decide, Sq11.L40, Sq11.len40, Sq11.ok40⟩

theorem square_11_upper : 41 ∈ totals (square 11) := by
  have a : (univ.filter fun p => labSq11 p = 0).card = 21 := by decide +kernel
  have b : largest (square 11) (univ.filter fun p => labSq11 p = 0) ≤ 20 := by
    refine upper_total _ labSq11 20 ?_ ?_
    · have h : ∀ u v, labSq11 u ≠ 0 → labSq11 v ≠ 0 → (square 11).Adj u v →
          labSq11 u = labSq11 v := by decide +kernel
      intro u v hu hv; exact h u v (by simpa using hu) (by simpa using hv)
    · have h : ∀ u, labSq11 u ≠ 0 →
          (univ.filter fun v => labSq11 v ≠ 0 ∧ labSq11 v = labSq11 u).card ≤ 20 := by
        decide +kernel
      intro u hu
      have := h u (by simpa using hu)
      simpa using this
  have c := square_11_lower _ ⟨univ.filter fun p => labSq11 p = 0, rfl⟩
  refine ⟨univ.filter fun p => labSq11 p = 0, ?_⟩
  dsimp only at c ⊢
  omega

/-- **The least possible total for `square 11` is 41.** -/
theorem square_11 : IsLeast (totals (square 11)) 41 := ⟨square_11_upper, square_11_lower⟩

end Integ
