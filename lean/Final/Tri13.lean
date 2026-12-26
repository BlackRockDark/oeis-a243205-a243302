import Integ.Bridge
import Run.Tri13
/-! # The board `triangle 13` has integrity 36. -/
namespace Integ
open Finset

/-- An optimal pattern: `0` = deleted; equal positive numbers = same piece. -/
def picTri13 : List (List ℕ) :=
  [
    [6],
    [6, 6],
    [6, 6, 6],
    [6, 6, 6, 0],
    [0, 6, 6, 0, 5],
    [4, 0, 6, 0, 5, 5],
    [4, 4, 0, 0, 5, 5, 5],
    [4, 4, 0, 2, 0, 5, 5, 5],
    [4, 4, 0, 2, 2, 0, 5, 5, 5],
    [0, 0, 0, 2, 2, 2, 0, 0, 0, 0],
    [1, 1, 1, 0, 2, 2, 0, 3, 3, 3, 3],
    [1, 1, 1, 1, 0, 2, 2, 0, 3, 3, 3, 3],
    [1, 1, 1, 1, 1, 0, 2, 2, 0, 3, 3, 3, 3]]

def labTri13 (p : TriPt 13) : ℕ := (picTri13.getD p.1.val []).getD p.2.val 0

theorem planTri13 : planOK (triangle 13) (triNum 13 (by decide)) (triSteps 13) 13 = true := by
  decide +kernel

theorem triangle_13_lower : ∀ x ∈ totals (triangle 13), 36 ≤ x := by
  refine lower_total (plan_of_ok planTri13) ⟨60, by decide, Tri13.L1, Tri13.len1, Tri13.ok1⟩ ?_
  intro J h1 h2
  interval_cases J
  · exact ⟨60, by decide, Tri13.L1, Tri13.len1, Tri13.ok1⟩
  · exact ⟨34, by decide, Tri13.L2, Tri13.len2, Tri13.ok2⟩
  · exact ⟨33, by decide, Tri13.L3, Tri13.len3, Tri13.ok3⟩
  · exact ⟨32, by decide, Tri13.L4, Tri13.len4, Tri13.ok4⟩
  · exact ⟨31, by decide, Tri13.L5, Tri13.len5, Tri13.ok5⟩
  · exact ⟨30, by decide, Tri13.L6, Tri13.len6, Tri13.ok6⟩
  · exact ⟨29, by decide, Tri13.L7, Tri13.len7, Tri13.ok7⟩
  · exact ⟨28, by decide, Tri13.L8, Tri13.len8, Tri13.ok8⟩
  · exact ⟨27, by decide, Tri13.L9, Tri13.len9, Tri13.ok9⟩
  · exact ⟨26, by decide, Tri13.L10, Tri13.len10, Tri13.ok10⟩
  · exact ⟨25, by decide, Tri13.L11, Tri13.len11, Tri13.ok11⟩
  · exact ⟨24, by decide, Tri13.L12, Tri13.len12, Tri13.ok12⟩
  · exact ⟨23, by decide, Tri13.L13, Tri13.len13, Tri13.ok13⟩
  · exact ⟨22, by decide, Tri13.L14, Tri13.len14, Tri13.ok14⟩
  · exact ⟨21, by decide, Tri13.L15, Tri13.len15, Tri13.ok15⟩
  · exact ⟨20, by decide, Tri13.L16, Tri13.len16, Tri13.ok16⟩
  · exact ⟨19, by decide, Tri13.L17, Tri13.len17, Tri13.ok17⟩
  · exact ⟨18, by decide, Tri13.L18, Tri13.len18, Tri13.ok18⟩
  · exact ⟨17, by decide, Tri13.L19, Tri13.len19, Tri13.ok19⟩
  · exact ⟨16, by decide, Tri13.L20, Tri13.len20, Tri13.ok20⟩
  · exact ⟨15, by decide, Tri13.L21, Tri13.len21, Tri13.ok21⟩
  · exact ⟨14, by decide, Tri13.L22, Tri13.len22, Tri13.ok22⟩
  · exact ⟨13, by decide, Tri13.L23, Tri13.len23, Tri13.ok23⟩
  · exact ⟨12, by decide, Tri13.L24, Tri13.len24, Tri13.ok24⟩
  · exact ⟨11, by decide, Tri13.L25, Tri13.len25, Tri13.ok25⟩
  · exact ⟨10, by decide, Tri13.L26, Tri13.len26, Tri13.ok26⟩
  · exact ⟨9, by decide, Tri13.L27, Tri13.len27, Tri13.ok27⟩
  · exact ⟨8, by decide, Tri13.L28, Tri13.len28, Tri13.ok28⟩
  · exact ⟨7, by decide, Tri13.L29, Tri13.len29, Tri13.ok29⟩
  · exact ⟨6, by decide, Tri13.L30, Tri13.len30, Tri13.ok30⟩
  · exact ⟨5, by decide, Tri13.L31, Tri13.len31, Tri13.ok31⟩
  · exact ⟨4, by decide, Tri13.L32, Tri13.len32, Tri13.ok32⟩
  · exact ⟨3, by decide, Tri13.L33, Tri13.len33, Tri13.ok33⟩
  · exact ⟨2, by decide, Tri13.L34, Tri13.len34, Tri13.ok34⟩
  · exact ⟨1, by decide, Tri13.L35, Tri13.len35, Tri13.ok35⟩

theorem triangle_13_upper : 36 ∈ totals (triangle 13) := by
  have a : (univ.filter fun p => labTri13 p = 0).card = 24 := by decide +kernel
  have b : largest (triangle 13) (univ.filter fun p => labTri13 p = 0) ≤ 12 := by
    refine upper_total _ labTri13 12 ?_ ?_
    · have h : ∀ u v, labTri13 u ≠ 0 → labTri13 v ≠ 0 → (triangle 13).Adj u v →
          labTri13 u = labTri13 v := by decide +kernel
      intro u v hu hv; exact h u v (by simpa using hu) (by simpa using hv)
    · have h : ∀ u, labTri13 u ≠ 0 →
          (univ.filter fun v => labTri13 v ≠ 0 ∧ labTri13 v = labTri13 u).card ≤ 12 := by
        decide +kernel
      intro u hu
      have := h u (by simpa using hu)
      simpa using this
  have c := triangle_13_lower _ ⟨univ.filter fun p => labTri13 p = 0, rfl⟩
  refine ⟨univ.filter fun p => labTri13 p = 0, ?_⟩
  dsimp only at c ⊢
  omega

/-- **The least possible total for `triangle 13` is 36.** -/
theorem triangle_13 : IsLeast (totals (triangle 13)) 36 := ⟨triangle_13_upper, triangle_13_lower⟩

end Integ
