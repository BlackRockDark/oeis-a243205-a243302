import Integ.Bridge
import Run.Tri12
/-! # The board `triangle 12` has integrity 33. -/
namespace Integ
open Finset

/-- An optimal pattern: `0` = deleted; equal positive numbers = same piece. -/
def picTri12 : List (List ℕ) :=
  [
    [5],
    [5, 5],
    [5, 5, 5],
    [5, 5, 5, 0],
    [5, 5, 5, 0, 4],
    [0, 0, 0, 0, 4, 4],
    [3, 3, 3, 3, 0, 4, 4],
    [3, 3, 3, 3, 0, 4, 4, 0],
    [3, 3, 3, 3, 3, 0, 0, 0, 2],
    [0, 0, 0, 0, 0, 0, 2, 2, 2, 2],
    [1, 1, 1, 1, 1, 1, 0, 2, 2, 2, 2],
    [1, 1, 1, 1, 1, 1, 1, 0, 2, 2, 2, 2]]

def labTri12 (p : TriPt 12) : ℕ := (picTri12.getD p.1.val []).getD p.2.val 0

theorem planTri12 : planOK (triangle 12) (triNum 12 (by decide)) (triSteps 12) 12 = true := by
  decide +kernel

theorem triangle_12_lower : ∀ x ∈ totals (triangle 12), 33 ≤ x := by
  refine lower_total (plan_of_ok planTri12) ⟨52, by decide, Tri12.L1, Tri12.len1, Tri12.ok1⟩ ?_
  intro J h1 h2
  interval_cases J
  · exact ⟨52, by decide, Tri12.L1, Tri12.len1, Tri12.ok1⟩
  · exact ⟨31, by decide, Tri12.L2, Tri12.len2, Tri12.ok2⟩
  · exact ⟨30, by decide, Tri12.L3, Tri12.len3, Tri12.ok3⟩
  · exact ⟨29, by decide, Tri12.L4, Tri12.len4, Tri12.ok4⟩
  · exact ⟨28, by decide, Tri12.L5, Tri12.len5, Tri12.ok5⟩
  · exact ⟨27, by decide, Tri12.L6, Tri12.len6, Tri12.ok6⟩
  · exact ⟨26, by decide, Tri12.L7, Tri12.len7, Tri12.ok7⟩
  · exact ⟨25, by decide, Tri12.L8, Tri12.len8, Tri12.ok8⟩
  · exact ⟨24, by decide, Tri12.L9, Tri12.len9, Tri12.ok9⟩
  · exact ⟨23, by decide, Tri12.L10, Tri12.len10, Tri12.ok10⟩
  · exact ⟨22, by decide, Tri12.L11, Tri12.len11, Tri12.ok11⟩
  · exact ⟨21, by decide, Tri12.L12, Tri12.len12, Tri12.ok12⟩
  · exact ⟨20, by decide, Tri12.L13, Tri12.len13, Tri12.ok13⟩
  · exact ⟨19, by decide, Tri12.L14, Tri12.len14, Tri12.ok14⟩
  · exact ⟨18, by decide, Tri12.L15, Tri12.len15, Tri12.ok15⟩
  · exact ⟨17, by decide, Tri12.L16, Tri12.len16, Tri12.ok16⟩
  · exact ⟨16, by decide, Tri12.L17, Tri12.len17, Tri12.ok17⟩
  · exact ⟨15, by decide, Tri12.L18, Tri12.len18, Tri12.ok18⟩
  · exact ⟨14, by decide, Tri12.L19, Tri12.len19, Tri12.ok19⟩
  · exact ⟨13, by decide, Tri12.L20, Tri12.len20, Tri12.ok20⟩
  · exact ⟨12, by decide, Tri12.L21, Tri12.len21, Tri12.ok21⟩
  · exact ⟨11, by decide, Tri12.L22, Tri12.len22, Tri12.ok22⟩
  · exact ⟨10, by decide, Tri12.L23, Tri12.len23, Tri12.ok23⟩
  · exact ⟨9, by decide, Tri12.L24, Tri12.len24, Tri12.ok24⟩
  · exact ⟨8, by decide, Tri12.L25, Tri12.len25, Tri12.ok25⟩
  · exact ⟨7, by decide, Tri12.L26, Tri12.len26, Tri12.ok26⟩
  · exact ⟨6, by decide, Tri12.L27, Tri12.len27, Tri12.ok27⟩
  · exact ⟨5, by decide, Tri12.L28, Tri12.len28, Tri12.ok28⟩
  · exact ⟨4, by decide, Tri12.L29, Tri12.len29, Tri12.ok29⟩
  · exact ⟨3, by decide, Tri12.L30, Tri12.len30, Tri12.ok30⟩
  · exact ⟨2, by decide, Tri12.L31, Tri12.len31, Tri12.ok31⟩
  · exact ⟨1, by decide, Tri12.L32, Tri12.len32, Tri12.ok32⟩

theorem triangle_12_upper : 33 ∈ totals (triangle 12) := by
  have a : (univ.filter fun p => labTri12 p = 0).card = 20 := by decide +kernel
  have b : largest (triangle 12) (univ.filter fun p => labTri12 p = 0) ≤ 13 := by
    refine upper_total _ labTri12 13 ?_ ?_
    · have h : ∀ u v, labTri12 u ≠ 0 → labTri12 v ≠ 0 → (triangle 12).Adj u v →
          labTri12 u = labTri12 v := by decide +kernel
      intro u v hu hv; exact h u v (by simpa using hu) (by simpa using hv)
    · have h : ∀ u, labTri12 u ≠ 0 →
          (univ.filter fun v => labTri12 v ≠ 0 ∧ labTri12 v = labTri12 u).card ≤ 13 := by
        decide +kernel
      intro u hu
      have := h u (by simpa using hu)
      simpa using this
  have c := triangle_12_lower _ ⟨univ.filter fun p => labTri12 p = 0, rfl⟩
  refine ⟨univ.filter fun p => labTri12 p = 0, ?_⟩
  dsimp only at c ⊢
  omega

/-- **The least possible total for `triangle 12` is 33.** -/
theorem triangle_12 : IsLeast (totals (triangle 12)) 33 := ⟨triangle_12_upper, triangle_12_lower⟩

end Integ
