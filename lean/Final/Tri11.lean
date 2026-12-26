import Integ.Bridge
import Run.Tri11
/-! # The board `triangle 11` has integrity 29. -/
namespace Integ
open Finset

/-- An optimal pattern: `0` = deleted; equal positive numbers = same piece. -/
def picTri11 : List (List ℕ) :=
  [
    [4],
    [4, 4],
    [4, 4, 4],
    [4, 4, 4, 4],
    [0, 0, 0, 4, 0],
    [3, 3, 3, 0, 0, 2],
    [3, 3, 3, 3, 3, 0, 2],
    [3, 3, 3, 3, 3, 0, 2, 2],
    [0, 0, 0, 0, 0, 0, 2, 2, 2],
    [1, 1, 1, 1, 1, 1, 0, 2, 2, 2],
    [1, 1, 1, 1, 1, 1, 1, 0, 2, 2, 2]]

def labTri11 (p : TriPt 11) : ℕ := (picTri11.getD p.1.val []).getD p.2.val 0

theorem planTri11 : planOK (triangle 11) (triNum 11 (by decide)) (triSteps 11) 11 = true := by
  decide +kernel

theorem triangle_11_lower : ∀ x ∈ totals (triangle 11), 29 ≤ x := by
  refine lower_total (plan_of_ok planTri11) ⟨44, by decide, Tri11.L1, Tri11.len1, Tri11.ok1⟩ ?_
  intro J h1 h2
  interval_cases J
  · exact ⟨44, by decide, Tri11.L1, Tri11.len1, Tri11.ok1⟩
  · exact ⟨27, by decide, Tri11.L2, Tri11.len2, Tri11.ok2⟩
  · exact ⟨26, by decide, Tri11.L3, Tri11.len3, Tri11.ok3⟩
  · exact ⟨25, by decide, Tri11.L4, Tri11.len4, Tri11.ok4⟩
  · exact ⟨24, by decide, Tri11.L5, Tri11.len5, Tri11.ok5⟩
  · exact ⟨23, by decide, Tri11.L6, Tri11.len6, Tri11.ok6⟩
  · exact ⟨22, by decide, Tri11.L7, Tri11.len7, Tri11.ok7⟩
  · exact ⟨21, by decide, Tri11.L8, Tri11.len8, Tri11.ok8⟩
  · exact ⟨20, by decide, Tri11.L9, Tri11.len9, Tri11.ok9⟩
  · exact ⟨19, by decide, Tri11.L10, Tri11.len10, Tri11.ok10⟩
  · exact ⟨18, by decide, Tri11.L11, Tri11.len11, Tri11.ok11⟩
  · exact ⟨17, by decide, Tri11.L12, Tri11.len12, Tri11.ok12⟩
  · exact ⟨16, by decide, Tri11.L13, Tri11.len13, Tri11.ok13⟩
  · exact ⟨15, by decide, Tri11.L14, Tri11.len14, Tri11.ok14⟩
  · exact ⟨14, by decide, Tri11.L15, Tri11.len15, Tri11.ok15⟩
  · exact ⟨13, by decide, Tri11.L16, Tri11.len16, Tri11.ok16⟩
  · exact ⟨12, by decide, Tri11.L17, Tri11.len17, Tri11.ok17⟩
  · exact ⟨11, by decide, Tri11.L18, Tri11.len18, Tri11.ok18⟩
  · exact ⟨10, by decide, Tri11.L19, Tri11.len19, Tri11.ok19⟩
  · exact ⟨9, by decide, Tri11.L20, Tri11.len20, Tri11.ok20⟩
  · exact ⟨8, by decide, Tri11.L21, Tri11.len21, Tri11.ok21⟩
  · exact ⟨7, by decide, Tri11.L22, Tri11.len22, Tri11.ok22⟩
  · exact ⟨6, by decide, Tri11.L23, Tri11.len23, Tri11.ok23⟩
  · exact ⟨5, by decide, Tri11.L24, Tri11.len24, Tri11.ok24⟩
  · exact ⟨4, by decide, Tri11.L25, Tri11.len25, Tri11.ok25⟩
  · exact ⟨3, by decide, Tri11.L26, Tri11.len26, Tri11.ok26⟩
  · exact ⟨2, by decide, Tri11.L27, Tri11.len27, Tri11.ok27⟩
  · exact ⟨1, by decide, Tri11.L28, Tri11.len28, Tri11.ok28⟩

theorem triangle_11_upper : 29 ∈ totals (triangle 11) := by
  have a : (univ.filter fun p => labTri11 p = 0).card = 16 := by decide +kernel
  have b : largest (triangle 11) (univ.filter fun p => labTri11 p = 0) ≤ 13 := by
    refine upper_total _ labTri11 13 ?_ ?_
    · have h : ∀ u v, labTri11 u ≠ 0 → labTri11 v ≠ 0 → (triangle 11).Adj u v →
          labTri11 u = labTri11 v := by decide +kernel
      intro u v hu hv; exact h u v (by simpa using hu) (by simpa using hv)
    · have h : ∀ u, labTri11 u ≠ 0 →
          (univ.filter fun v => labTri11 v ≠ 0 ∧ labTri11 v = labTri11 u).card ≤ 13 := by
        decide +kernel
      intro u hu
      have := h u (by simpa using hu)
      simpa using this
  have c := triangle_11_lower _ ⟨univ.filter fun p => labTri11 p = 0, rfl⟩
  refine ⟨univ.filter fun p => labTri11 p = 0, ?_⟩
  dsimp only at c ⊢
  omega

/-- **The least possible total for `triangle 11` is 29.** -/
theorem triangle_11 : IsLeast (totals (triangle 11)) 29 := ⟨triangle_11_upper, triangle_11_lower⟩

end Integ
