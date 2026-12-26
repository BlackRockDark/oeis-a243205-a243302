import Integ.Bridge
import Run.Tri10
/-! # The board `triangle 10` has integrity 25. -/
namespace Integ
open Finset

/-- An optimal pattern: `0` = deleted; equal positive numbers = same piece. -/
def picTri10 : List (List ℕ) :=
  [
    [4],
    [4, 4],
    [4, 4, 4],
    [0, 0, 0, 4],
    [3, 3, 3, 0, 4],
    [3, 3, 3, 3, 0, 0],
    [3, 3, 3, 3, 0, 2, 2],
    [0, 0, 0, 0, 0, 2, 2, 2],
    [1, 1, 1, 1, 1, 0, 2, 2, 2],
    [1, 1, 1, 1, 1, 1, 0, 2, 2, 2]]

def labTri10 (p : TriPt 10) : ℕ := (picTri10.getD p.1.val []).getD p.2.val 0

theorem planTri10 : planOK (triangle 10) (triNum 10 (by decide)) (triSteps 10) 10 = true := by
  decide +kernel

theorem triangle_10_lower : ∀ x ∈ totals (triangle 10), 25 ≤ x := by
  refine lower_total (plan_of_ok planTri10) ⟨36, by decide, Tri10.L1, Tri10.len1, Tri10.ok1⟩ ?_
  intro J h1 h2
  interval_cases J
  · exact ⟨36, by decide, Tri10.L1, Tri10.len1, Tri10.ok1⟩
  · exact ⟨23, by decide, Tri10.L2, Tri10.len2, Tri10.ok2⟩
  · exact ⟨22, by decide, Tri10.L3, Tri10.len3, Tri10.ok3⟩
  · exact ⟨21, by decide, Tri10.L4, Tri10.len4, Tri10.ok4⟩
  · exact ⟨20, by decide, Tri10.L5, Tri10.len5, Tri10.ok5⟩
  · exact ⟨19, by decide, Tri10.L6, Tri10.len6, Tri10.ok6⟩
  · exact ⟨18, by decide, Tri10.L7, Tri10.len7, Tri10.ok7⟩
  · exact ⟨17, by decide, Tri10.L8, Tri10.len8, Tri10.ok8⟩
  · exact ⟨16, by decide, Tri10.L9, Tri10.len9, Tri10.ok9⟩
  · exact ⟨15, by decide, Tri10.L10, Tri10.len10, Tri10.ok10⟩
  · exact ⟨14, by decide, Tri10.L11, Tri10.len11, Tri10.ok11⟩
  · exact ⟨13, by decide, Tri10.L12, Tri10.len12, Tri10.ok12⟩
  · exact ⟨12, by decide, Tri10.L13, Tri10.len13, Tri10.ok13⟩
  · exact ⟨11, by decide, Tri10.L14, Tri10.len14, Tri10.ok14⟩
  · exact ⟨10, by decide, Tri10.L15, Tri10.len15, Tri10.ok15⟩
  · exact ⟨9, by decide, Tri10.L16, Tri10.len16, Tri10.ok16⟩
  · exact ⟨8, by decide, Tri10.L17, Tri10.len17, Tri10.ok17⟩
  · exact ⟨7, by decide, Tri10.L18, Tri10.len18, Tri10.ok18⟩
  · exact ⟨6, by decide, Tri10.L19, Tri10.len19, Tri10.ok19⟩
  · exact ⟨5, by decide, Tri10.L20, Tri10.len20, Tri10.ok20⟩
  · exact ⟨4, by decide, Tri10.L21, Tri10.len21, Tri10.ok21⟩
  · exact ⟨3, by decide, Tri10.L22, Tri10.len22, Tri10.ok22⟩
  · exact ⟨2, by decide, Tri10.L23, Tri10.len23, Tri10.ok23⟩
  · exact ⟨1, by decide, Tri10.L24, Tri10.len24, Tri10.ok24⟩

theorem triangle_10_upper : 25 ∈ totals (triangle 10) := by
  have a : (univ.filter fun p => labTri10 p = 0).card = 14 := by decide +kernel
  have b : largest (triangle 10) (univ.filter fun p => labTri10 p = 0) ≤ 11 := by
    refine upper_total _ labTri10 11 ?_ ?_
    · have h : ∀ u v, labTri10 u ≠ 0 → labTri10 v ≠ 0 → (triangle 10).Adj u v →
          labTri10 u = labTri10 v := by decide +kernel
      intro u v hu hv; exact h u v (by simpa using hu) (by simpa using hv)
    · have h : ∀ u, labTri10 u ≠ 0 →
          (univ.filter fun v => labTri10 v ≠ 0 ∧ labTri10 v = labTri10 u).card ≤ 11 := by
        decide +kernel
      intro u hu
      have := h u (by simpa using hu)
      simpa using this
  have c := triangle_10_lower _ ⟨univ.filter fun p => labTri10 p = 0, rfl⟩
  refine ⟨univ.filter fun p => labTri10 p = 0, ?_⟩
  dsimp only at c ⊢
  omega

/-- **The least possible total for `triangle 10` is 25.** -/
theorem triangle_10 : IsLeast (totals (triangle 10)) 25 := ⟨triangle_10_upper, triangle_10_lower⟩

end Integ
