import Integ.Bridge
import Run.Tri14
/-! # The board `triangle 14` has integrity 40. -/
namespace Integ
open Finset

/-- An optimal pattern: `0` = deleted; equal positive numbers = same piece. -/
def picTri14 : List (List ℕ) :=
  [
    [6],
    [6, 6],
    [6, 6, 6],
    [6, 6, 6, 0],
    [6, 6, 0, 0, 5],
    [6, 6, 0, 5, 5, 5],
    [0, 0, 0, 5, 5, 5, 5],
    [4, 4, 4, 0, 5, 5, 5, 0],
    [4, 4, 4, 4, 0, 5, 5, 0, 3],
    [4, 4, 4, 4, 0, 0, 0, 0, 3, 3],
    [0, 0, 4, 4, 0, 2, 2, 2, 0, 3, 3],
    [1, 1, 0, 0, 0, 2, 2, 2, 2, 0, 3, 3],
    [1, 1, 1, 1, 1, 0, 2, 2, 2, 0, 3, 3, 3],
    [1, 1, 1, 1, 1, 1, 0, 2, 2, 2, 0, 3, 3, 3]]

def labTri14 (p : TriPt 14) : ℕ := (picTri14.getD p.1.val []).getD p.2.val 0

theorem planTri14 : planOK (triangle 14) (triNum 14 (by decide)) (triSteps 14) 14 = true := by
  decide +kernel

theorem triangle_14_lower : ∀ x ∈ totals (triangle 14), 40 ≤ x := by
  refine lower_total (plan_of_ok planTri14) ⟨70, by decide, Tri14.L1, Tri14.len1, Tri14.ok1⟩ ?_
  intro J h1 h2
  interval_cases J
  · exact ⟨70, by decide, Tri14.L1, Tri14.len1, Tri14.ok1⟩
  · exact ⟨38, by decide, Tri14.L2, Tri14.len2, Tri14.ok2⟩
  · exact ⟨37, by decide, Tri14.L3, Tri14.len3, Tri14.ok3⟩
  · exact ⟨36, by decide, Tri14.L4, Tri14.len4, Tri14.ok4⟩
  · exact ⟨35, by decide, Tri14.L5, Tri14.len5, Tri14.ok5⟩
  · exact ⟨34, by decide, Tri14.L6, Tri14.len6, Tri14.ok6⟩
  · exact ⟨33, by decide, Tri14.L7, Tri14.len7, Tri14.ok7⟩
  · exact ⟨32, by decide, Tri14.L8, Tri14.len8, Tri14.ok8⟩
  · exact ⟨31, by decide, Tri14.L9, Tri14.len9, Tri14.ok9⟩
  · exact ⟨30, by decide, Tri14.L10, Tri14.len10, Tri14.ok10⟩
  · exact ⟨29, by decide, Tri14.L11, Tri14.len11, Tri14.ok11⟩
  · exact ⟨28, by decide, Tri14.L12, Tri14.len12, Tri14.ok12⟩
  · exact ⟨27, by decide, Tri14.L13, Tri14.len13, Tri14.ok13⟩
  · exact ⟨26, by decide, Tri14.L14, Tri14.len14, Tri14.ok14⟩
  · exact ⟨25, by decide, Tri14.L15, Tri14.len15, Tri14.ok15⟩
  · exact ⟨24, by decide, Tri14.L16, Tri14.len16, Tri14.ok16⟩
  · exact ⟨23, by decide, Tri14.L17, Tri14.len17, Tri14.ok17⟩
  · exact ⟨22, by decide, Tri14.L18, Tri14.len18, Tri14.ok18⟩
  · exact ⟨21, by decide, Tri14.L19, Tri14.len19, Tri14.ok19⟩
  · exact ⟨20, by decide, Tri14.L20, Tri14.len20, Tri14.ok20⟩
  · exact ⟨19, by decide, Tri14.L21, Tri14.len21, Tri14.ok21⟩
  · exact ⟨18, by decide, Tri14.L22, Tri14.len22, Tri14.ok22⟩
  · exact ⟨17, by decide, Tri14.L23, Tri14.len23, Tri14.ok23⟩
  · exact ⟨16, by decide, Tri14.L24, Tri14.len24, Tri14.ok24⟩
  · exact ⟨15, by decide, Tri14.L25, Tri14.len25, Tri14.ok25⟩
  · exact ⟨14, by decide, Tri14.L26, Tri14.len26, Tri14.ok26⟩
  · exact ⟨13, by decide, Tri14.L27, Tri14.len27, Tri14.ok27⟩
  · exact ⟨12, by decide, Tri14.L28, Tri14.len28, Tri14.ok28⟩
  · exact ⟨11, by decide, Tri14.L29, Tri14.len29, Tri14.ok29⟩
  · exact ⟨10, by decide, Tri14.L30, Tri14.len30, Tri14.ok30⟩
  · exact ⟨9, by decide, Tri14.L31, Tri14.len31, Tri14.ok31⟩
  · exact ⟨8, by decide, Tri14.L32, Tri14.len32, Tri14.ok32⟩
  · exact ⟨7, by decide, Tri14.L33, Tri14.len33, Tri14.ok33⟩
  · exact ⟨6, by decide, Tri14.L34, Tri14.len34, Tri14.ok34⟩
  · exact ⟨5, by decide, Tri14.L35, Tri14.len35, Tri14.ok35⟩
  · exact ⟨4, by decide, Tri14.L36, Tri14.len36, Tri14.ok36⟩
  · exact ⟨3, by decide, Tri14.L37, Tri14.len37, Tri14.ok37⟩
  · exact ⟨2, by decide, Tri14.L38, Tri14.len38, Tri14.ok38⟩
  · exact ⟨1, by decide, Tri14.L39, Tri14.len39, Tri14.ok39⟩

theorem triangle_14_upper : 40 ∈ totals (triangle 14) := by
  have a : (univ.filter fun p => labTri14 p = 0).card = 27 := by decide +kernel
  have b : largest (triangle 14) (univ.filter fun p => labTri14 p = 0) ≤ 13 := by
    refine upper_total _ labTri14 13 ?_ ?_
    · have h : ∀ u v, labTri14 u ≠ 0 → labTri14 v ≠ 0 → (triangle 14).Adj u v →
          labTri14 u = labTri14 v := by decide +kernel
      intro u v hu hv; exact h u v (by simpa using hu) (by simpa using hv)
    · have h : ∀ u, labTri14 u ≠ 0 →
          (univ.filter fun v => labTri14 v ≠ 0 ∧ labTri14 v = labTri14 u).card ≤ 13 := by
        decide +kernel
      intro u hu
      have := h u (by simpa using hu)
      simpa using this
  have c := triangle_14_lower _ ⟨univ.filter fun p => labTri14 p = 0, rfl⟩
  refine ⟨univ.filter fun p => labTri14 p = 0, ?_⟩
  dsimp only at c ⊢
  omega

/-- **The least possible total for `triangle 14` is 40.** -/
theorem triangle_14 : IsLeast (totals (triangle 14)) 40 := ⟨triangle_14_upper, triangle_14_lower⟩

end Integ
