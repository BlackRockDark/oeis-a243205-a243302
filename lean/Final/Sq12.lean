import Integ.Pruned
import Run.Sq12_1
import Run.Sq12_2
import Run.Sq12_3
import Run.Sq12_4
import Run.Sq12_5
import Run.Sq12_6
import Run.Sq12_7
import Run.Sq12_8
import Run.Sq12_9
import Run.Sq12_10
import Run.Sq12_11
import Run.Sq12_12
import Run.Sq12_13
import Run.Sq12_14
import Run.Sq12_15
import Run.Sq12_16
import Run.Sq12_17
import Run.Sq12_18
import Run.Sq12_19
import Run.Sq12_20
import Run.Sq12_21
import Run.Sq12_22
import Run.Sq12_23
import Run.Sq12_24
import Run.Sq12_25
import Run.Sq12_26
import Run.Sq12_27
import Run.Sq12_28
import Run.Sq12_29
import Run.Sq12_30
import Run.Sq12_31
import Run.Sq12_32
import Run.Sq12_33
import Run.Sq12_34
import Run.Sq12_35
import Run.Sq12_36
import Run.Sq12_37
import Run.Sq12_38
import Run.Sq12_39
import Run.Sq12_40
import Run.Sq12_41
import Run.Sq12_42
import Run.Sq12_43
import Run.Sq12_44
import Run.Sq12_45
import Run.Sq12_46
/-! # The board `square 12` has integrity 47. -/
namespace Integ
open Finset

/-- An optimal pattern: `0` = deleted; equal positive numbers = same piece. -/
def picSq12 : List (List ℕ) :=
  [
    [1, 1, 0, 2, 2, 2, 2, 0, 3, 3, 3, 3],
    [1, 0, 2, 2, 2, 2, 2, 0, 3, 3, 3, 3],
    [0, 4, 0, 2, 2, 2, 0, 5, 0, 3, 3, 3],
    [4, 4, 4, 0, 2, 0, 5, 5, 5, 0, 3, 3],
    [4, 4, 4, 4, 0, 5, 5, 5, 5, 5, 0, 0],
    [4, 4, 4, 0, 6, 0, 5, 5, 5, 0, 7, 7],
    [4, 4, 0, 6, 6, 6, 0, 5, 0, 7, 7, 7],
    [0, 0, 6, 6, 6, 6, 6, 0, 7, 7, 7, 7],
    [8, 8, 0, 6, 6, 6, 0, 9, 0, 7, 7, 7],
    [8, 8, 8, 0, 6, 0, 9, 9, 9, 0, 7, 0],
    [8, 8, 8, 8, 0, 9, 9, 9, 9, 9, 0, 10],
    [8, 8, 8, 8, 0, 9, 9, 9, 9, 0, 10, 10]]

def labSq12 (p : Fin 12 × Fin 12) : ℕ := (picSq12.getD p.1.val []).getD p.2.val 0

theorem planSq12 : planOK (square 12) (sqNum 12 (by decide)) (sqSteps 12) 12 = true := by
  decide +kernel

theorem square_12_lower : ∀ x ∈ totals (square 12), 47 ≤ x := by
  refine lower_totalP (plan_of_ok planSq12) ⟨47, by decide, Sq12.L1, Sq12.len1, Sq12.ok1⟩ ?_
  intro J h1 h2
  interval_cases J
  · exact ⟨47, by decide, Sq12.L1, Sq12.len1, Sq12.ok1⟩
  · exact ⟨45, by decide, Sq12.L2, Sq12.len2, Sq12.ok2⟩
  · exact ⟨44, by decide, Sq12.L3, Sq12.len3, Sq12.ok3⟩
  · exact ⟨43, by decide, Sq12.L4, Sq12.len4, Sq12.ok4⟩
  · exact ⟨42, by decide, Sq12.L5, Sq12.len5, Sq12.ok5⟩
  · exact ⟨41, by decide, Sq12.L6, Sq12.len6, Sq12.ok6⟩
  · exact ⟨40, by decide, Sq12.L7, Sq12.len7, Sq12.ok7⟩
  · exact ⟨39, by decide, Sq12.L8, Sq12.len8, Sq12.ok8⟩
  · exact ⟨38, by decide, Sq12.L9, Sq12.len9, Sq12.ok9⟩
  · exact ⟨37, by decide, Sq12.L10, Sq12.len10, Sq12.ok10⟩
  · exact ⟨36, by decide, Sq12.L11, Sq12.len11, Sq12.ok11⟩
  · exact ⟨35, by decide, Sq12.L12, Sq12.len12, Sq12.ok12⟩
  · exact ⟨34, by decide, Sq12.L13, Sq12.len13, Sq12.ok13⟩
  · exact ⟨33, by decide, Sq12.L14, Sq12.len14, Sq12.ok14⟩
  · exact ⟨32, by decide, Sq12.L15, Sq12.len15, Sq12.ok15⟩
  · exact ⟨31, by decide, Sq12.L16, Sq12.len16, Sq12.ok16⟩
  · exact ⟨30, by decide, Sq12.L17, Sq12.len17, Sq12.ok17⟩
  · exact ⟨29, by decide, Sq12.L18, Sq12.len18, Sq12.ok18⟩
  · exact ⟨28, by decide, Sq12.L19, Sq12.len19, Sq12.ok19⟩
  · exact ⟨27, by decide, Sq12.L20, Sq12.len20, Sq12.ok20⟩
  · exact ⟨26, by decide, Sq12.L21, Sq12.len21, Sq12.ok21⟩
  · exact ⟨25, by decide, Sq12.L22, Sq12.len22, Sq12.ok22⟩
  · exact ⟨24, by decide, Sq12.L23, Sq12.len23, Sq12.ok23⟩
  · exact ⟨23, by decide, Sq12.L24, Sq12.len24, Sq12.ok24⟩
  · exact ⟨22, by decide, Sq12.L25, Sq12.len25, Sq12.ok25⟩
  · exact ⟨21, by decide, Sq12.L26, Sq12.len26, Sq12.ok26⟩
  · exact ⟨20, by decide, Sq12.L27, Sq12.len27, Sq12.ok27⟩
  · exact ⟨19, by decide, Sq12.L28, Sq12.len28, Sq12.ok28⟩
  · exact ⟨18, by decide, Sq12.L29, Sq12.len29, Sq12.ok29⟩
  · exact ⟨17, by decide, Sq12.L30, Sq12.len30, Sq12.ok30⟩
  · exact ⟨16, by decide, Sq12.L31, Sq12.len31, Sq12.ok31⟩
  · exact ⟨15, by decide, Sq12.L32, Sq12.len32, Sq12.ok32⟩
  · exact ⟨14, by decide, Sq12.L33, Sq12.len33, Sq12.ok33⟩
  · exact ⟨13, by decide, Sq12.L34, Sq12.len34, Sq12.ok34⟩
  · exact ⟨12, by decide, Sq12.L35, Sq12.len35, Sq12.ok35⟩
  · exact ⟨11, by decide, Sq12.L36, Sq12.len36, Sq12.ok36⟩
  · exact ⟨10, by decide, Sq12.L37, Sq12.len37, Sq12.ok37⟩
  · exact ⟨9, by decide, Sq12.L38, Sq12.len38, Sq12.ok38⟩
  · exact ⟨8, by decide, Sq12.L39, Sq12.len39, Sq12.ok39⟩
  · exact ⟨7, by decide, Sq12.L40, Sq12.len40, Sq12.ok40⟩
  · exact ⟨6, by decide, Sq12.L41, Sq12.len41, Sq12.ok41⟩
  · exact ⟨5, by decide, Sq12.L42, Sq12.len42, Sq12.ok42⟩
  · exact ⟨4, by decide, Sq12.L43, Sq12.len43, Sq12.ok43⟩
  · exact ⟨3, by decide, Sq12.L44, Sq12.len44, Sq12.ok44⟩
  · exact ⟨2, by decide, Sq12.L45, Sq12.len45, Sq12.ok45⟩
  · exact ⟨1, by decide, Sq12.L46, Sq12.len46, Sq12.ok46⟩

theorem square_12_upper : 47 ∈ totals (square 12) := by
  have a : (univ.filter fun p => labSq12 p = 0).card = 34 := by decide +kernel
  have b : largest (square 12) (univ.filter fun p => labSq12 p = 0) ≤ 13 := by
    refine upper_total _ labSq12 13 ?_ ?_
    · have h : ∀ u v, labSq12 u ≠ 0 → labSq12 v ≠ 0 → (square 12).Adj u v →
          labSq12 u = labSq12 v := by decide +kernel
      intro u v hu hv; exact h u v (by simpa using hu) (by simpa using hv)
    · have h : ∀ u, labSq12 u ≠ 0 →
          (univ.filter fun v => labSq12 v ≠ 0 ∧ labSq12 v = labSq12 u).card ≤ 13 := by
        decide +kernel
      intro u hu
      have := h u (by simpa using hu)
      simpa using this
  have c := square_12_lower _ ⟨univ.filter fun p => labSq12 p = 0, rfl⟩
  refine ⟨univ.filter fun p => labSq12 p = 0, ?_⟩
  dsimp only at c ⊢
  omega

/-- **The least possible total for `square 12` is 47.** -/
theorem square_12 : IsLeast (totals (square 12)) 47 := ⟨square_12_upper, square_12_lower⟩

end Integ
