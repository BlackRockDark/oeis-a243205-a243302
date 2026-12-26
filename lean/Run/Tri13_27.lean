import Search
/-! Certified runs: board Tri13, piece sizes [27]. -/
namespace Integ.Tri13

def L27 : List Nat :=
  [9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 8, 7, 7, 7,
    7, 7, 7, 7, 7, 7, 7, 6, 6, 6, 6, 6, 6, 6, 6, 6, 5, 5, 4, 4, 4, 4, 4, 4, 4, 3, 3, 3, 2, 1, 1,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
theorem len27 : L27.length = (triSteps 13).length := by decide +kernel
set_option trustEvalAsAxioms true in
theorem ok27 : check 13 27 9 ((triSteps 13).zip L27) = true := by native_decide

end Integ.Tri13
