import Search
/-! Certified runs: board Tri13, piece sizes [29]. -/
namespace Integ.Tri13

def L29 : List Nat :=
  [7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7,
    7, 7, 7, 7, 7, 7, 7, 6, 6, 6, 6, 6, 6, 6, 5, 5, 5, 5, 4, 4, 4, 4, 4, 3, 3, 3, 2, 2, 1, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
theorem len29 : L29.length = (triSteps 13).length := by decide +kernel
set_option trustEvalAsAxioms true in
theorem ok29 : check 13 29 7 ((triSteps 13).zip L29) = true := by native_decide

end Integ.Tri13
