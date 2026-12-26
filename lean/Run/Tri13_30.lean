import Search
/-! Certified runs: board Tri13, piece sizes [30]. -/
namespace Integ.Tri13

def L30 : List Nat :=
  [6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6,
    6, 6, 6, 6, 6, 6, 6, 6, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 4, 3, 3, 3, 3, 3, 3, 2, 2, 1, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
theorem len30 : L30.length = (triSteps 13).length := by decide +kernel
set_option trustEvalAsAxioms true in
theorem ok30 : check 13 30 6 ((triSteps 13).zip L30) = true := by native_decide

end Integ.Tri13
