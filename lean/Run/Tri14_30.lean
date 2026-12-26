import Search
/-! Certified runs: board Tri14, piece sizes [30]. -/
namespace Integ.Tri14

def L30 : List Nat :=
  [10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10,
    10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 9, 8, 8, 8, 8, 8, 8, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7,
    7, 6, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 4, 3, 3, 3, 3, 3, 3, 2, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
theorem len30 : L30.length = (triSteps 14).length := by decide +kernel
set_option trustEvalAsAxioms true in
theorem ok30 : check 14 30 10 ((triSteps 14).zip L30) = true := by native_decide

end Integ.Tri14
