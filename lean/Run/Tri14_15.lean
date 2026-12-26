import Search
/-! Certified runs: board Tri14, piece sizes [15]. -/
namespace Integ.Tri14

def L15 : List Nat :=
  [25, 25, 25, 25, 24, 24, 23, 22, 22, 22, 22, 22, 22, 22, 22, 22, 21, 21, 20, 20, 20, 19, 19, 19,
    19, 18, 18, 17, 17, 17, 16, 16, 16, 16, 15, 15, 15, 15, 15, 14, 14, 14, 14, 13, 13, 13, 12,
    12, 11, 10, 10, 10, 10, 9, 9, 9, 9, 9, 9, 9, 9, 9, 8, 8, 8, 8, 8, 7, 6, 6, 6, 5, 5, 5, 5, 5,
    5, 5, 5, 4, 3, 3, 3, 3, 3, 3, 2, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
theorem len15 : L15.length = (triSteps 14).length := by decide +kernel
set_option trustEvalAsAxioms true in
theorem ok15 : check 14 15 25 ((triSteps 14).zip L15) = true := by native_decide

end Integ.Tri14
