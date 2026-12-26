import Search
/-! Certified runs: board Tri14, piece sizes [2]. -/
namespace Integ.Tri14

def L2 : List Nat :=
  [38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38,
    38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 37, 37, 36, 36, 35, 35, 34, 33, 33, 32, 32,
    31, 31, 30, 30, 29, 28, 28, 27, 27, 26, 25, 25, 25, 24, 23, 22, 22, 21, 21, 20, 20, 19, 19,
    18, 17, 17, 16, 15, 15, 15, 14, 13, 13, 12, 11, 11, 11, 10, 9, 9, 8, 8, 8, 7, 6, 5, 5, 4, 4,
    3, 3, 3, 2, 1, 1, 0, 0, 0]
theorem len2 : L2.length = (triSteps 14).length := by decide +kernel
set_option trustEvalAsAxioms true in
theorem ok2 : check 14 2 38 ((triSteps 14).zip L2) = true := by native_decide

end Integ.Tri14
