import Search
/-! Certified runs: board Tri14, piece sizes [1]. -/
namespace Integ.Tri14

def L1 : List Nat :=
  [69, 68, 68, 67, 66, 66, 65, 64, 64, 63, 62, 62, 61, 60, 60, 59, 58, 58, 57, 56, 56, 55, 54, 54,
    53, 52, 52, 51, 50, 50, 49, 48, 48, 47, 46, 46, 45, 44, 44, 43, 42, 42, 41, 40, 40, 39, 38,
    38, 37, 36, 36, 35, 34, 34, 33, 32, 32, 31, 30, 30, 29, 28, 28, 27, 26, 26, 25, 24, 24, 23,
    22, 22, 21, 20, 20, 19, 18, 18, 17, 16, 16, 15, 14, 14, 13, 12, 12, 11, 10, 9, 9, 8, 8, 7, 6,
    6, 5, 4, 3, 3, 2, 2, 1, 0, 0]
theorem len1 : L1.length = (triSteps 14).length := by decide +kernel
set_option trustEvalAsAxioms true in
theorem ok1 : check 14 1 70 ((triSteps 14).zip L1) = true := by native_decide

end Integ.Tri14
