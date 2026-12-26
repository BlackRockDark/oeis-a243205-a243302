import Search
/-! Certified runs: board Tri14, piece sizes [3]. -/
namespace Integ.Tri14

def L3 : List Nat :=
  [37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37,
    37, 37, 37, 37, 37, 37, 36, 36, 35, 35, 34, 33, 33, 33, 32, 32, 31, 30, 30, 30, 29, 28, 28,
    27, 27, 27, 26, 26, 25, 24, 23, 23, 23, 22, 22, 21, 21, 20, 20, 19, 19, 18, 17, 17, 17, 16,
    16, 15, 14, 14, 13, 13, 13, 12, 11, 11, 10, 10, 9, 9, 8, 8, 7, 7, 6, 6, 5, 5, 4, 4, 4, 3, 2,
    2, 2, 2, 1, 0, 0, 0, 0]
theorem len3 : L3.length = (triSteps 14).length := by decide +kernel
set_option trustEvalAsAxioms true in
theorem ok3 : check 14 3 37 ((triSteps 14).zip L3) = true := by native_decide

end Integ.Tri14
