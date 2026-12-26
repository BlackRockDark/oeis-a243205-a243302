import Search
/-! Certified runs: board Tri14, piece sizes [9]. -/
namespace Integ.Tri14

def L9 : List Nat :=
  [31, 31, 31, 31, 31, 31, 31, 31, 30, 30, 29, 29, 29, 28, 28, 28, 27, 26, 26, 26, 26, 26, 25, 25,
    25, 24, 24, 23, 23, 23, 22, 22, 22, 21, 21, 21, 20, 20, 20, 20, 19, 18, 18, 18, 17, 17, 16,
    16, 16, 16, 16, 16, 15, 15, 14, 13, 13, 13, 13, 12, 12, 12, 11, 11, 11, 11, 10, 9, 9, 8, 8, 8,
    7, 7, 7, 7, 7, 7, 6, 6, 6, 5, 5, 5, 5, 4, 3, 3, 3, 3, 3, 3, 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0]
theorem len9 : L9.length = (triSteps 14).length := by decide +kernel
set_option trustEvalAsAxioms true in
theorem ok9 : check 14 9 31 ((triSteps 14).zip L9) = true := by native_decide

end Integ.Tri14
