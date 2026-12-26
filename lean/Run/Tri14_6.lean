import Search
/-! Certified runs: board Tri14, piece sizes [6]. -/
namespace Integ.Tri14

def L6 : List Nat :=
  [34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 33, 33, 32, 31, 31, 31, 30,
    30, 30, 30, 29, 29, 28, 27, 27, 26, 26, 26, 25, 25, 25, 24, 24, 24, 23, 23, 22, 21, 21, 21,
    20, 20, 19, 19, 19, 18, 17, 17, 17, 17, 16, 16, 16, 15, 15, 14, 14, 14, 13, 13, 13, 12, 12,
    11, 11, 10, 10, 9, 9, 9, 9, 8, 7, 6, 6, 6, 6, 6, 6, 5, 5, 4, 4, 4, 3, 3, 3, 3, 2, 2, 1, 0, 0,
    0, 0, 0, 0, 0]
theorem len6 : L6.length = (triSteps 14).length := by decide +kernel
set_option trustEvalAsAxioms true in
theorem ok6 : check 14 6 34 ((triSteps 14).zip L6) = true := by native_decide

end Integ.Tri14
