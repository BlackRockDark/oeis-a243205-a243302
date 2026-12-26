import Search
/-! Certified runs: board Tri14, piece sizes [5]. -/
namespace Integ.Tri14

def L5 : List Nat :=
  [35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 34, 34, 33, 32,
    32, 32, 32, 32, 31, 30, 30, 29, 29, 28, 28, 27, 27, 27, 26, 26, 26, 25, 25, 24, 24, 23, 22,
    22, 22, 22, 21, 21, 20, 20, 19, 19, 18, 17, 17, 17, 17, 16, 16, 16, 15, 14, 14, 14, 14, 13,
    13, 12, 11, 11, 10, 10, 10, 10, 9, 9, 8, 8, 7, 6, 6, 6, 5, 5, 5, 5, 4, 3, 3, 3, 3, 3, 2, 1, 1,
    0, 0, 0, 0, 0, 0]
theorem len5 : L5.length = (triSteps 14).length := by decide +kernel
set_option trustEvalAsAxioms true in
theorem ok5 : check 14 5 35 ((triSteps 14).zip L5) = true := by native_decide

end Integ.Tri14
