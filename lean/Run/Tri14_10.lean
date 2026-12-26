import Search
/-! Certified runs: board Tri14, piece sizes [10]. -/
namespace Integ.Tri14

def L10 : List Nat :=
  [30, 30, 30, 30, 30, 30, 29, 29, 28, 28, 28, 28, 27, 27, 27, 27, 26, 26, 25, 25, 24, 23, 23, 23,
    23, 23, 23, 23, 22, 22, 21, 21, 21, 21, 20, 19, 19, 19, 19, 19, 19, 18, 17, 17, 17, 16, 16,
    16, 15, 15, 14, 14, 13, 13, 13, 13, 12, 12, 12, 12, 12, 12, 11, 10, 10, 9, 8, 8, 8, 8, 8, 8,
    7, 7, 7, 7, 7, 7, 6, 5, 5, 5, 5, 5, 4, 4, 3, 3, 3, 3, 3, 2, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0]
theorem len10 : L10.length = (triSteps 14).length := by decide +kernel
set_option trustEvalAsAxioms true in
theorem ok10 : check 14 10 30 ((triSteps 14).zip L10) = true := by native_decide

end Integ.Tri14
