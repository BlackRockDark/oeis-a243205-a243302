import Search
/-! Certified runs: board Sq10, piece sizes [6]. -/
namespace Integ.Sq10

def L6 : List Nat :=
  [30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 29, 29, 28, 28, 28, 27, 27, 26, 26, 26, 25, 25, 25, 24,
    24, 24, 23, 23, 23, 22, 22, 21, 21, 20, 20, 20, 19, 19, 19, 18, 18, 17, 17, 17, 17, 17, 16,
    16, 16, 16, 15, 14, 14, 14, 14, 13, 13, 12, 12, 12, 11, 11, 11, 10, 10, 10, 9, 9, 9, 8, 8, 7,
    7, 7, 6, 6, 5, 4, 4, 4, 4, 4, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0]
theorem len6 : L6.length = (sqSteps 10).length := by decide +kernel
set_option trustEvalAsAxioms true in
theorem ok6 : check 10 6 30 ((sqSteps 10).zip L6) = true := by native_decide

end Integ.Sq10
