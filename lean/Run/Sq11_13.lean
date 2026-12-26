import Search
/-! Certified runs: board Sq11, piece sizes [13]. -/
namespace Integ.Sq11

def L13 : List Nat :=
  [28, 28, 27, 27, 27, 26, 26, 26, 26, 26, 26, 25, 24, 24, 24, 24, 24, 24, 23, 23, 22, 22, 22, 21,
    21, 21, 21, 20, 20, 20, 20, 20, 20, 20, 19, 19, 18, 18, 17, 17, 17, 16, 16, 16, 16, 16, 16,
    16, 16, 15, 15, 15, 15, 14, 14, 13, 13, 13, 13, 13, 12, 12, 12, 12, 12, 11, 11, 10, 10, 10,
    10, 9, 9, 8, 8, 8, 8, 8, 7, 7, 7, 7, 7, 6, 6, 6, 5, 5, 5, 4, 4, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2,
    2, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
theorem len13 : L13.length = (sqSteps 11).length := by decide +kernel
set_option trustEvalAsAxioms true in
theorem ok13 : check 11 13 28 ((sqSteps 11).zip L13) = true := by native_decide

end Integ.Sq11
