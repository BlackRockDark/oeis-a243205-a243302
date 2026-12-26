import Search
/-! Certified runs: board Sq10, piece sizes [2]. -/
namespace Integ.Sq10

def L2 : List Nat :=
  [34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34,
    34, 34, 34, 34, 33, 33, 33, 32, 32, 32, 31, 31, 31, 30, 30, 30, 29, 28, 27, 27, 26, 26, 25,
    24, 23, 23, 23, 22, 22, 22, 21, 21, 21, 20, 20, 20, 19, 18, 17, 17, 16, 16, 15, 14, 13, 13,
    13, 12, 12, 12, 11, 11, 11, 10, 10, 10, 9, 8, 7, 7, 6, 6, 5, 4, 3, 3, 3, 2, 2, 2, 1, 1, 1, 0,
    0, 0]
theorem len2 : L2.length = (sqSteps 10).length := by decide +kernel
set_option trustEvalAsAxioms true in
theorem ok2 : check 10 2 34 ((sqSteps 10).zip L2) = true := by native_decide

end Integ.Sq10
