import Search
/-! Certified runs: board Sq10, piece sizes [13]. -/
namespace Integ.Sq10

def L13 : List Nat :=
  [22, 22, 21, 21, 21, 20, 20, 20, 20, 20, 19, 19, 18, 18, 18, 18, 17, 17, 17, 17, 17, 16, 16, 16,
    15, 15, 15, 15, 15, 15, 15, 15, 15, 14, 13, 13, 13, 13, 13, 13, 12, 12, 12, 12, 11, 11, 11,
    10, 10, 10, 10, 9, 9, 9, 9, 8, 8, 8, 8, 8, 7, 7, 6, 6, 6, 5, 5, 5, 4, 4, 3, 3, 3, 3, 2, 2, 2,
    2, 2, 2, 2, 2, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
theorem len13 : L13.length = (sqSteps 10).length := by decide +kernel
set_option trustEvalAsAxioms true in
theorem ok13 : check 10 13 23 ((sqSteps 10).zip L13) = true := by native_decide

end Integ.Sq10
