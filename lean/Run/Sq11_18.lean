import Search
/-! Certified runs: board Sq11, piece sizes [18]. -/
namespace Integ.Sq11

def L18 : List Nat :=
  [23, 23, 22, 22, 22, 22, 21, 21, 21, 21, 20, 20, 20, 20, 19, 19, 18, 18, 18, 18, 18, 18, 18, 18,
    18, 18, 17, 17, 17, 17, 17, 17, 16, 16, 16, 16, 15, 15, 14, 14, 14, 14, 14, 14, 14, 14, 14,
    13, 13, 13, 13, 13, 12, 12, 12, 11, 10, 10, 10, 10, 10, 10, 9, 9, 9, 9, 9, 8, 7, 7, 7, 7, 7,
    7, 6, 6, 6, 6, 5, 5, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
theorem len18 : L18.length = (sqSteps 11).length := by decide +kernel
set_option trustEvalAsAxioms true in
theorem ok18 : check 11 18 23 ((sqSteps 11).zip L18) = true := by native_decide

end Integ.Sq11
