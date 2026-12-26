import Search
/-! Certified runs: board Sq10, piece sizes [18]. -/
namespace Integ.Sq10

def L18 : List Nat :=
  [18, 18, 18, 18, 17, 17, 17, 17, 17, 17, 17, 16, 16, 15, 15, 15, 14, 14, 14, 14, 14, 14, 14, 13,
    13, 13, 13, 13, 13, 13, 12, 12, 12, 11, 11, 11, 11, 11, 11, 11, 10, 9, 9, 9, 9, 9, 8, 8, 8, 8,
    8, 7, 7, 6, 6, 6, 6, 5, 5, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 1,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
theorem len18 : L18.length = (sqSteps 10).length := by decide +kernel
set_option trustEvalAsAxioms true in
theorem ok18 : check 10 18 18 ((sqSteps 10).zip L18) = true := by native_decide

end Integ.Sq10
