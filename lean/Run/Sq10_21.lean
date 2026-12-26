import Search
/-! Certified runs: board Sq10, piece sizes [21]. -/
namespace Integ.Sq10

def L21 : List Nat :=
  [15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 14, 14, 14, 14, 14, 14, 14, 14, 13, 13, 13, 12,
    12, 12, 12, 12, 12, 12, 11, 10, 10, 10, 10, 10, 10, 10, 10, 9, 9, 8, 8, 8, 8, 8, 7, 7, 7, 7,
    6, 6, 5, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 1, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
theorem len21 : L21.length = (sqSteps 10).length := by decide +kernel
set_option trustEvalAsAxioms true in
theorem ok21 : check 10 21 15 ((sqSteps 10).zip L21) = true := by native_decide

end Integ.Sq10
