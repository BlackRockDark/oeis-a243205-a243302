import Search
/-! Certified runs: board Sq11, piece sizes [21]. -/
namespace Integ.Sq11

def L21 : List Nat :=
  [20, 20, 20, 20, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 18, 18, 18, 17, 17, 17, 17, 17, 16,
    16, 16, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 14, 14, 14, 14, 13, 13, 13, 13, 12, 12, 11,
    11, 11, 11, 11, 11, 10, 10, 10, 10, 9, 9, 9, 9, 9, 9, 8, 8, 8, 8, 8, 7, 7, 6, 6, 6, 5, 5, 4,
    4, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
theorem len21 : L21.length = (sqSteps 11).length := by decide +kernel
set_option trustEvalAsAxioms true in
theorem ok21 : check 11 21 20 ((sqSteps 11).zip L21) = true := by native_decide

end Integ.Sq11
