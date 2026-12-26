import Search
/-! Certified runs: board Sq11, piece sizes [25]. -/
namespace Integ.Sq11

def L25 : List Nat :=
  [16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 15,
    15, 15, 14, 14, 14, 14, 14, 13, 13, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 11, 11, 10, 10,
    10, 10, 10, 10, 10, 9, 9, 9, 9, 9, 8, 8, 7, 7, 7, 7, 6, 6, 5, 5, 5, 5, 4, 4, 4, 4, 4, 4, 4, 4,
    4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
theorem len25 : L25.length = (sqSteps 11).length := by decide +kernel
set_option trustEvalAsAxioms true in
theorem ok25 : check 11 25 16 ((sqSteps 11).zip L25) = true := by native_decide

end Integ.Sq11
