import Search
/-! Certified runs: board Sq10, piece sizes [25]. -/
namespace Integ.Sq10

def L25 : List Nat :=
  [11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11,
    11, 11, 11, 11, 11, 11, 10, 9, 9, 9, 9, 9, 9, 8, 8, 8, 8, 7, 6, 6, 5, 5, 5, 5, 5, 5, 5, 5, 4,
    4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 2, 2, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
theorem len25 : L25.length = (sqSteps 10).length := by decide +kernel
set_option trustEvalAsAxioms true in
theorem ok25 : check 10 25 11 ((sqSteps 10).zip L25) = true := by native_decide

end Integ.Sq10
