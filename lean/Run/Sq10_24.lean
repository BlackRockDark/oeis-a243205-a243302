import Search
/-! Certified runs: board Sq10, piece sizes [24]. -/
namespace Integ.Sq10

def L24 : List Nat :=
  [12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 11, 11, 11,
    11, 11, 11, 11, 11, 11, 10, 10, 10, 10, 9, 9, 9, 9, 9, 8, 8, 8, 7, 7, 6, 6, 5, 5, 5, 5, 5, 5,
    5, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
theorem len24 : L24.length = (sqSteps 10).length := by decide +kernel
set_option trustEvalAsAxioms true in
theorem ok24 : check 10 24 12 ((sqSteps 10).zip L24) = true := by native_decide

end Integ.Sq10
