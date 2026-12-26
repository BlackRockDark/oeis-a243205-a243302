import Search
/-! Certified runs: board Sq10, piece sizes [27]. -/
namespace Integ.Sq10

def L27 : List Nat :=
  [9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9,
    9, 8, 8, 8, 8, 7, 7, 6, 6, 6, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 3,
    3, 3, 3, 3, 2, 2, 2, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0]
theorem len27 : L27.length = (sqSteps 10).length := by decide +kernel
set_option trustEvalAsAxioms true in
theorem ok27 : check 10 27 9 ((sqSteps 10).zip L27) = true := by native_decide

end Integ.Sq10
