import Search
/-! Certified runs: board Sq11, piece sizes [22]. -/
namespace Integ.Sq11

def L22 : List Nat :=
  [19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 18, 18, 17, 17, 17, 17, 17, 17, 17, 16, 16,
    16, 16, 15, 15, 15, 15, 15, 15, 15, 14, 14, 14, 14, 14, 13, 13, 13, 13, 12, 12, 11, 11, 11,
    11, 11, 11, 11, 10, 10, 10, 10, 10, 9, 9, 9, 9, 9, 8, 8, 8, 8, 7, 7, 7, 7, 6, 5, 5, 4, 4, 4,
    4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
theorem len22 : L22.length = (sqSteps 11).length := by decide +kernel
set_option trustEvalAsAxioms true in
theorem ok22 : check 11 22 19 ((sqSteps 11).zip L22) = true := by native_decide

end Integ.Sq11
