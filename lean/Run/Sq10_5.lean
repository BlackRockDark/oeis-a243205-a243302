import Search
/-! Certified runs: board Sq10, piece sizes [5]. -/
namespace Integ.Sq10

def L5 : List Nat :=
  [31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 30, 30, 30, 29, 29, 28, 28, 28, 27, 27, 27, 26,
    26, 26, 25, 25, 24, 24, 24, 23, 23, 23, 22, 22, 21, 21, 21, 20, 20, 19, 18, 18, 18, 17, 17,
    16, 16, 16, 16, 16, 15, 15, 14, 14, 13, 13, 13, 13, 12, 12, 12, 11, 11, 11, 10, 10, 10, 10, 9,
    8, 8, 8, 7, 7, 6, 6, 5, 5, 4, 4, 4, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0]
theorem len5 : L5.length = (sqSteps 10).length := by decide +kernel
set_option trustEvalAsAxioms true in
theorem ok5 : check 10 5 31 ((sqSteps 10).zip L5) = true := by native_decide

end Integ.Sq10
