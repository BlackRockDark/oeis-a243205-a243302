import PrunedSearch
/-! Certified run: board Sq12, piece size 12. -/
namespace Integ.Sq12

def L12 : List Nat :=
  [35, 35, 35, 35, 35, 34, 34, 33, 33, 33, 33, 33, 33, 32, 32, 31, 31, 31, 30, 30, 30, 30, 29,
    29, 29, 28, 28, 27, 27, 27, 27, 27, 26, 26, 26, 26, 26, 25, 25, 25, 25, 24, 24, 23, 23,
    23, 23, 23, 23, 22, 21, 21, 21, 21, 20, 20, 20, 20, 20, 20, 19, 19, 19, 18, 18, 18, 17,
    17, 17, 17, 17, 16, 16, 16, 16, 15, 15, 15, 14, 14, 14, 14, 13, 13, 12, 12, 12, 12, 12,
    11, 11, 11, 11, 10, 10, 10, 10, 9, 8, 8, 7, 7, 7, 6, 6, 6, 6, 6, 6, 5, 5, 5, 4, 4, 4, 4,
    3, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
theorem len12 : L12.length = (sqSteps 12).length := by decide +kernel
set_option trustEvalAsAxioms true in
theorem ok12 : checkP 12 12 35 ((sqSteps 12).zip L12) = true := by native_decide

end Integ.Sq12
