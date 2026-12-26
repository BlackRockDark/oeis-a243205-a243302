import PrunedSearch
/-! Certified run: board Sq12, piece size 4. -/
namespace Integ.Sq12

def L4 : List Nat :=
  [43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43,
    43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 42, 42, 41, 41, 40, 40, 39, 39, 38, 38, 38,
    37, 37, 37, 36, 36, 35, 35, 34, 34, 33, 33, 33, 32, 32, 32, 31, 31, 30, 30, 29, 29, 29,
    29, 28, 28, 27, 27, 26, 26, 26, 25, 25, 24, 24, 24, 23, 23, 23, 22, 22, 21, 21, 20, 20,
    19, 19, 19, 18, 18, 17, 17, 16, 16, 16, 15, 15, 14, 14, 13, 13, 12, 12, 12, 11, 11, 11,
    10, 10, 10, 9, 9, 9, 8, 8, 8, 7, 6, 6, 5, 5, 5, 4, 4, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 0,
    0, 0, 0, 0]
theorem len4 : L4.length = (sqSteps 12).length := by decide +kernel
set_option trustEvalAsAxioms true in
theorem ok4 : checkP 12 4 43 ((sqSteps 12).zip L4) = true := by native_decide

end Integ.Sq12
