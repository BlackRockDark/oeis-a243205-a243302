import PrunedSearch
/-! Certified run: board Sq12, piece size 26. -/
namespace Integ.Sq12

def L26 : List Nat :=
  [21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 20, 20, 20, 20, 19, 19, 18, 18,
    18, 18, 18, 18, 18, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 16, 16, 16, 16, 16, 15, 15,
    15, 15, 15, 14, 14, 14, 14, 13, 12, 12, 12, 12, 12, 12, 12, 11, 11, 11, 11, 11, 10, 10,
    10, 10, 10, 10, 10, 10, 9, 9, 8, 8, 8, 8, 8, 7, 7, 7, 7, 6, 6, 5, 5, 4, 4, 4, 4, 4, 4, 4,
    4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
theorem len26 : L26.length = (sqSteps 12).length := by decide +kernel
set_option trustEvalAsAxioms true in
theorem ok26 : checkP 12 26 21 ((sqSteps 12).zip L26) = true := by native_decide

end Integ.Sq12
