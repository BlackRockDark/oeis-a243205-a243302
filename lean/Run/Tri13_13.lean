import Search
/-! Certified runs: board Tri13, piece sizes [13]. -/
namespace Integ.Tri13

def L13 : List Nat :=
  [23, 23, 23, 22, 21, 21, 21, 20, 20, 20, 20, 20, 20, 20, 20, 19, 19, 18, 18, 18, 17, 17, 16, 16,
    16, 16, 15, 15, 15, 14, 14, 14, 13, 13, 13, 13, 13, 13, 12, 11, 11, 10, 9, 9, 9, 9, 9, 9, 9,
    8, 8, 8, 8, 8, 8, 8, 7, 7, 6, 5, 5, 5, 5, 5, 5, 4, 4, 4, 4, 4, 4, 3, 3, 2, 2, 2, 1, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
theorem len13 : L13.length = (triSteps 13).length := by decide +kernel
set_option trustEvalAsAxioms true in
theorem ok13 : check 13 13 23 ((triSteps 13).zip L13) = true := by native_decide

end Integ.Tri13
