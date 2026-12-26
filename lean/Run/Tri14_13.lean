import Search
/-! Certified runs: board Tri14, piece sizes [13]. -/
namespace Integ.Tri14

def L13 : List Nat :=
  [27, 27, 26, 26, 25, 25, 25, 25, 25, 24, 24, 24, 24, 24, 24, 24, 23, 22, 21, 21, 21, 20, 20, 20,
    20, 20, 20, 20, 20, 19, 19, 18, 18, 18, 17, 17, 16, 16, 16, 16, 15, 15, 15, 14, 14, 14, 13,
    13, 13, 13, 13, 13, 12, 11, 11, 10, 9, 9, 9, 9, 9, 9, 9, 8, 8, 8, 8, 8, 8, 8, 7, 7, 6, 5, 5,
    5, 5, 5, 5, 4, 4, 4, 4, 4, 4, 3, 3, 2, 2, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
theorem len13 : L13.length = (triSteps 14).length := by decide +kernel
set_option trustEvalAsAxioms true in
theorem ok13 : check 14 13 27 ((triSteps 14).zip L13) = true := by native_decide

end Integ.Tri14
