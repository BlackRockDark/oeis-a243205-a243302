import Search
/-! Certified runs: board Tri13, piece sizes [18]. -/
namespace Integ.Tri13

def L18 : List Nat :=
  [18, 18, 18, 18, 18, 17, 17, 17, 17, 17, 16, 16, 16, 16, 16, 16, 15, 15, 15, 14, 14, 14, 13, 12,
    12, 11, 11, 11, 11, 10, 10, 10, 10, 10, 10, 10, 10, 10, 9, 9, 9, 9, 9, 9, 9, 9, 8, 7, 6, 6, 6,
    6, 6, 6, 6, 6, 6, 5, 4, 4, 4, 4, 4, 4, 4, 4, 3, 2, 2, 2, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0]
theorem len18 : L18.length = (triSteps 13).length := by decide +kernel
set_option trustEvalAsAxioms true in
theorem ok18 : check 13 18 18 ((triSteps 13).zip L18) = true := by native_decide

end Integ.Tri13
