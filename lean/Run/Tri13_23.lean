import Search
/-! Certified runs: board Tri13, piece sizes [23]. -/
namespace Integ.Tri13

def L23 : List Nat :=
  [13, 13, 13, 13, 13, 13, 13, 13, 13, 12, 12, 12, 12, 12, 12, 12, 12, 11, 11, 11, 11, 11, 11, 11,
    11, 11, 11, 10, 10, 10, 10, 10, 10, 10, 9, 9, 8, 8, 7, 7, 7, 7, 7, 7, 7, 7, 6, 6, 6, 5, 5, 5,
    5, 5, 5, 5, 5, 4, 4, 3, 3, 3, 3, 3, 2, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0]
theorem len23 : L23.length = (triSteps 13).length := by decide +kernel
set_option trustEvalAsAxioms true in
theorem ok23 : check 13 23 13 ((triSteps 13).zip L23) = true := by native_decide

end Integ.Tri13
