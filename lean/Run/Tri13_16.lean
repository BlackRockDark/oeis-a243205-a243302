import Search
/-! Certified runs: board Tri13, piece sizes [16]. -/
namespace Integ.Tri13

def L16 : List Nat :=
  [20, 20, 20, 20, 20, 20, 19, 19, 18, 17, 17, 17, 17, 17, 17, 16, 16, 16, 15, 15, 15, 15, 15, 14,
    14, 14, 14, 13, 13, 12, 12, 11, 10, 10, 10, 10, 10, 10, 10, 9, 9, 9, 9, 9, 9, 9, 9, 9, 8, 8,
    8, 7, 6, 6, 6, 6, 6, 5, 5, 5, 5, 5, 5, 5, 4, 4, 3, 3, 3, 3, 3, 2, 2, 1, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
theorem len16 : L16.length = (triSteps 13).length := by decide +kernel
set_option trustEvalAsAxioms true in
theorem ok16 : check 13 16 20 ((triSteps 13).zip L16) = true := by native_decide

end Integ.Tri13
