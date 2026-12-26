import Search
/-! Certified runs: board Tri13, piece sizes [14]. -/
namespace Integ.Tri13

def L14 : List Nat :=
  [22, 22, 22, 21, 21, 20, 20, 20, 20, 20, 20, 20, 20, 19, 19, 18, 18, 17, 16, 16, 16, 16, 16, 16,
    16, 15, 15, 15, 14, 14, 13, 13, 13, 12, 12, 12, 12, 11, 10, 10, 9, 9, 9, 9, 9, 9, 9, 9, 9, 8,
    8, 8, 8, 8, 8, 7, 6, 5, 5, 5, 5, 5, 5, 5, 5, 4, 4, 4, 4, 4, 3, 3, 3, 2, 1, 1, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
theorem len14 : L14.length = (triSteps 13).length := by decide +kernel
set_option trustEvalAsAxioms true in
theorem ok14 : check 13 14 22 ((triSteps 13).zip L14) = true := by native_decide

end Integ.Tri13
