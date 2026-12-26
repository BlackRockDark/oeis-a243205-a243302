import Search
/-! Certified runs: board Tri13, piece sizes [26]. -/
namespace Integ.Tri13

def L26 : List Nat :=
  [10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10,
    10, 10, 10, 10, 9, 9, 8, 8, 8, 8, 8, 8, 7, 7, 7, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 5, 4, 4, 4, 4,
    4, 4, 4, 4, 3, 3, 2, 2, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0]
theorem len26 : L26.length = (triSteps 13).length := by decide +kernel
set_option trustEvalAsAxioms true in
theorem ok26 : check 13 26 10 ((triSteps 13).zip L26) = true := by native_decide

end Integ.Tri13
