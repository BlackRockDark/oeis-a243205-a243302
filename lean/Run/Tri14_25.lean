import Search
/-! Certified runs: board Tri14, piece sizes [25]. -/
namespace Integ.Tri14

def L25 : List Nat :=
  [15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 14, 13, 13, 13, 12, 12, 12, 12, 12,
    12, 12, 12, 12, 12, 12, 12, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 10, 10, 10, 9, 9, 8, 8, 8,
    8, 8, 7, 7, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 5, 5, 5, 5, 5, 5, 4, 4, 4, 4, 3, 2, 2, 2, 2, 1, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
theorem len25 : L25.length = (triSteps 14).length := by decide +kernel
set_option trustEvalAsAxioms true in
theorem ok25 : check 14 25 15 ((triSteps 14).zip L25) = true := by native_decide

end Integ.Tri14
