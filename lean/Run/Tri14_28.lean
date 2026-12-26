import Search
/-! Certified runs: board Tri14, piece sizes [28]. -/
namespace Integ.Tri14

def L28 : List Nat :=
  [12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12,
    12, 12, 12, 12, 12, 12, 11, 11, 11, 11, 11, 11, 10, 10, 10, 9, 8, 8, 7, 7, 7, 7, 7, 7, 7, 7,
    7, 7, 7, 6, 6, 6, 6, 6, 6, 6, 6, 5, 5, 5, 4, 4, 4, 4, 4, 4, 3, 3, 3, 2, 2, 1, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
theorem len28 : L28.length = (triSteps 14).length := by decide +kernel
set_option trustEvalAsAxioms true in
theorem ok28 : check 14 28 12 ((triSteps 14).zip L28) = true := by native_decide

end Integ.Tri14
