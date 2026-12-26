import Search
/-! Certified runs: board Tri14, piece sizes [24]. -/
namespace Integ.Tri14

def L24 : List Nat :=
  [16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 15, 15, 14, 13, 12, 12, 12, 12,
    12, 12, 12, 12, 12, 12, 12, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 10, 10, 10, 10, 10, 9, 9,
    8, 8, 8, 8, 7, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 5, 5, 5, 5, 5, 5, 5, 4, 4, 4, 3, 3, 3, 3, 2, 2,
    1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
theorem len24 : L24.length = (triSteps 14).length := by decide +kernel
set_option trustEvalAsAxioms true in
theorem ok24 : check 14 24 16 ((triSteps 14).zip L24) = true := by native_decide

end Integ.Tri14
