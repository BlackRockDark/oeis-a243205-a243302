import Search
/-! Certified runs: board Tri14, piece sizes [32]. -/
namespace Integ.Tri14

def L32 : List Nat :=
  [8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8,
    8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 7, 7, 7, 7, 7, 7, 7, 7, 7, 6, 6, 6, 5, 5, 5, 5, 5, 5, 5, 5, 4,
    4, 4, 3, 3, 3, 3, 2, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
theorem len32 : L32.length = (triSteps 14).length := by decide +kernel
set_option trustEvalAsAxioms true in
theorem ok32 : check 14 32 8 ((triSteps 14).zip L32) = true := by native_decide

end Integ.Tri14
