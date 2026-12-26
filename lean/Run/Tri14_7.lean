import Search
/-! Certified runs: board Tri14, piece sizes [7]. -/
namespace Integ.Tri14

def L7 : List Nat :=
  [33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 32, 31, 31, 30, 30, 29, 29, 28, 28,
    28, 28, 28, 28, 27, 26, 25, 25, 24, 24, 23, 23, 23, 23, 23, 23, 22, 21, 20, 20, 20, 19, 19,
    19, 19, 19, 18, 18, 17, 16, 16, 15, 15, 15, 15, 15, 15, 14, 14, 13, 12, 12, 12, 12, 12, 11,
    10, 10, 9, 9, 9, 8, 7, 7, 7, 6, 6, 6, 6, 6, 6, 5, 4, 4, 4, 4, 4, 3, 2, 2, 2, 2, 1, 0, 0, 0, 0,
    0, 0, 0, 0]
theorem len7 : L7.length = (triSteps 14).length := by decide +kernel
set_option trustEvalAsAxioms true in
theorem ok7 : check 14 7 33 ((triSteps 14).zip L7) = true := by native_decide

end Integ.Tri14
