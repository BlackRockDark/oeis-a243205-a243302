import Search
/-! Certified runs: board Tri14, piece sizes [8]. -/
namespace Integ.Tri14

def L8 : List Nat :=
  [32, 32, 32, 32, 32, 32, 32, 32, 32, 31, 31, 31, 31, 31, 31, 30, 30, 29, 29, 28, 28, 27, 26, 26,
    26, 26, 26, 25, 25, 24, 24, 24, 23, 23, 22, 21, 21, 21, 21, 21, 21, 20, 20, 19, 19, 18, 18,
    17, 17, 17, 17, 17, 16, 15, 15, 15, 14, 14, 14, 13, 13, 13, 12, 12, 11, 11, 11, 11, 11, 10,
    10, 9, 8, 7, 7, 7, 7, 7, 7, 6, 6, 6, 6, 5, 5, 4, 4, 4, 4, 4, 3, 3, 2, 2, 2, 1, 0, 0, 0, 0, 0,
    0, 0, 0, 0]
theorem len8 : L8.length = (triSteps 14).length := by decide +kernel
set_option trustEvalAsAxioms true in
theorem ok8 : check 14 8 32 ((triSteps 14).zip L8) = true := by native_decide

end Integ.Tri14
