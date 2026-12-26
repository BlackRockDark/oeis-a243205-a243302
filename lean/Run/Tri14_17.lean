import Search
/-! Certified runs: board Tri14, piece sizes [17]. -/
namespace Integ.Tri14

def L17 : List Nat :=
  [23, 23, 23, 23, 22, 22, 22, 22, 21, 21, 21, 21, 21, 21, 21, 20, 20, 19, 18, 17, 17, 17, 17, 17,
    17, 17, 17, 16, 16, 16, 15, 15, 15, 15, 15, 14, 14, 14, 14, 13, 13, 12, 11, 10, 10, 10, 10,
    10, 10, 10, 10, 10, 10, 9, 9, 9, 9, 9, 9, 9, 9, 8, 8, 7, 6, 6, 6, 6, 6, 6, 6, 5, 5, 5, 5, 5,
    5, 4, 4, 4, 3, 3, 3, 3, 2, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
theorem len17 : L17.length = (triSteps 14).length := by decide +kernel
set_option trustEvalAsAxioms true in
theorem ok17 : check 14 17 23 ((triSteps 14).zip L17) = true := by native_decide

end Integ.Tri14
