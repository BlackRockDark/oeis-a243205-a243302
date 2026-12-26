import Search
/-! Certified runs: board Tri14, piece sizes [18]. -/
namespace Integ.Tri14

def L18 : List Nat :=
  [22, 22, 22, 22, 22, 22, 21, 21, 21, 21, 20, 20, 20, 19, 19, 19, 19, 18, 18, 17, 17, 17, 17, 17,
    16, 16, 16, 16, 16, 16, 15, 15, 15, 14, 14, 14, 13, 12, 12, 11, 11, 11, 11, 10, 10, 10, 10,
    10, 10, 10, 10, 10, 9, 9, 9, 9, 9, 9, 9, 9, 8, 7, 6, 6, 6, 6, 6, 6, 6, 6, 6, 5, 4, 4, 4, 4, 4,
    4, 4, 4, 3, 2, 2, 2, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
theorem len18 : L18.length = (triSteps 14).length := by decide +kernel
set_option trustEvalAsAxioms true in
theorem ok18 : check 14 18 22 ((triSteps 14).zip L18) = true := by native_decide

end Integ.Tri14
