import Search
/-! Certified runs: board Tri14, piece sizes [19]. -/
namespace Integ.Tri14

def L19 : List Nat :=
  [21, 21, 21, 21, 21, 21, 21, 20, 20, 19, 19, 19, 19, 19, 18, 18, 18, 17, 17, 16, 16, 16, 16, 16,
    16, 16, 16, 16, 16, 15, 14, 14, 14, 13, 13, 12, 11, 11, 11, 11, 11, 11, 11, 10, 10, 10, 10,
    10, 10, 10, 10, 10, 9, 9, 9, 9, 9, 9, 8, 7, 7, 7, 6, 6, 6, 6, 6, 6, 6, 6, 5, 5, 4, 4, 4, 4, 4,
    4, 4, 3, 3, 2, 2, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
theorem len19 : L19.length = (triSteps 14).length := by decide +kernel
set_option trustEvalAsAxioms true in
theorem ok19 : check 14 19 21 ((triSteps 14).zip L19) = true := by native_decide

end Integ.Tri14
