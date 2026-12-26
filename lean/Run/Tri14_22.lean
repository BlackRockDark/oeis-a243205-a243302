import Search
/-! Certified runs: board Tri14, piece sizes [22]. -/
namespace Integ.Tri14

def L22 : List Nat :=
  [18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 17, 16, 16, 16, 15, 15, 15, 15, 14,
    14, 13, 12, 12, 12, 12, 12, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 10, 10, 10, 10, 10,
    10, 10, 10, 10, 9, 8, 7, 7, 7, 7, 7, 7, 7, 7, 6, 6, 5, 5, 5, 5, 5, 5, 5, 5, 5, 4, 3, 3, 3, 3,
    3, 3, 2, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
theorem len22 : L22.length = (triSteps 14).length := by decide +kernel
set_option trustEvalAsAxioms true in
theorem ok22 : check 14 22 18 ((triSteps 14).zip L22) = true := by native_decide

end Integ.Tri14
