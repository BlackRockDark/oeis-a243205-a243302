import Search
/-! Certified runs: board Tri14, piece sizes [21]. -/
namespace Integ.Tri14

def L21 : List Nat :=
  [19, 19, 19, 19, 19, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 17, 17, 16, 16, 15, 15, 15, 15,
    14, 14, 14, 14, 13, 12, 12, 12, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 10, 10, 10, 10, 10,
    10, 10, 10, 10, 9, 9, 8, 8, 7, 7, 7, 7, 7, 7, 7, 6, 5, 5, 5, 5, 5, 5, 5, 5, 5, 4, 4, 4, 4, 4,
    3, 3, 3, 2, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
theorem len21 : L21.length = (triSteps 14).length := by decide +kernel
set_option trustEvalAsAxioms true in
theorem ok21 : check 14 21 19 ((triSteps 14).zip L21) = true := by native_decide

end Integ.Tri14
