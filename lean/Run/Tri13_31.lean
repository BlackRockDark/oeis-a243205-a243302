import Search
/-! Certified runs: board Tri13, piece sizes [31]. -/
namespace Integ.Tri13

def L31 : List Nat :=
  [5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5,
    5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 4, 4, 3, 3, 3, 3, 3, 2, 2, 1, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
theorem len31 : L31.length = (triSteps 13).length := by decide +kernel
set_option trustEvalAsAxioms true in
theorem ok31 : check 13 31 5 ((triSteps 13).zip L31) = true := by native_decide

end Integ.Tri13
