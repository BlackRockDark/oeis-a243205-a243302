import Search
/-! Certified runs: board Tri14, piece sizes [20]. -/
namespace Integ.Tri14

def L20 : List Nat :=
  [20, 20, 20, 20, 20, 19, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 17, 17, 17, 16, 16, 16, 16, 15,
    15, 15, 15, 15, 15, 14, 14, 13, 12, 11, 11, 11, 11, 11, 11, 11, 11, 11, 10, 10, 10, 10, 10,
    10, 10, 10, 10, 10, 9, 9, 9, 9, 8, 7, 7, 7, 7, 7, 6, 6, 6, 6, 6, 6, 6, 5, 5, 5, 4, 4, 4, 4, 4,
    4, 3, 3, 3, 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
theorem len20 : L20.length = (triSteps 14).length := by decide +kernel
set_option trustEvalAsAxioms true in
theorem ok20 : check 14 20 20 ((triSteps 14).zip L20) = true := by native_decide

end Integ.Tri14
