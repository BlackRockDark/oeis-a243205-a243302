import Search
/-! Certified runs: board Tri11, piece sizes [3, 6, 9, 12, 15, 18, 21, 24, 27]. -/
namespace Integ.Tri11

def L3 : List Nat :=
  [26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 25, 24, 23, 23, 23, 22, 22, 21, 21, 20, 20,
    19, 19, 18, 17, 17, 17, 16, 16, 15, 14, 14, 13, 13, 13, 12, 11, 11, 10, 10, 9, 9, 8, 8, 7, 7,
    6, 6, 5, 5, 4, 4, 4, 3, 2, 2, 2, 2, 1, 0, 0, 0, 0]
theorem len3 : L3.length = (triSteps 11).length := by decide +kernel
set_option trustEvalAsAxioms true in
theorem ok3 : check 11 3 26 ((triSteps 11).zip L3) = true := by native_decide

def L6 : List Nat :=
  [23, 23, 23, 23, 22, 21, 21, 21, 20, 20, 19, 19, 19, 18, 17, 17, 17, 17, 16, 16, 16, 15, 15, 14,
    14, 14, 13, 13, 13, 12, 12, 11, 11, 10, 10, 9, 9, 9, 9, 8, 7, 6, 6, 6, 6, 6, 6, 5, 5, 4, 4, 4,
    3, 3, 3, 3, 2, 2, 1, 0, 0, 0, 0, 0, 0, 0]
theorem len6 : L6.length = (triSteps 11).length := by decide +kernel
set_option trustEvalAsAxioms true in
theorem ok6 : check 11 6 23 ((triSteps 11).zip L6) = true := by native_decide

def L9 : List Nat :=
  [20, 19, 18, 18, 18, 17, 17, 16, 16, 16, 16, 16, 16, 15, 15, 14, 13, 13, 13, 13, 12, 12, 12, 11,
    11, 11, 11, 10, 9, 9, 8, 8, 8, 7, 7, 7, 7, 7, 7, 6, 6, 6, 5, 5, 5, 5, 4, 3, 3, 3, 3, 3, 3, 2,
    1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
theorem len9 : L9.length = (triSteps 11).length := by decide +kernel
set_option trustEvalAsAxioms true in
theorem ok9 : check 11 9 20 ((triSteps 11).zip L9) = true := by native_decide

def L12 : List Nat :=
  [17, 16, 15, 15, 14, 14, 14, 14, 14, 14, 14, 14, 13, 13, 12, 11, 11, 11, 11, 10, 9, 9, 9, 9, 8,
    8, 8, 8, 8, 8, 8, 8, 7, 7, 7, 6, 6, 6, 5, 5, 4, 4, 4, 4, 4, 4, 4, 3, 2, 2, 2, 2, 1, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
theorem len12 : L12.length = (triSteps 11).length := by decide +kernel
set_option trustEvalAsAxioms true in
theorem ok12 : check 11 12 17 ((triSteps 11).zip L12) = true := by native_decide

def L15 : List Nat :=
  [14, 14, 14, 14, 13, 13, 13, 12, 12, 11, 10, 10, 10, 10, 9, 9, 9, 9, 9, 9, 9, 9, 9, 8, 8, 8, 8,
    8, 7, 6, 6, 6, 5, 5, 5, 5, 5, 5, 5, 5, 4, 3, 3, 3, 3, 3, 3, 2, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0]
theorem len15 : L15.length = (triSteps 11).length := by decide +kernel
set_option trustEvalAsAxioms true in
theorem ok15 : check 11 15 14 ((triSteps 11).zip L15) = true := by native_decide

def L18 : List Nat :=
  [11, 11, 11, 11, 10, 10, 10, 10, 10, 10, 10, 10, 10, 9, 9, 9, 9, 9, 9, 9, 9, 8, 7, 6, 6, 6, 6,
    6, 6, 6, 6, 6, 5, 4, 4, 4, 4, 4, 4, 4, 4, 3, 2, 2, 2, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0]
theorem len18 : L18.length = (triSteps 11).length := by decide +kernel
set_option trustEvalAsAxioms true in
theorem ok18 : check 11 18 11 ((triSteps 11).zip L18) = true := by native_decide

def L21 : List Nat :=
  [8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 7, 7, 7, 7, 7, 7, 7, 6, 5, 5, 5, 5, 5, 5, 5, 5,
    5, 4, 4, 4, 4, 4, 3, 3, 3, 2, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0]
theorem len21 : L21.length = (triSteps 11).length := by decide +kernel
set_option trustEvalAsAxioms true in
theorem ok21 : check 11 21 8 ((triSteps 11).zip L21) = true := by native_decide

def L24 : List Nat :=
  [5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 4,
    4, 4, 3, 3, 3, 3, 2, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0]
theorem len24 : L24.length = (triSteps 11).length := by decide +kernel
set_option trustEvalAsAxioms true in
theorem ok24 : check 11 24 5 ((triSteps 11).zip L24) = true := by native_decide

def L27 : List Nat :=
  [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2,
    2, 2, 2, 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0]
theorem len27 : L27.length = (triSteps 11).length := by decide +kernel
set_option trustEvalAsAxioms true in
theorem ok27 : check 11 27 2 ((triSteps 11).zip L27) = true := by native_decide

end Integ.Tri11
