import Search
/-! Certified runs: board Tri12, piece sizes [3, 6, 9, 12, 15, 18, 21, 24, 27, 30]. -/
namespace Integ.Tri12

def L3 : List Nat :=
  [30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 29, 28, 28, 27, 27, 27, 26,
    26, 25, 24, 23, 23, 23, 22, 22, 21, 21, 20, 20, 19, 19, 18, 17, 17, 17, 16, 16, 15, 14, 14,
    13, 13, 13, 12, 11, 11, 10, 10, 9, 9, 8, 8, 7, 7, 6, 6, 5, 5, 4, 4, 4, 3, 2, 2, 2, 2, 1, 0, 0,
    0, 0]
theorem len3 : L3.length = (triSteps 12).length := by decide +kernel
set_option trustEvalAsAxioms true in
theorem ok3 : check 12 3 30 ((triSteps 12).zip L3) = true := by native_decide

def L6 : List Nat :=
  [27, 27, 27, 27, 27, 26, 26, 26, 25, 25, 25, 24, 24, 24, 23, 23, 22, 21, 21, 21, 20, 20, 19, 19,
    19, 18, 17, 17, 17, 17, 16, 16, 16, 15, 15, 14, 14, 14, 13, 13, 13, 12, 12, 11, 11, 10, 10, 9,
    9, 9, 9, 8, 7, 6, 6, 6, 6, 6, 6, 5, 5, 4, 4, 4, 3, 3, 3, 3, 2, 2, 1, 0, 0, 0, 0, 0, 0, 0]
theorem len6 : L6.length = (triSteps 12).length := by decide +kernel
set_option trustEvalAsAxioms true in
theorem ok6 : check 12 6 27 ((triSteps 12).zip L6) = true := by native_decide

def L9 : List Nat :=
  [23, 23, 23, 22, 22, 22, 21, 21, 21, 20, 20, 20, 20, 19, 18, 18, 18, 17, 17, 16, 16, 16, 16, 16,
    16, 15, 15, 14, 13, 13, 13, 13, 12, 12, 12, 11, 11, 11, 11, 10, 9, 9, 8, 8, 8, 7, 7, 7, 7, 7,
    7, 6, 6, 6, 5, 5, 5, 5, 4, 3, 3, 3, 3, 3, 3, 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
theorem len9 : L9.length = (triSteps 12).length := by decide +kernel
set_option trustEvalAsAxioms true in
theorem ok9 : check 12 9 24 ((triSteps 12).zip L9) = true := by native_decide

def L12 : List Nat :=
  [20, 20, 19, 19, 19, 19, 18, 18, 18, 17, 17, 17, 17, 16, 15, 15, 14, 14, 14, 14, 14, 14, 14, 14,
    13, 13, 12, 11, 11, 11, 11, 10, 9, 9, 9, 9, 8, 8, 8, 8, 8, 8, 8, 8, 7, 7, 7, 6, 6, 6, 5, 5, 4,
    4, 4, 4, 4, 4, 4, 3, 2, 2, 2, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
theorem len12 : L12.length = (triSteps 12).length := by decide +kernel
set_option trustEvalAsAxioms true in
theorem ok12 : check 12 12 21 ((triSteps 12).zip L12) = true := by native_decide

def L15 : List Nat :=
  [17, 17, 17, 16, 16, 16, 16, 15, 15, 15, 15, 15, 14, 14, 14, 14, 13, 13, 13, 12, 12, 11, 10, 10,
    10, 10, 9, 9, 9, 9, 9, 9, 9, 9, 9, 8, 8, 8, 8, 8, 7, 6, 6, 6, 5, 5, 5, 5, 5, 5, 5, 5, 4, 3, 3,
    3, 3, 3, 3, 2, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
theorem len15 : L15.length = (triSteps 12).length := by decide +kernel
set_option trustEvalAsAxioms true in
theorem ok15 : check 12 15 18 ((triSteps 12).zip L15) = true := by native_decide

def L18 : List Nat :=
  [15, 15, 15, 15, 15, 15, 14, 14, 14, 13, 12, 12, 11, 11, 11, 11, 10, 10, 10, 10, 10, 10, 10, 10,
    10, 9, 9, 9, 9, 9, 9, 9, 9, 8, 7, 6, 6, 6, 6, 6, 6, 6, 6, 6, 5, 4, 4, 4, 4, 4, 4, 4, 4, 3, 2,
    2, 2, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
theorem len18 : L18.length = (triSteps 12).length := by decide +kernel
set_option trustEvalAsAxioms true in
theorem ok18 : check 12 18 15 ((triSteps 12).zip L18) = true := by native_decide

def L21 : List Nat :=
  [12, 12, 12, 12, 12, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 10, 10, 10, 10, 10, 10, 10, 10, 10,
    9, 9, 8, 8, 7, 7, 7, 7, 7, 7, 7, 6, 5, 5, 5, 5, 5, 5, 5, 5, 5, 4, 4, 4, 4, 4, 3, 3, 3, 2, 2,
    1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
theorem len21 : L21.length = (triSteps 12).length := by decide +kernel
set_option trustEvalAsAxioms true in
theorem ok21 : check 12 21 12 ((triSteps 12).zip L21) = true := by native_decide

def L24 : List Nat :=
  [9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 8, 8, 8, 8, 7, 6, 6, 6, 6, 6, 6,
    6, 6, 6, 6, 5, 5, 5, 5, 5, 5, 5, 4, 4, 4, 3, 3, 3, 3, 2, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
theorem len24 : L24.length = (triSteps 12).length := by decide +kernel
set_option trustEvalAsAxioms true in
theorem ok24 : check 12 24 9 ((triSteps 12).zip L24) = true := by native_decide

def L27 : List Nat :=
  [6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6,
    6, 6, 6, 5, 5, 4, 4, 4, 4, 4, 4, 4, 3, 3, 3, 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
theorem len27 : L27.length = (triSteps 12).length := by decide +kernel
set_option trustEvalAsAxioms true in
theorem ok27 : check 12 27 6 ((triSteps 12).zip L27) = true := by native_decide

def L30 : List Nat :=
  [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3,
    3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
theorem len30 : L30.length = (triSteps 12).length := by decide +kernel
set_option trustEvalAsAxioms true in
theorem ok30 : check 12 30 3 ((triSteps 12).zip L30) = true := by native_decide

end Integ.Tri12
