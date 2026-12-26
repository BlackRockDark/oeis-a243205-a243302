import Search
/-! Certified runs: board Tri12, piece sizes [2, 5, 8, 11, 14, 17, 20, 23, 26, 29, 32]. -/
namespace Integ.Tri12

def L2 : List Nat :=
  [31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 30, 30,
    29, 28, 28, 27, 27, 26, 25, 25, 25, 24, 23, 22, 22, 21, 21, 20, 20, 19, 19, 18, 17, 17, 16,
    15, 15, 15, 14, 13, 13, 12, 11, 11, 11, 10, 9, 9, 8, 8, 8, 7, 6, 5, 5, 4, 4, 3, 3, 3, 2, 1, 1,
    0, 0, 0]
theorem len2 : L2.length = (triSteps 12).length := by decide +kernel
set_option trustEvalAsAxioms true in
theorem ok2 : check 12 2 31 ((triSteps 12).zip L2) = true := by native_decide

def L5 : List Nat :=
  [28, 28, 28, 28, 28, 28, 28, 28, 27, 27, 27, 26, 26, 26, 25, 25, 24, 24, 23, 22, 22, 22, 22, 21,
    21, 20, 20, 19, 19, 18, 17, 17, 17, 17, 16, 16, 16, 15, 14, 14, 14, 14, 13, 13, 12, 11, 11,
    10, 10, 10, 10, 9, 9, 8, 8, 7, 6, 6, 6, 5, 5, 5, 5, 4, 3, 3, 3, 3, 3, 2, 1, 1, 0, 0, 0, 0, 0,
    0]
theorem len5 : L5.length = (triSteps 12).length := by decide +kernel
set_option trustEvalAsAxioms true in
theorem ok5 : check 12 5 28 ((triSteps 12).zip L5) = true := by native_decide

def L8 : List Nat :=
  [25, 25, 24, 24, 24, 23, 23, 22, 21, 21, 21, 21, 21, 21, 20, 20, 19, 19, 18, 18, 17, 17, 17, 17,
    17, 16, 15, 15, 15, 14, 14, 14, 13, 13, 13, 12, 12, 11, 11, 11, 11, 11, 10, 10, 9, 8, 7, 7, 7,
    7, 7, 7, 6, 6, 6, 6, 5, 5, 4, 4, 4, 4, 4, 3, 3, 2, 2, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]
theorem len8 : L8.length = (triSteps 12).length := by decide +kernel
set_option trustEvalAsAxioms true in
theorem ok8 : check 12 8 25 ((triSteps 12).zip L8) = true := by native_decide

def L11 : List Nat :=
  [22, 21, 20, 20, 20, 19, 19, 19, 19, 19, 18, 18, 18, 18, 17, 17, 16, 16, 15, 14, 14, 14, 14, 14,
    14, 13, 13, 12, 12, 12, 11, 11, 11, 11, 10, 9, 9, 8, 8, 8, 8, 8, 8, 8, 7, 7, 7, 7, 7, 6, 6, 5,
    4, 4, 4, 4, 4, 4, 4, 3, 3, 3, 3, 2, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
theorem len11 : L11.length = (triSteps 12).length := by decide +kernel
set_option trustEvalAsAxioms true in
theorem ok11 : check 12 11 22 ((triSteps 12).zip L11) = true := by native_decide

def L14 : List Nat :=
  [19, 19, 18, 18, 17, 16, 16, 16, 16, 16, 16, 16, 15, 15, 15, 14, 14, 13, 13, 13, 12, 12, 12, 12,
    11, 10, 10, 9, 9, 9, 9, 9, 9, 9, 9, 9, 8, 8, 8, 8, 8, 8, 7, 6, 5, 5, 5, 5, 5, 5, 5, 5, 4, 4,
    4, 4, 4, 3, 3, 3, 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
theorem len14 : L14.length = (triSteps 12).length := by decide +kernel
set_option trustEvalAsAxioms true in
theorem ok14 : check 12 14 19 ((triSteps 12).zip L14) = true := by native_decide

def L17 : List Nat :=
  [16, 16, 16, 15, 15, 15, 15, 15, 14, 14, 14, 14, 13, 13, 12, 11, 10, 10, 10, 10, 10, 10, 10, 10,
    10, 10, 9, 9, 9, 9, 9, 9, 9, 9, 8, 8, 7, 6, 6, 6, 6, 6, 6, 6, 5, 5, 5, 5, 5, 5, 4, 4, 4, 3, 3,
    3, 3, 2, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
theorem len17 : L17.length = (triSteps 12).length := by decide +kernel
set_option trustEvalAsAxioms true in
theorem ok17 : check 12 17 16 ((triSteps 12).zip L17) = true := by native_decide

def L20 : List Nat :=
  [13, 13, 13, 13, 13, 12, 11, 11, 11, 11, 11, 11, 11, 11, 11, 10, 10, 10, 10, 10, 10, 10, 10, 10,
    10, 9, 9, 9, 9, 8, 7, 7, 7, 7, 7, 6, 6, 6, 6, 6, 6, 6, 5, 5, 5, 4, 4, 4, 4, 4, 4, 3, 3, 3, 2,
    1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
theorem len20 : L20.length = (triSteps 12).length := by decide +kernel
set_option trustEvalAsAxioms true in
theorem ok20 : check 12 20 13 ((triSteps 12).zip L20) = true := by native_decide

def L23 : List Nat :=
  [10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 9, 9, 8, 8,
    7, 7, 7, 7, 7, 7, 7, 7, 6, 6, 6, 5, 5, 5, 5, 5, 5, 5, 5, 4, 4, 3, 3, 3, 3, 3, 2, 2, 1, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
theorem len23 : L23.length = (triSteps 12).length := by decide +kernel
set_option trustEvalAsAxioms true in
theorem ok23 : check 12 23 10 ((triSteps 12).zip L23) = true := by native_decide

def L26 : List Nat :=
  [7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 6, 6, 6, 6, 6, 6,
    6, 6, 6, 6, 5, 4, 4, 4, 4, 4, 4, 4, 4, 3, 3, 2, 2, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
theorem len26 : L26.length = (triSteps 12).length := by decide +kernel
set_option trustEvalAsAxioms true in
theorem ok26 : check 12 26 7 ((triSteps 12).zip L26) = true := by native_decide

def L29 : List Nat :=
  [4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4,
    4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 3, 3, 2, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
theorem len29 : L29.length = (triSteps 12).length := by decide +kernel
set_option trustEvalAsAxioms true in
theorem ok29 : check 12 29 4 ((triSteps 12).zip L29) = true := by native_decide

def L32 : List Nat :=
  [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
theorem len32 : L32.length = (triSteps 12).length := by decide +kernel
set_option trustEvalAsAxioms true in
theorem ok32 : check 12 32 1 ((triSteps 12).zip L32) = true := by native_decide

end Integ.Tri12
