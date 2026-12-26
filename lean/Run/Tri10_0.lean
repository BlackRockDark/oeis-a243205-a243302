import Search
/-! Certified runs: board Tri10, piece sizes [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24]. -/
namespace Integ.Tri10

def L1 : List Nat :=
  [36, 35, 34, 34, 33, 32, 32, 31, 30, 30, 29, 28, 28, 27, 26, 26, 25, 24, 24, 23, 22, 22, 21, 20,
    20, 19, 18, 18, 17, 16, 16, 15, 14, 14, 13, 12, 12, 11, 10, 9, 9, 8, 8, 7, 6, 6, 5, 4, 3, 3,
    2, 2, 1, 0, 0]
theorem len1 : L1.length = (triSteps 10).length := by decide +kernel
set_option trustEvalAsAxioms true in
theorem ok1 : check 10 1 36 ((triSteps 10).zip L1) = true := by native_decide

def L2 : List Nat :=
  [23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 22, 22, 21, 21, 20, 20, 19, 19, 18, 17, 17, 16,
    15, 15, 15, 14, 13, 13, 12, 11, 11, 11, 10, 9, 9, 8, 8, 8, 7, 6, 5, 5, 4, 4, 3, 3, 3, 2, 1, 1,
    0, 0, 0]
theorem len2 : L2.length = (triSteps 10).length := by decide +kernel
set_option trustEvalAsAxioms true in
theorem ok2 : check 10 2 23 ((triSteps 10).zip L2) = true := by native_decide

def L3 : List Nat :=
  [22, 22, 22, 22, 22, 22, 22, 22, 22, 21, 21, 20, 20, 19, 19, 18, 17, 17, 17, 16, 16, 15, 14, 14,
    13, 13, 13, 12, 11, 11, 10, 10, 9, 9, 8, 8, 7, 7, 6, 6, 5, 5, 4, 4, 4, 3, 2, 2, 2, 2, 1, 0, 0,
    0, 0]
theorem len3 : L3.length = (triSteps 10).length := by decide +kernel
set_option trustEvalAsAxioms true in
theorem ok3 : check 10 3 22 ((triSteps 10).zip L3) = true := by native_decide

def L4 : List Nat :=
  [21, 21, 21, 21, 21, 20, 20, 19, 19, 19, 19, 18, 17, 17, 16, 15, 15, 15, 15, 15, 14, 13, 13, 12,
    12, 12, 11, 11, 10, 9, 9, 8, 8, 8, 8, 7, 6, 5, 5, 5, 5, 4, 4, 3, 3, 3, 2, 2, 2, 1, 0, 0, 0, 0,
    0]
theorem len4 : L4.length = (triSteps 10).length := by decide +kernel
set_option trustEvalAsAxioms true in
theorem ok4 : check 10 4 21 ((triSteps 10).zip L4) = true := by native_decide

def L5 : List Nat :=
  [20, 20, 20, 20, 19, 19, 18, 17, 17, 17, 17, 16, 16, 16, 15, 14, 14, 14, 14, 13, 13, 12, 11, 11,
    10, 10, 10, 10, 9, 9, 8, 8, 7, 6, 6, 6, 5, 5, 5, 5, 4, 3, 3, 3, 3, 3, 2, 1, 1, 0, 0, 0, 0, 0,
    0]
theorem len5 : L5.length = (triSteps 10).length := by decide +kernel
set_option trustEvalAsAxioms true in
theorem ok5 : check 10 5 20 ((triSteps 10).zip L5) = true := by native_decide

def L6 : List Nat :=
  [19, 19, 18, 17, 17, 17, 17, 16, 16, 16, 15, 15, 14, 14, 14, 13, 13, 13, 12, 12, 11, 11, 10, 10,
    9, 9, 9, 9, 8, 7, 6, 6, 6, 6, 6, 6, 5, 5, 4, 4, 4, 3, 3, 3, 3, 2, 2, 1, 0, 0, 0, 0, 0, 0, 0]
theorem len6 : L6.length = (triSteps 10).length := by decide +kernel
set_option trustEvalAsAxioms true in
theorem ok6 : check 10 6 19 ((triSteps 10).zip L6) = true := by native_decide

def L7 : List Nat :=
  [18, 18, 17, 16, 16, 15, 15, 15, 15, 15, 15, 14, 14, 13, 12, 12, 12, 12, 12, 11, 10, 10, 9, 9,
    9, 8, 7, 7, 7, 6, 6, 6, 6, 6, 6, 5, 4, 4, 4, 4, 4, 3, 2, 2, 2, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0]
theorem len7 : L7.length = (triSteps 10).length := by decide +kernel
set_option trustEvalAsAxioms true in
theorem ok7 : check 10 7 18 ((triSteps 10).zip L7) = true := by native_decide

def L8 : List Nat :=
  [17, 17, 16, 15, 15, 15, 14, 14, 14, 13, 13, 13, 12, 12, 11, 11, 11, 11, 11, 10, 10, 9, 8, 7, 7,
    7, 7, 7, 7, 6, 6, 6, 6, 5, 5, 4, 4, 4, 4, 4, 3, 3, 2, 2, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]
theorem len8 : L8.length = (triSteps 10).length := by decide +kernel
set_option trustEvalAsAxioms true in
theorem ok8 : check 10 8 17 ((triSteps 10).zip L8) = true := by native_decide

def L9 : List Nat :=
  [16, 16, 15, 15, 14, 13, 13, 13, 13, 12, 12, 12, 11, 11, 11, 11, 10, 9, 9, 8, 8, 8, 7, 7, 7, 7,
    7, 7, 6, 6, 6, 5, 5, 5, 5, 4, 3, 3, 3, 3, 3, 3, 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
theorem len9 : L9.length = (triSteps 10).length := by decide +kernel
set_option trustEvalAsAxioms true in
theorem ok9 : check 10 9 16 ((triSteps 10).zip L9) = true := by native_decide

def L10 : List Nat :=
  [14, 14, 13, 13, 13, 13, 12, 12, 12, 12, 12, 12, 11, 10, 10, 9, 8, 8, 8, 8, 8, 8, 7, 7, 7, 7, 7,
    7, 6, 5, 5, 5, 5, 5, 4, 4, 3, 3, 3, 3, 3, 2, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
theorem len10 : L10.length = (triSteps 10).length := by decide +kernel
set_option trustEvalAsAxioms true in
theorem ok10 : check 10 10 15 ((triSteps 10).zip L10) = true := by native_decide

def L11 : List Nat :=
  [14, 14, 13, 13, 12, 12, 12, 11, 11, 11, 11, 10, 9, 9, 8, 8, 8, 8, 8, 8, 8, 7, 7, 7, 7, 7, 6, 6,
    5, 4, 4, 4, 4, 4, 4, 4, 3, 3, 3, 3, 2, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
theorem len11 : L11.length = (triSteps 10).length := by decide +kernel
set_option trustEvalAsAxioms true in
theorem ok11 : check 10 11 14 ((triSteps 10).zip L11) = true := by native_decide

def L12 : List Nat :=
  [13, 13, 13, 12, 11, 11, 11, 11, 10, 9, 9, 9, 9, 8, 8, 8, 8, 8, 8, 8, 8, 7, 7, 7, 6, 6, 6, 5, 5,
    4, 4, 4, 4, 4, 4, 4, 3, 2, 2, 2, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
theorem len12 : L12.length = (triSteps 10).length := by decide +kernel
set_option trustEvalAsAxioms true in
theorem ok12 : check 10 12 13 ((triSteps 10).zip L12) = true := by native_decide

def L13 : List Nat :=
  [12, 12, 12, 11, 11, 10, 9, 9, 9, 9, 9, 9, 9, 8, 8, 8, 8, 8, 8, 8, 7, 7, 6, 5, 5, 5, 5, 5, 5, 4,
    4, 4, 4, 4, 4, 3, 3, 2, 2, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
theorem len13 : L13.length = (triSteps 10).length := by decide +kernel
set_option trustEvalAsAxioms true in
theorem ok13 : check 10 13 12 ((triSteps 10).zip L13) = true := by native_decide

def L14 : List Nat :=
  [11, 11, 10, 10, 9, 9, 9, 9, 9, 9, 9, 9, 9, 8, 8, 8, 8, 8, 8, 7, 6, 5, 5, 5, 5, 5, 5, 5, 5, 4,
    4, 4, 4, 4, 3, 3, 3, 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
theorem len14 : L14.length = (triSteps 10).length := by decide +kernel
set_option trustEvalAsAxioms true in
theorem ok14 : check 10 14 11 ((triSteps 10).zip L14) = true := by native_decide

def L15 : List Nat :=
  [10, 10, 10, 9, 9, 9, 9, 9, 9, 9, 9, 9, 8, 8, 8, 8, 8, 7, 6, 6, 6, 5, 5, 5, 5, 5, 5, 5, 5, 4, 3,
    3, 3, 3, 3, 3, 2, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
theorem len15 : L15.length = (triSteps 10).length := by decide +kernel
set_option trustEvalAsAxioms true in
theorem ok15 : check 10 15 10 ((triSteps 10).zip L15) = true := by native_decide

def L16 : List Nat :=
  [9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 8, 8, 8, 7, 6, 6, 6, 6, 6, 5, 5, 5, 5, 5, 5, 5, 4, 4, 3, 3,
    3, 3, 3, 2, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
theorem len16 : L16.length = (triSteps 10).length := by decide +kernel
set_option trustEvalAsAxioms true in
theorem ok16 : check 10 16 9 ((triSteps 10).zip L16) = true := by native_decide

def L17 : List Nat :=
  [8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 7, 6, 6, 6, 6, 6, 6, 6, 5, 5, 5, 5, 5, 5, 4, 4, 4, 3, 3,
    3, 3, 2, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
theorem len17 : L17.length = (triSteps 10).length := by decide +kernel
set_option trustEvalAsAxioms true in
theorem ok17 : check 10 17 8 ((triSteps 10).zip L17) = true := by native_decide

def L18 : List Nat :=
  [7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 6, 6, 6, 6, 6, 6, 6, 6, 6, 5, 4, 4, 4, 4, 4, 4, 4, 4, 3, 2,
    2, 2, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
theorem len18 : L18.length = (triSteps 10).length := by decide +kernel
set_option trustEvalAsAxioms true in
theorem ok18 : check 10 18 7 ((triSteps 10).zip L18) = true := by native_decide

def L19 : List Nat :=
  [6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 5, 5, 4, 4, 4, 4, 4, 4, 4, 3, 3, 2,
    2, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
theorem len19 : L19.length = (triSteps 10).length := by decide +kernel
set_option trustEvalAsAxioms true in
theorem ok19 : check 10 19 6 ((triSteps 10).zip L19) = true := by native_decide

def L20 : List Nat :=
  [5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 4, 4, 4, 4, 4, 4, 3, 3, 3, 2,
    1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
theorem len20 : L20.length = (triSteps 10).length := by decide +kernel
set_option trustEvalAsAxioms true in
theorem ok20 : check 10 20 5 ((triSteps 10).zip L20) = true := by native_decide

def L21 : List Nat :=
  [4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 3, 3, 2, 2,
    1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
theorem len21 : L21.length = (triSteps 10).length := by decide +kernel
set_option trustEvalAsAxioms true in
theorem ok21 : check 10 21 4 ((triSteps 10).zip L21) = true := by native_decide

def L22 : List Nat :=
  [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 2, 1,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
theorem len22 : L22.length = (triSteps 10).length := by decide +kernel
set_option trustEvalAsAxioms true in
theorem ok22 : check 10 22 3 ((triSteps 10).zip L22) = true := by native_decide

def L23 : List Nat :=
  [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
theorem len23 : L23.length = (triSteps 10).length := by decide +kernel
set_option trustEvalAsAxioms true in
theorem ok23 : check 10 23 2 ((triSteps 10).zip L23) = true := by native_decide

def L24 : List Nat :=
  [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
theorem len24 : L24.length = (triSteps 10).length := by decide +kernel
set_option trustEvalAsAxioms true in
theorem ok24 : check 10 24 1 ((triSteps 10).zip L24) = true := by native_decide

end Integ.Tri10
