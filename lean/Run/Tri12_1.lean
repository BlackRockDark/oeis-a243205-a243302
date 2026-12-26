import Search
/-! Certified runs: board Tri12, piece sizes [1, 4, 7, 10, 13, 16, 19, 22, 25, 28, 31]. -/
namespace Integ.Tri12

def L1 : List Nat :=
  [51, 50, 50, 49, 48, 48, 47, 46, 46, 45, 44, 44, 43, 42, 42, 41, 40, 40, 39, 38, 38, 37, 36, 36,
    35, 34, 34, 33, 32, 32, 31, 30, 30, 29, 28, 28, 27, 26, 26, 25, 24, 24, 23, 22, 22, 21, 20,
    20, 19, 18, 18, 17, 16, 16, 15, 14, 14, 13, 12, 12, 11, 10, 9, 9, 8, 8, 7, 6, 6, 5, 4, 3, 3,
    2, 2, 1, 0, 0]
theorem len1 : L1.length = (triSteps 12).length := by decide +kernel
set_option trustEvalAsAxioms true in
theorem ok1 : check 12 1 52 ((triSteps 12).zip L1) = true := by native_decide

def L4 : List Nat :=
  [29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 28, 27, 27, 26, 26, 26, 25, 24, 24, 24, 24,
    23, 22, 22, 21, 20, 20, 19, 19, 19, 19, 18, 17, 17, 16, 15, 15, 15, 15, 15, 14, 13, 13, 12,
    12, 12, 11, 11, 10, 9, 9, 8, 8, 8, 8, 7, 6, 5, 5, 5, 5, 4, 4, 3, 3, 3, 2, 2, 2, 1, 0, 0, 0, 0,
    0]
theorem len4 : L4.length = (triSteps 12).length := by decide +kernel
set_option trustEvalAsAxioms true in
theorem ok4 : check 12 4 29 ((triSteps 12).zip L4) = true := by native_decide

def L7 : List Nat :=
  [26, 26, 26, 25, 25, 24, 24, 23, 23, 23, 23, 23, 23, 22, 21, 20, 20, 20, 19, 19, 19, 19, 19, 18,
    18, 17, 16, 16, 15, 15, 15, 15, 15, 15, 14, 14, 13, 12, 12, 12, 12, 12, 11, 10, 10, 9, 9, 9,
    8, 7, 7, 7, 6, 6, 6, 6, 6, 6, 5, 4, 4, 4, 4, 4, 3, 2, 2, 2, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0]
theorem len7 : L7.length = (triSteps 12).length := by decide +kernel
set_option trustEvalAsAxioms true in
theorem ok7 : check 12 7 26 ((triSteps 12).zip L7) = true := by native_decide

def L10 : List Nat :=
  [23, 22, 22, 21, 21, 21, 21, 20, 19, 19, 19, 19, 19, 19, 18, 17, 17, 17, 16, 16, 16, 15, 15, 14,
    14, 13, 13, 13, 13, 12, 12, 12, 12, 12, 12, 11, 10, 10, 9, 8, 8, 8, 8, 8, 8, 7, 7, 7, 7, 7, 7,
    6, 5, 5, 5, 5, 5, 4, 4, 3, 3, 3, 3, 3, 2, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
theorem len10 : L10.length = (triSteps 12).length := by decide +kernel
set_option trustEvalAsAxioms true in
theorem ok10 : check 12 10 23 ((triSteps 12).zip L10) = true := by native_decide

def L13 : List Nat :=
  [20, 20, 19, 19, 18, 18, 18, 17, 17, 16, 16, 16, 16, 15, 15, 15, 14, 14, 14, 13, 13, 13, 13, 13,
    13, 12, 11, 11, 10, 9, 9, 9, 9, 9, 9, 9, 8, 8, 8, 8, 8, 8, 8, 7, 7, 6, 5, 5, 5, 5, 5, 5, 4, 4,
    4, 4, 4, 4, 3, 3, 2, 2, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
theorem len13 : L13.length = (triSteps 12).length := by decide +kernel
set_option trustEvalAsAxioms true in
theorem ok13 : check 12 13 20 ((triSteps 12).zip L13) = true := by native_decide

def L16 : List Nat :=
  [17, 17, 16, 16, 16, 15, 15, 15, 15, 15, 14, 14, 14, 14, 13, 13, 12, 12, 11, 10, 10, 10, 10, 10,
    10, 10, 9, 9, 9, 9, 9, 9, 9, 9, 9, 8, 8, 8, 7, 6, 6, 6, 6, 6, 5, 5, 5, 5, 5, 5, 5, 4, 4, 3, 3,
    3, 3, 3, 2, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
theorem len16 : L16.length = (triSteps 12).length := by decide +kernel
set_option trustEvalAsAxioms true in
theorem ok16 : check 12 16 17 ((triSteps 12).zip L16) = true := by native_decide

def L19 : List Nat :=
  [14, 14, 14, 14, 14, 14, 13, 13, 12, 11, 11, 11, 11, 11, 11, 11, 10, 10, 10, 10, 10, 10, 10, 10,
    10, 9, 9, 9, 9, 9, 9, 8, 7, 7, 7, 6, 6, 6, 6, 6, 6, 6, 6, 5, 5, 4, 4, 4, 4, 4, 4, 4, 3, 3, 2,
    2, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
theorem len19 : L19.length = (triSteps 12).length := by decide +kernel
set_option trustEvalAsAxioms true in
theorem ok19 : check 12 19 14 ((triSteps 12).zip L19) = true := by native_decide

def L22 : List Nat :=
  [11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 10, 10, 10, 10, 10, 10, 10, 10, 10,
    9, 8, 7, 7, 7, 7, 7, 7, 7, 7, 6, 6, 5, 5, 5, 5, 5, 5, 5, 5, 5, 4, 3, 3, 3, 3, 3, 3, 2, 2, 1,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
theorem len22 : L22.length = (triSteps 12).length := by decide +kernel
set_option trustEvalAsAxioms true in
theorem ok22 : check 12 22 11 ((triSteps 12).zip L22) = true := by native_decide

def L25 : List Nat :=
  [8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 7, 7, 6, 6, 6, 6, 6, 6,
    6, 6, 6, 6, 5, 5, 5, 5, 5, 5, 4, 4, 4, 4, 3, 2, 2, 2, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
theorem len25 : L25.length = (triSteps 12).length := by decide +kernel
set_option trustEvalAsAxioms true in
theorem ok25 : check 12 25 8 ((triSteps 12).zip L25) = true := by native_decide

def L28 : List Nat :=
  [5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5,
    5, 5, 5, 5, 5, 4, 4, 4, 4, 4, 4, 3, 3, 3, 2, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
theorem len28 : L28.length = (triSteps 12).length := by decide +kernel
set_option trustEvalAsAxioms true in
theorem ok28 : check 12 28 5 ((triSteps 12).zip L28) = true := by native_decide

def L31 : List Nat :=
  [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2,
    2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
theorem len31 : L31.length = (triSteps 12).length := by decide +kernel
set_option trustEvalAsAxioms true in
theorem ok31 : check 12 31 2 ((triSteps 12).zip L31) = true := by native_decide

end Integ.Tri12
