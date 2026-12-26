import Search
/-! Certified runs: board Sq9, piece sizes [1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27]. -/
namespace Integ.Sq9

def L1 : List Nat :=
  [40, 39, 39, 38, 38, 37, 37, 36, 36, 35, 35, 34, 34, 33, 33, 32, 32, 31, 31, 30, 30, 29, 29, 28,
    28, 27, 27, 26, 26, 25, 25, 24, 24, 23, 23, 22, 22, 21, 21, 20, 20, 19, 19, 18, 18, 17, 17,
    16, 16, 15, 15, 14, 14, 13, 13, 12, 12, 11, 11, 10, 10, 9, 9, 8, 8, 7, 7, 6, 6, 5, 5, 4, 4, 3,
    3, 2, 2, 1, 1, 0, 0]
theorem len1 : L1.length = (sqSteps 9).length := by decide +kernel
set_option trustEvalAsAxioms true in
theorem ok1 : check 9 1 40 ((sqSteps 9).zip L1) = true := by native_decide

def L3 : List Nat :=
  [26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 25, 25, 25, 24, 24,
    23, 23, 23, 22, 21, 21, 21, 20, 20, 19, 19, 18, 18, 17, 17, 16, 16, 16, 15, 15, 15, 14, 13,
    13, 12, 12, 12, 11, 11, 11, 10, 9, 9, 9, 8, 8, 7, 7, 6, 6, 5, 5, 4, 4, 3, 2, 2, 2, 2, 1, 1, 1,
    1, 0, 0, 0, 0]
theorem len3 : L3.length = (sqSteps 9).length := by decide +kernel
set_option trustEvalAsAxioms true in
theorem ok3 : check 9 3 26 ((sqSteps 9).zip L3) = true := by native_decide

def L5 : List Nat :=
  [24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 23, 23, 22, 22, 22, 21, 21, 21, 20, 20, 19, 19,
    18, 18, 18, 18, 17, 16, 16, 16, 15, 15, 15, 15, 14, 13, 13, 13, 13, 12, 12, 12, 11, 11, 11,
    11, 10, 10, 9, 9, 9, 9, 8, 7, 7, 7, 6, 5, 5, 4, 4, 4, 4, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 0, 0,
    0, 0, 0, 0]
theorem len5 : L5.length = (sqSteps 9).length := by decide +kernel
set_option trustEvalAsAxioms true in
theorem ok5 : check 9 5 24 ((sqSteps 9).zip L5) = true := by native_decide

def L7 : List Nat :=
  [22, 22, 22, 22, 22, 22, 22, 22, 22, 21, 20, 20, 20, 20, 19, 19, 19, 19, 18, 18, 17, 17, 17, 16,
    16, 16, 16, 15, 15, 14, 14, 14, 13, 13, 13, 12, 12, 12, 11, 11, 11, 11, 10, 10, 10, 9, 9, 9,
    8, 8, 8, 7, 7, 6, 6, 6, 5, 5, 5, 4, 4, 4, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0,
    0, 0]
theorem len7 : L7.length = (sqSteps 9).length := by decide +kernel
set_option trustEvalAsAxioms true in
theorem ok7 : check 9 7 22 ((sqSteps 9).zip L7) = true := by native_decide

def L9 : List Nat :=
  [20, 20, 20, 20, 20, 20, 19, 19, 19, 18, 18, 18, 17, 17, 17, 17, 17, 16, 16, 16, 15, 15, 14, 14,
    14, 14, 13, 13, 13, 13, 12, 12, 12, 11, 11, 11, 10, 10, 10, 10, 9, 9, 9, 9, 9, 8, 7, 7, 7, 7,
    6, 6, 6, 5, 5, 5, 4, 4, 3, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
theorem len9 : L9.length = (sqSteps 9).length := by decide +kernel
set_option trustEvalAsAxioms true in
theorem ok9 : check 9 9 20 ((sqSteps 9).zip L9) = true := by native_decide

def L11 : List Nat :=
  [18, 18, 18, 18, 18, 18, 18, 17, 17, 16, 16, 16, 15, 15, 15, 15, 15, 14, 14, 14, 14, 13, 13, 13,
    12, 12, 12, 12, 12, 12, 11, 11, 11, 11, 11, 11, 10, 9, 9, 8, 8, 8, 8, 7, 7, 7, 6, 6, 6, 6, 6,
    5, 5, 4, 4, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
theorem len11 : L11.length = (sqSteps 9).length := by decide +kernel
set_option trustEvalAsAxioms true in
theorem ok11 : check 9 11 18 ((sqSteps 9).zip L11) = true := by native_decide

def L13 : List Nat :=
  [16, 16, 16, 15, 15, 15, 15, 15, 15, 15, 15, 15, 14, 14, 14, 13, 13, 13, 13, 13, 13, 12, 12, 12,
    12, 12, 12, 11, 10, 10, 10, 10, 9, 9, 9, 9, 8, 8, 8, 8, 8, 7, 7, 7, 6, 6, 6, 5, 5, 4, 4, 3, 3,
    3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
theorem len13 : L13.length = (sqSteps 9).length := by decide +kernel
set_option trustEvalAsAxioms true in
theorem ok13 : check 9 13 16 ((sqSteps 9).zip L13) = true := by native_decide

def L15 : List Nat :=
  [14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 13, 13, 13, 13, 13, 13, 13, 12, 12, 12, 11, 11, 11,
    11, 10, 10, 9, 9, 9, 9, 9, 9, 8, 8, 8, 8, 7, 7, 7, 7, 6, 6, 6, 5, 5, 4, 4, 3, 3, 3, 3, 3, 3,
    3, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
theorem len15 : L15.length = (sqSteps 9).length := by decide +kernel
set_option trustEvalAsAxioms true in
theorem ok15 : check 9 15 14 ((sqSteps 9).zip L15) = true := by native_decide

def L17 : List Nat :=
  [12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 11, 10, 10, 10, 10, 10,
    10, 10, 10, 9, 9, 9, 9, 8, 8, 8, 8, 7, 7, 7, 6, 6, 5, 5, 4, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3,
    3, 3, 2, 2, 2, 2, 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
theorem len17 : L17.length = (sqSteps 9).length := by decide +kernel
set_option trustEvalAsAxioms true in
theorem ok17 : check 9 17 12 ((sqSteps 9).zip L17) = true := by native_decide

def L19 : List Nat :=
  [10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 9, 9, 9, 9,
    9, 9, 9, 8, 8, 8, 7, 7, 7, 7, 6, 6, 5, 5, 4, 4, 4, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 2,
    2, 2, 2, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
theorem len19 : L19.length = (sqSteps 9).length := by decide +kernel
set_option trustEvalAsAxioms true in
theorem ok19 : check 9 19 10 ((sqSteps 9).zip L19) = true := by native_decide

def L21 : List Nat :=
  [8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 7, 7, 7, 6,
    6, 5, 5, 5, 5, 5, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 1, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
theorem len21 : L21.length = (sqSteps 9).length := by decide +kernel
set_option trustEvalAsAxioms true in
theorem ok21 : check 9 21 8 ((sqSteps 9).zip L21) = true := by native_decide

def L23 : List Nat :=
  [6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 5, 5, 5,
    5, 5, 5, 5, 5, 5, 4, 4, 4, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 2, 2, 1, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
theorem len23 : L23.length = (sqSteps 9).length := by decide +kernel
set_option trustEvalAsAxioms true in
theorem ok23 : check 9 23 6 ((sqSteps 9).zip L23) = true := by native_decide

def L25 : List Nat :=
  [4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4,
    4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 2, 2, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
theorem len25 : L25.length = (sqSteps 9).length := by decide +kernel
set_option trustEvalAsAxioms true in
theorem ok25 : check 9 25 4 ((sqSteps 9).zip L25) = true := by native_decide

def L27 : List Nat :=
  [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2,
    2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
theorem len27 : L27.length = (sqSteps 9).length := by decide +kernel
set_option trustEvalAsAxioms true in
theorem ok27 : check 9 27 2 ((sqSteps 9).zip L27) = true := by native_decide

end Integ.Sq9
