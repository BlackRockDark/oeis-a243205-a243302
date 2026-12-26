import Search
/-! Certified runs: board Sq9, piece sizes [2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28]. -/
namespace Integ.Sq9

def L2 : List Nat :=
  [27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27,
    27, 26, 26, 25, 25, 24, 24, 23, 22, 22, 21, 21, 20, 20, 20, 19, 19, 18, 18, 17, 17, 17, 16,
    16, 15, 14, 13, 13, 12, 12, 11, 11, 11, 10, 10, 10, 9, 9, 8, 8, 7, 7, 6, 5, 4, 4, 3, 3, 2, 2,
    2, 1, 1, 1, 0, 0, 0]
theorem len2 : L2.length = (sqSteps 9).length := by decide +kernel
set_option trustEvalAsAxioms true in
theorem ok2 : check 9 2 27 ((sqSteps 9).zip L2) = true := by native_decide

def L4 : List Nat :=
  [25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 24, 24, 24, 23, 23, 22, 22, 21, 21, 21,
    21, 20, 20, 19, 19, 18, 18, 18, 17, 17, 17, 16, 16, 15, 15, 14, 14, 13, 13, 13, 13, 12, 12,
    11, 11, 10, 10, 9, 9, 9, 8, 8, 8, 7, 7, 7, 6, 6, 6, 5, 4, 4, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 0,
    0, 0, 0, 0]
theorem len4 : L4.length = (sqSteps 9).length := by decide +kernel
set_option trustEvalAsAxioms true in
theorem ok4 : check 9 4 25 ((sqSteps 9).zip L4) = true := by native_decide

def L6 : List Nat :=
  [23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 22, 22, 21, 21, 20, 20, 19, 19, 19, 19, 18, 18, 18, 17,
    17, 17, 17, 16, 16, 16, 15, 15, 14, 14, 14, 14, 13, 13, 13, 13, 12, 11, 11, 11, 11, 10, 10, 9,
    9, 9, 8, 8, 8, 7, 7, 6, 6, 5, 5, 4, 4, 4, 4, 4, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0,
    0, 0]
theorem len6 : L6.length = (sqSteps 9).length := by decide +kernel
set_option trustEvalAsAxioms true in
theorem ok6 : check 9 6 23 ((sqSteps 9).zip L6) = true := by native_decide

def L8 : List Nat :=
  [21, 21, 21, 21, 21, 21, 20, 20, 20, 19, 19, 19, 19, 18, 18, 17, 17, 17, 17, 16, 16, 16, 16, 15,
    15, 15, 14, 14, 14, 13, 13, 13, 12, 12, 12, 12, 11, 11, 11, 10, 10, 10, 10, 9, 9, 9, 8, 8, 8,
    7, 6, 6, 6, 6, 6, 5, 5, 5, 5, 4, 4, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0,
    0]
theorem len8 : L8.length = (sqSteps 9).length := by decide +kernel
set_option trustEvalAsAxioms true in
theorem ok8 : check 9 8 21 ((sqSteps 9).zip L8) = true := by native_decide

def L10 : List Nat :=
  [19, 19, 19, 19, 18, 18, 18, 18, 18, 18, 17, 17, 17, 16, 16, 15, 15, 15, 15, 15, 14, 14, 13, 13,
    13, 13, 13, 13, 12, 12, 11, 11, 11, 11, 11, 11, 10, 10, 10, 9, 9, 9, 8, 8, 7, 7, 6, 6, 6, 6,
    6, 6, 5, 5, 5, 4, 4, 3, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
theorem len10 : L10.length = (sqSteps 9).length := by decide +kernel
set_option trustEvalAsAxioms true in
theorem ok10 : check 9 10 19 ((sqSteps 9).zip L10) = true := by native_decide

def L12 : List Nat :=
  [17, 17, 17, 17, 16, 16, 16, 16, 16, 16, 16, 15, 15, 14, 14, 14, 14, 14, 14, 13, 13, 12, 12, 12,
    12, 12, 12, 12, 12, 11, 11, 10, 10, 10, 10, 9, 9, 8, 8, 8, 8, 8, 7, 7, 7, 7, 6, 5, 5, 5, 5, 4,
    4, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
theorem len12 : L12.length = (sqSteps 9).length := by decide +kernel
set_option trustEvalAsAxioms true in
theorem ok12 : check 9 12 17 ((sqSteps 9).zip L12) = true := by native_decide

def L14 : List Nat :=
  [15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 14, 14, 13, 13, 13, 13, 13, 13, 13, 13, 12, 12, 11, 11,
    11, 11, 11, 10, 10, 9, 9, 9, 9, 9, 9, 8, 8, 7, 7, 7, 7, 7, 6, 6, 6, 6, 5, 5, 4, 3, 3, 3, 3, 3,
    3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
theorem len14 : L14.length = (sqSteps 9).length := by decide +kernel
set_option trustEvalAsAxioms true in
theorem ok14 : check 9 14 15 ((sqSteps 9).zip L14) = true := by native_decide

def L16 : List Nat :=
  [13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 12, 12, 12, 12, 12, 12, 11, 11, 11, 10, 10,
    10, 10, 10, 9, 9, 9, 9, 8, 8, 8, 8, 8, 8, 7, 6, 6, 6, 6, 5, 5, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3,
    3, 3, 2, 2, 2, 2, 2, 2, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
theorem len16 : L16.length = (sqSteps 9).length := by decide +kernel
set_option trustEvalAsAxioms true in
theorem ok16 : check 9 16 13 ((sqSteps 9).zip L16) = true := by native_decide

def L18 : List Nat :=
  [11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 10, 10, 10, 10, 10, 10,
    10, 10, 9, 9, 8, 8, 8, 8, 8, 7, 7, 7, 7, 6, 5, 5, 4, 4, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3,
    2, 2, 2, 2, 2, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
theorem len18 : L18.length = (sqSteps 9).length := by decide +kernel
set_option trustEvalAsAxioms true in
theorem ok18 : check 9 18 11 ((sqSteps 9).zip L18) = true := by native_decide

def L20 : List Nat :=
  [9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 8, 7, 7, 7,
    7, 6, 6, 5, 5, 5, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 1, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
theorem len20 : L20.length = (sqSteps 9).length := by decide +kernel
set_option trustEvalAsAxioms true in
theorem ok20 : check 9 20 9 ((sqSteps 9).zip L20) = true := by native_decide

def L22 : List Nat :=
  [7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 6, 6, 5,
    5, 5, 5, 5, 5, 5, 4, 4, 4, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 2, 2, 2, 1, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
theorem len22 : L22.length = (sqSteps 9).length := by decide +kernel
set_option trustEvalAsAxioms true in
theorem ok22 : check 9 22 7 ((sqSteps 9).zip L22) = true := by native_decide

def L24 : List Nat :=
  [5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5,
    5, 5, 5, 5, 5, 5, 4, 4, 4, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 2, 2, 2, 2, 1, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
theorem len24 : L24.length = (sqSteps 9).length := by decide +kernel
set_option trustEvalAsAxioms true in
theorem ok24 : check 9 24 5 ((sqSteps 9).zip L24) = true := by native_decide

def L26 : List Nat :=
  [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3,
    3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
theorem len26 : L26.length = (sqSteps 9).length := by decide +kernel
set_option trustEvalAsAxioms true in
theorem ok26 : check 9 26 3 ((sqSteps 9).zip L26) = true := by native_decide

def L28 : List Nat :=
  [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
theorem len28 : L28.length = (sqSteps 9).length := by decide +kernel
set_option trustEvalAsAxioms true in
theorem ok28 : check 9 28 1 ((sqSteps 9).zip L28) = true := by native_decide

end Integ.Sq9
