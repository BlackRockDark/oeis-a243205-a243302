import Search
/-! Certified runs: board Tri11, piece sizes [1, 4, 7, 10, 13, 16, 19, 22, 25, 28]. -/
namespace Integ.Tri11

def L1 : List Nat :=
  [43, 42, 42, 41, 40, 40, 39, 38, 38, 37, 36, 36, 35, 34, 34, 33, 32, 32, 31, 30, 30, 29, 28, 28,
    27, 26, 26, 25, 24, 24, 23, 22, 22, 21, 20, 20, 19, 18, 18, 17, 16, 16, 15, 14, 14, 13, 12,
    12, 11, 10, 9, 9, 8, 8, 7, 6, 6, 5, 4, 3, 3, 2, 2, 1, 0, 0]
theorem len1 : L1.length = (triSteps 11).length := by decide +kernel
set_option trustEvalAsAxioms true in
theorem ok1 : check 11 1 44 ((triSteps 11).zip L1) = true := by native_decide

def L4 : List Nat :=
  [25, 25, 25, 25, 25, 25, 25, 25, 24, 24, 24, 24, 23, 22, 22, 21, 20, 20, 19, 19, 19, 19, 18, 17,
    17, 16, 15, 15, 15, 15, 15, 14, 13, 13, 12, 12, 12, 11, 11, 10, 9, 9, 8, 8, 8, 8, 7, 6, 5, 5,
    5, 5, 4, 4, 3, 3, 3, 2, 2, 2, 1, 0, 0, 0, 0, 0]
theorem len4 : L4.length = (triSteps 11).length := by decide +kernel
set_option trustEvalAsAxioms true in
theorem ok4 : check 11 4 25 ((triSteps 11).zip L4) = true := by native_decide

def L7 : List Nat :=
  [22, 22, 21, 20, 20, 20, 19, 19, 19, 19, 19, 18, 18, 17, 16, 16, 15, 15, 15, 15, 15, 15, 14, 14,
    13, 12, 12, 12, 12, 12, 11, 10, 10, 9, 9, 9, 8, 7, 7, 7, 6, 6, 6, 6, 6, 6, 5, 4, 4, 4, 4, 4,
    3, 2, 2, 2, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0]
theorem len7 : L7.length = (triSteps 11).length := by decide +kernel
set_option trustEvalAsAxioms true in
theorem ok7 : check 11 7 22 ((triSteps 11).zip L7) = true := by native_decide

def L10 : List Nat :=
  [19, 19, 18, 17, 17, 17, 16, 16, 16, 15, 15, 14, 14, 13, 13, 13, 13, 12, 12, 12, 12, 12, 12, 11,
    10, 10, 9, 8, 8, 8, 8, 8, 8, 7, 7, 7, 7, 7, 7, 6, 5, 5, 5, 5, 5, 4, 4, 3, 3, 3, 3, 3, 2, 2, 1,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
theorem len10 : L10.length = (triSteps 11).length := by decide +kernel
set_option trustEvalAsAxioms true in
theorem ok10 : check 11 10 19 ((triSteps 11).zip L10) = true := by native_decide

def L13 : List Nat :=
  [16, 15, 15, 15, 14, 14, 14, 13, 13, 13, 13, 13, 13, 12, 11, 11, 10, 9, 9, 9, 9, 9, 9, 9, 8, 8,
    8, 8, 8, 8, 8, 7, 7, 6, 5, 5, 5, 5, 5, 5, 4, 4, 4, 4, 4, 4, 3, 3, 2, 2, 2, 1, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0]
theorem len13 : L13.length = (triSteps 11).length := by decide +kernel
set_option trustEvalAsAxioms true in
theorem ok13 : check 11 13 16 ((triSteps 11).zip L13) = true := by native_decide

def L16 : List Nat :=
  [13, 13, 13, 13, 12, 12, 11, 10, 10, 10, 10, 10, 10, 10, 9, 9, 9, 9, 9, 9, 9, 9, 9, 8, 8, 8, 7,
    6, 6, 6, 6, 6, 5, 5, 5, 5, 5, 5, 5, 4, 4, 3, 3, 3, 3, 3, 2, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0]
theorem len16 : L16.length = (triSteps 11).length := by decide +kernel
set_option trustEvalAsAxioms true in
theorem ok16 : check 11 16 13 ((triSteps 11).zip L16) = true := by native_decide

def L19 : List Nat :=
  [10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 9, 9, 9, 9, 9, 9, 8, 7, 7, 7, 6, 6, 6, 6,
    6, 6, 6, 6, 5, 5, 4, 4, 4, 4, 4, 4, 4, 3, 3, 2, 2, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0]
theorem len19 : L19.length = (triSteps 11).length := by decide +kernel
set_option trustEvalAsAxioms true in
theorem ok19 : check 11 19 10 ((triSteps 11).zip L19) = true := by native_decide

def L22 : List Nat :=
  [7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 6, 6, 5, 5, 5, 5, 5, 5, 5, 5,
    5, 4, 3, 3, 3, 3, 3, 3, 2, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0]
theorem len22 : L22.length = (triSteps 11).length := by decide +kernel
set_option trustEvalAsAxioms true in
theorem ok22 : check 11 22 7 ((triSteps 11).zip L22) = true := by native_decide

def L25 : List Nat :=
  [4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4,
    4, 4, 3, 2, 2, 2, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0]
theorem len25 : L25.length = (triSteps 11).length := by decide +kernel
set_option trustEvalAsAxioms true in
theorem ok25 : check 11 25 4 ((triSteps 11).zip L25) = true := by native_decide

def L28 : List Nat :=
  [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0]
theorem len28 : L28.length = (triSteps 11).length := by decide +kernel
set_option trustEvalAsAxioms true in
theorem ok28 : check 11 28 1 ((triSteps 11).zip L28) = true := by native_decide

end Integ.Tri11
