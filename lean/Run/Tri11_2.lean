import Search
/-! Certified runs: board Tri11, piece sizes [2, 5, 8, 11, 14, 17, 20, 23, 26]. -/
namespace Integ.Tri11

def L2 : List Nat :=
  [27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 26, 25, 25, 25, 24, 23, 22,
    22, 21, 21, 20, 20, 19, 19, 18, 17, 17, 16, 15, 15, 15, 14, 13, 13, 12, 11, 11, 11, 10, 9, 9,
    8, 8, 8, 7, 6, 5, 5, 4, 4, 3, 3, 3, 2, 1, 1, 0, 0, 0]
theorem len2 : L2.length = (triSteps 11).length := by decide +kernel
set_option trustEvalAsAxioms true in
theorem ok2 : check 11 2 27 ((triSteps 11).zip L2) = true := by native_decide

def L5 : List Nat :=
  [24, 24, 24, 24, 24, 24, 23, 22, 22, 22, 22, 21, 21, 20, 20, 19, 19, 18, 17, 17, 17, 17, 16, 16,
    16, 15, 14, 14, 14, 14, 13, 13, 12, 11, 11, 10, 10, 10, 10, 9, 9, 8, 8, 7, 6, 6, 6, 5, 5, 5,
    5, 4, 3, 3, 3, 3, 3, 2, 1, 1, 0, 0, 0, 0, 0, 0]
theorem len5 : L5.length = (triSteps 11).length := by decide +kernel
set_option trustEvalAsAxioms true in
theorem ok5 : check 11 5 24 ((triSteps 11).zip L5) = true := by native_decide

def L8 : List Nat :=
  [21, 21, 20, 20, 19, 19, 18, 18, 17, 17, 17, 17, 17, 16, 15, 15, 15, 14, 14, 14, 13, 13, 13, 12,
    12, 11, 11, 11, 11, 11, 10, 10, 9, 8, 7, 7, 7, 7, 7, 7, 6, 6, 6, 6, 5, 5, 4, 4, 4, 4, 4, 3, 3,
    2, 2, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]
theorem len8 : L8.length = (triSteps 11).length := by decide +kernel
set_option trustEvalAsAxioms true in
theorem ok8 : check 11 8 21 ((triSteps 11).zip L8) = true := by native_decide

def L11 : List Nat :=
  [18, 18, 17, 17, 16, 16, 15, 14, 14, 14, 14, 14, 14, 13, 13, 12, 12, 12, 11, 11, 11, 11, 10, 9,
    9, 8, 8, 8, 8, 8, 8, 8, 7, 7, 7, 7, 7, 6, 6, 5, 4, 4, 4, 4, 4, 4, 4, 3, 3, 3, 3, 2, 2, 1, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
theorem len11 : L11.length = (triSteps 11).length := by decide +kernel
set_option trustEvalAsAxioms true in
theorem ok11 : check 11 11 18 ((triSteps 11).zip L11) = true := by native_decide

def L14 : List Nat :=
  [15, 15, 15, 14, 14, 13, 13, 13, 12, 12, 12, 12, 11, 10, 10, 9, 9, 9, 9, 9, 9, 9, 9, 9, 8, 8, 8,
    8, 8, 8, 7, 6, 5, 5, 5, 5, 5, 5, 5, 5, 4, 4, 4, 4, 4, 3, 3, 3, 2, 1, 1, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0]
theorem len14 : L14.length = (triSteps 11).length := by decide +kernel
set_option trustEvalAsAxioms true in
theorem ok14 : check 11 14 15 ((triSteps 11).zip L14) = true := by native_decide

def L17 : List Nat :=
  [12, 12, 12, 11, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 9, 9, 9, 9, 9, 9, 9, 9, 8, 8, 7, 6, 6,
    6, 6, 6, 6, 6, 5, 5, 5, 5, 5, 5, 4, 4, 4, 3, 3, 3, 3, 2, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0]
theorem len17 : L17.length = (triSteps 11).length := by decide +kernel
set_option trustEvalAsAxioms true in
theorem ok17 : check 11 17 12 ((triSteps 11).zip L17) = true := by native_decide

def L20 : List Nat :=
  [9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 8, 7, 7, 7, 7, 7, 6, 6, 6, 6, 6, 6, 6, 5, 5,
    5, 4, 4, 4, 4, 4, 4, 3, 3, 3, 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0]
theorem len20 : L20.length = (triSteps 11).length := by decide +kernel
set_option trustEvalAsAxioms true in
theorem ok20 : check 11 20 9 ((triSteps 11).zip L20) = true := by native_decide

def L23 : List Nat :=
  [6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 5, 5, 5, 5, 5, 5, 5, 5,
    4, 4, 3, 3, 3, 3, 3, 2, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0]
theorem len23 : L23.length = (triSteps 11).length := by decide +kernel
set_option trustEvalAsAxioms true in
theorem ok23 : check 11 23 6 ((triSteps 11).zip L23) = true := by native_decide

def L26 : List Nat :=
  [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3,
    3, 3, 3, 2, 2, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0]
theorem len26 : L26.length = (triSteps 11).length := by decide +kernel
set_option trustEvalAsAxioms true in
theorem ok26 : check 11 26 3 ((triSteps 11).zip L26) = true := by native_decide

end Integ.Tri11
