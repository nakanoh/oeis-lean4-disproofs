/-
  OEIS A225663 Conjecture Disproof (Standalone Pure Lean 4, zero Mathlib, zero sorry)
  =====================================================================================
  Sequence:  Number of nonrepeating vectors in Clark Kimberling's counting procedure
             starting with the digits of (n base 5).
  URL:       https://oeis.org/A225663
  Conjecture (Clark Kimberling, May 12 2013):
    "Conjecture: if a(n) > 8, then a(n) is odd."

  Disproof:
    At n = 1976724 (base-5 digits [1, 0, 0, 1, 2, 2, 3, 3, 4, 4]), the orbit has 10
    nonrepeating vectors before entering the 6-cycle at H(10) = [1, 1, 1] = H(16).
    Thus a(1976724) = 10 > 8, yet 10 is even.

  Verified in pure Lean 4 (no Mathlib, no sorry, no native_decide).
  Author: Hirofumi Nakano (with AI assistance from Google Gemini), Dec 25 2026.
-/

namespace OEIS_A225663

def digitsBaseAux (b : Nat) : Nat → Nat → List Nat → List Nat
  | 0, _, acc => acc
  | fuel + 1, n, acc =>
    if n < b then n :: acc
    else digitsBaseAux b fuel (n / b) ((n % b) :: acc)

def digitsBase5 (n : Nat) : List Nat :=
  digitsBaseAux 5 20 n []

def listMax : List Nat → Nat
  | [] => 0
  | x :: xs => max x (listMax xs)

def countOcc (k : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => (if x == k then 1 else 0) + countOcc k xs

def countStep (s : List Nat) : List Nat :=
  let m := listMax s
  (List.range (m + 1)).map (fun k => countOcc k s)

def iterStep : Nat → List Nat → List Nat
  | 0, s => s
  | t + 1, s => iterStep t (countStep s)

def findIdx? [BEq α] (x : α) : List α → Option Nat
  | [] => none
  | y :: ys =>
    if x == y then some 0
    else (findIdx? x ys).map (· + 1)

def preperiodAux : Nat → List Nat → List (List Nat) → Nat
  | 0, _, _ => 0
  | fuel + 1, cur, seen =>
    match findIdx? cur seen with
    | some idx => idx
    | none => preperiodAux fuel (countStep cur) (seen ++ [cur])

def a (n : Nat) : Nat :=
  preperiodAux 30 (digitsBase5 n) []

/-- Verify first 16 terms match OEIS A225663 DATA (offset 0). -/
theorem data_check :
    [a 0, a 1, a 2, a 3, a 4, a 5, a 6, a 7, a 8, a 9, a 10, a 11, a 12, a 13, a 14, a 15] =
    [6, 5, 3, 4, 6, 4, 3, 0, 2, 4, 2, 1, 0, 2, 4, 1] := by
  rfl

/-- Base-5 representation of 1976724 is [1, 0, 0, 1, 2, 2, 3, 3, 4, 4]. -/
theorem digits_1976724 : digitsBase5 1976724 = [1, 0, 0, 1, 2, 2, 3, 3, 4, 4] := by
  rfl

/-- Exact cycle closure: H(10) = H(16) = [1, 1, 1]. -/
theorem orbit_closure :
    iterStep 10 (digitsBase5 1976724) = [1, 1, 1] ∧
    iterStep 16 (digitsBase5 1976724) = [1, 1, 1] := by
  decide

/-- Main disproof theorem for OEIS A225663. -/
theorem main_disproof : a 1976724 = 10 ∧ a 1976724 > 8 ∧ a 1976724 % 2 = 0 := by
  decide

end OEIS_A225663

#print axioms OEIS_A225663.main_disproof
