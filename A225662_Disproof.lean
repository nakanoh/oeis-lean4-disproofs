/-
  OEIS A225662 Conjecture Disproof (Standalone Pure Lean 4, zero Mathlib, zero sorry)
  =====================================================================================
  Sequence:  Number of nonrepeating vectors in Clark Kimberling's counting procedure
             starting with the digits of (n base 4).
  URL:       https://oeis.org/A225662
  Conjecture (Clark Kimberling, May 12 2013):
    "Conjecture: if a(n) > 6, then a(n) is odd."

  Disproof:
    At n = 16815 (base-4 digits [1, 0, 0, 1, 2, 2, 3, 3]), the orbit has 8 nonrepeating
    vectors before entering the 6-cycle at H(8) = [1, 1, 1] = H(14).
    Thus a(16815) = 8 > 6, yet 8 is even.

  Verified in pure Lean 4 (no Mathlib, no sorry, no native_decide).
  Author: Hirofumi Nakano (with AI assistance from Google Gemini), Dec 25 2026.
-/

namespace OEIS_A225662

def digitsBaseAux (b : Nat) : Nat → Nat → List Nat → List Nat
  | 0, _, acc => acc
  | fuel + 1, n, acc =>
    if n < b then n :: acc
    else digitsBaseAux b fuel (n / b) ((n % b) :: acc)

def digitsBase (b n : Nat) : List Nat :=
  digitsBaseAux b (n + 1) n []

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
  preperiodAux 30 (digitsBase 4 n) []

/-- Verify first 16 terms match OEIS A225662 DATA (offset 0). -/
theorem data_check :
    [a 0, a 1, a 2, a 3, a 4, a 5, a 6, a 7, a 8, a 9, a 10, a 11, a 12, a 13, a 14, a 15] =
    [6, 5, 3, 4, 4, 3, 0, 2, 2, 1, 0, 2, 1, 2, 2, 6] := by
  rfl

/-- Base-4 representation of 16815 is [1, 0, 0, 1, 2, 2, 3, 3]. -/
theorem digits_16815 : digitsBase 4 16815 = [1, 0, 0, 1, 2, 2, 3, 3] := by
  rfl

/-- Exact cycle closure: H(8) = H(14) = [1, 1, 1]. -/
theorem orbit_closure :
    iterStep 8 (digitsBase 4 16815) = [1, 1, 1] ∧
    iterStep 14 (digitsBase 4 16815) = [1, 1, 1] := by
  decide

/-- Main disproof theorem for OEIS A225662. -/
theorem main_disproof : a 16815 = 8 ∧ a 16815 > 6 ∧ a 16815 % 2 = 0 := by
  decide

end OEIS_A225662

#print axioms OEIS_A225662.main_disproof
