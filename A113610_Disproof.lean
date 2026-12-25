/-
  OEIS A113610 Conjecture Disproof (Standalone Pure Lean 4, zero Mathlib, zero sorry)
  =====================================================================================
  Sequence:  Sum of digits of all composite numbers between prime(n) and prime(n+1).
  URL:       https://oeis.org/A113610
  Conjecture (Amarnath Murthy, Nov 09 2005):
    "Conjecture: For n > 9 if a(n) > a(n+1) < a(n+2) then prime(n) and prime(n+1)
     form a twin prime pair."

  Disproof:
    At n = 21 > 9:
      prime(21) = 73, prime(22) = 79, prime(23) = 83, prime(24) = 89.
      a(21) = 65 (composites 74..78), a(22) = 27 (composites 80..82), a(23) = 70 (composites 84..88).
    Thus a(21) > a(22) < a(23), yet prime(22) - prime(21) = 6 ≠ 2
    (and even prime(23) - prime(22) = 4 ≠ 2, ruling out any off-by-one reading).

  Verified in pure Lean 4 (no Mathlib, no sorry, no native_decide).
  Author: Hirofumi Nakano (with AI assistance from Google Gemini), Dec 25 2026.
-/

namespace OEIS_A113610

/-- Trial-division primality test. -/
def hasDivisorFrom (n d : Nat) : Nat → Bool
  | 0 => false
  | fuel + 1 =>
    if d * d > n then false
    else if n % d == 0 then true
    else hasDivisorFrom n (d + 1) fuel

def isPrime (n : Nat) : Bool :=
  if n < 2 then false else !hasDivisorFrom n 2 n

/-- List of all primes up to N in increasing order. -/
def primesUpTo (N : Nat) : List Nat :=
  (List.range (N + 1)).filter isPrime

/-- 1-indexed n-th prime among primes up to 100. -/
def nthPrime (n : Nat) : Nat :=
  (primesUpTo 100).getD (n - 1) 0

/-- Base-10 digit sum. -/
def digitSumAux : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, n =>
    if n == 0 then 0 else (n % 10) + digitSumAux fuel (n / 10)

def digitSum (n : Nat) : Nat := digitSumAux (n + 1) n

/-- Sum of digits of all integers strictly between p and q. -/
def sumDigitsBetween (p q : Nat) : Nat :=
  ((List.range q).filter (fun k => p < k)).foldl (fun acc k => acc + digitSum k) 0

/-- OEIS A113610(n) for n ≤ 24 (1-indexed). -/
def a (n : Nat) : Nat :=
  sumDigitsBetween (nthPrime n) (nthPrime (n + 1))

/-- Verify first 10 terms match OEIS A113610 DATA: 0,4,6,18,3,18,9,9,40,3. -/
theorem data_check :
    [a 1, a 2, a 3, a 4, a 5, a 6, a 7, a 8, a 9, a 10] =
    [0, 4, 6, 18, 3, 18, 9, 9, 40, 3] := by
  rfl

/-- Exact prime values around n = 21. -/
theorem primes_around_21 :
    nthPrime 21 = 73 ∧ nthPrime 22 = 79 ∧ nthPrime 23 = 83 ∧ nthPrime 24 = 89 := by
  decide

/-- Exact A113610 values at n = 21, 22, 23. -/
theorem a_around_21 :
    a 21 = 65 ∧ a 22 = 27 ∧ a 23 = 70 := by
  decide

/-- Main disproof theorem for OEIS A113610. -/
theorem main_disproof :
    21 > 9 ∧
    a 21 > a 22 ∧
    a 22 < a 23 ∧
    nthPrime 22 - nthPrime 21 ≠ 2 ∧
    nthPrime 23 - nthPrime 22 ≠ 2 := by
  decide

end OEIS_A113610

#print axioms OEIS_A113610.main_disproof
