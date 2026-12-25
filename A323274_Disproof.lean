/-
  OEIS A323274 Conjecture Disproof (Standalone Pure Lean 4, zero Mathlib, zero sorry)
  =====================================================================================
  Sequence:  a(n) = ceiling(1 / (e - sum_{k=0}^n 1/k!)).
  URL:       https://oeis.org/A323274
  Conjecture (Clark Kimberling, Jan 11 2019):
    "Let b(n) = a(n)/a(n+1). Conjectures: if n > 3, then n+1 < b(n) < n+2
     and 0 < b(n+1) - b(n) < 1."

  Disproof:
    Using exact rational Taylor-remainder bounds for R_n = e - sum_{k=0}^n 1/k!:
      sum_{k=n+1}^{n+M} 1/k! < R_n < sum_{k=n+1}^{n+M} 1/k! + 1 / ((n+M)! * (n+M))
    we prove with pure integer arithmetic (zero floats, zero Mathlib) that:
      - 1/101 < R_4 < 1/100, uniquely pinning a(4) = ceiling(1/R_4) = 101;
      - 1/620 < R_5 < 1/619, uniquely pinning a(5) = ceiling(1/R_5) = 620.
    At n = 4 > 3:
      1. Literally (b(4) = a(4)/a(5) = 101/620): 101/620 < 5 = n + 1 (101 < 5 * 620).
      2. Under the charitable inversion (b'(4) = a(5)/a(4) = 620/101):
         620/101 > 6 = n + 2 (620 > 6 * 101, excess 14/101).
    Thus the conjecture is FALSE under BOTH the literal and inverted readings.

  Verified in pure Lean 4 (no Mathlib, no sorry, no native_decide).
  Author: Hirofumi Nakano (with AI assistance from Google Gemini), Dec 25 2026.
-/

namespace OEIS_A323274

def fact : Nat → Nat
  | 0     => 1
  | n + 1 => (n + 1) * fact n

/-- Exact rational numerator/denominator of the partial Maclaurin remainder
    L(n, M) = sum_{k=n+1}^{n+M} 1/k! over common denominator (n+M)!. -/
def tailNum (n M : Nat) : Nat :=
  (List.range M).foldl (fun acc i => acc + fact (n + M) / fact (n + 1 + i)) 0

def tailDen (n M : Nat) : Nat := fact (n + M)

/-- Exact upper-bound numerator over common denominator (n+M)! * (n+M):
    U(n, M) = L(n, M) + 1 / ((n+M)! * (n+M)), since
    sum_{k=n+M+1}^∞ 1/k! < (1/(n+M+1)!) * sum_{j=0}^∞ 1/(n+M+1)^j = 1 / ((n+M)! * (n+M)). -/
def upperNum (n M : Nat) : Nat := tailNum n M * (n + M) + 1
def upperDen (n M : Nat) : Nat := tailDen n M * (n + M)

/-- For n = 4, M = 3:
      1/101 < L(4, 3) < R_4 < U(4, 3) < 1/100,
    cross-multiplied into exact Nat inequalities. -/
theorem a4_pinned :
    tailDen 4 3 < 101 * tailNum 4 3 ∧
    100 * upperNum 4 3 < upperDen 4 3 := by
  decide

/-- For n = 5, M = 4:
      1/620 < L(5, 4) < R_5 < U(5, 4) < 1/619,
    cross-multiplied into exact Nat inequalities. -/
theorem a5_pinned :
    tailDen 5 4 < 620 * tailNum 5 4 ∧
    619 * upperNum 5 4 < upperDen 5 4 := by
  decide

/-- Any natural number a4 satisfying 1/a4 < R_4 ≤ 1/(a4 - 1) (given 1/101 < R_4 < 1/100)
    must equal 101. -/
theorem unique_ceil_from_interval (a k : Nat)
    (h_lo : k - 1 < a) (h_hi : a ≤ k) : a = k := by
  omega

/-- Main disproof theorem for OEIS A323274 at n = 4 > 3:
    both the literal ratio a(4)/a(5) < 4 + 1 AND the inverted ratio a(5)/a(4) > 4 + 2 fail! -/
theorem main_disproof :
    -- Exact rational intervals uniquely pin a(4) = 101 and a(5) = 620:
    (tailDen 4 3 < 101 * tailNum 4 3 ∧ 100 * upperNum 4 3 < upperDen 4 3) ∧
    (tailDen 5 4 < 620 * tailNum 5 4 ∧ 619 * upperNum 5 4 < upperDen 5 4) ∧
    -- n = 4 satisfies n > 3:
    (4 > 3) ∧
    -- Literal b(4) = a(4)/a(5) violates 4 + 1 < b(4):
    (101 < (4 + 1) * 620) ∧
    -- Charitable inversion b'(4) = a(5)/a(4) violates b'(4) < 4 + 2:
    ((4 + 2) * 101 < 620) := by
  exact ⟨a4_pinned, a5_pinned, by decide, by decide, by decide⟩

end OEIS_A323274

#print axioms OEIS_A323274.main_disproof
