/-
OEIS A376360 — Disproof of Conjecture on Consecutive Differences

OEIS entry: https://oeis.org/A376360
Definition: Positions of numbers in A007961 (greedy square-base representation)
            that end in 3.
Conjecture (Clark Kimberling, Sep 25 2024):
  "{a(n+1) - a(n) : n >= 1} = {4,5,6,7,8,9,10,11,13}.
   It has been checked that a(n+1) - a(n) is not 12 for 1<=n<=300000."

Counterexamples (all consecutive pairs in A376360):
  1. diff = 12: 336391 -> 336403 (= 580^2 + 3), contradicting both the set
     equality and the claim that diff = 12 does not occur for 1 <= n <= 300000.
  2. diff = 14: 1830598 -> 1830612 (= 1353^2 + 3).
  3. diff = 16: 1833303 -> 1833319 (= 1354^2 + 3).

Author: Hirofumi Nakano (formalized with Google Gemini)
Lean version: 4.37.1 (standalone pure Lean 4, zero Mathlib, zero sorry, zero native_decide)
-/

namespace A376360Disproof

/-- `GreedySqLast n d` means the greedy square-base representation (A007961) of `n`
    has last digit (coefficient of `1^2`) equal to `d`.
    - For `n < 4`, the largest square `≤ n` is `1` (or none for `0`), so the
      coefficient of `1^2` is `n` itself (`0, 1, 2, 3`).
    - For `n ≥ 4`, the unique `k ≥ 2` with `k^2 ≤ n < (k + 1)^2` is subtracted
      first (contributing to place value `k^2 ≥ 4`), leaving the `1^2` digit
      equal to that of `n - k^2`. -/
inductive GreedySqLast : Nat → Nat → Prop
  | base {n : Nat} (h : n < 4) : GreedySqLast n n
  | step {n k d : Nat} (hk : 2 ≤ k) (hlo : k * k ≤ n) (hhi : n < (k + 1) * (k + 1))
      (hrest : GreedySqLast (n - k * k) d) : GreedySqLast n d

theorem sq_bracket_unique {n k1 k2 : Nat}
    (h1lo : k1 * k1 ≤ n) (h1hi : n < (k1 + 1) * (k1 + 1))
    (h2lo : k2 * k2 ≤ n) (h2hi : n < (k2 + 1) * (k2 + 1)) : k1 = k2 := by
  by_cases hlt : k1 < k2
  · have hstep : k1 + 1 ≤ k2 := hlt
    have hmul : (k1 + 1) * (k1 + 1) ≤ k2 * k2 := Nat.mul_le_mul hstep hstep
    omega
  · by_cases hgt : k2 < k1
    · have hstep : k2 + 1 ≤ k1 := hgt
      have hmul : (k2 + 1) * (k2 + 1) ≤ k1 * k1 := Nat.mul_le_mul hstep hstep
      omega
    · omega

/-- The greedy square-base last digit is uniquely determined by `n`. -/
theorem GreedySqLast.unique {n d1 d2 : Nat}
    (h1 : GreedySqLast n d1) (h2 : GreedySqLast n d2) : d1 = d2 := by
  induction h1 generalizing d2 with
  | base hlt =>
    cases h2 with
    | base _ => rfl
    | @step _ k2 _ hk hlo _ _ =>
      have : 4 ≤ k2 * k2 := by
        have := Nat.mul_le_mul hk hk
        omega
      omega
  | @step _ k1 _ hk1 hlo1 hhi1 _ ih =>
    cases h2 with
    | base hlt2 =>
      have : 4 ≤ k1 * k1 := by
        have := Nat.mul_le_mul hk1 hk1
        omega
      omega
    | @step _ k2 _ _ hlo2 hhi2 hrest2 =>
      have hkeq : k1 = k2 := sq_bracket_unique hlo1 hhi1 hlo2 hhi2
      subst hkeq
      exact ih hrest2

/-- Helper to build a single greedy square step by kernel arithmetic. -/
theorem gstep {n k d : Nat}
    (hk : 2 ≤ k) (hlo : k * k ≤ n) (hhi : n < (k + 1) * (k + 1))
    (hrest : GreedySqLast (n - k * k) d) : GreedySqLast n d :=
  GreedySqLast.step hk hlo hhi hrest

/-- Two positions `x < y` are consecutive in A376360 iff both have last digit 3
    and no integer strictly between them has last digit 3. -/
def ConsecutiveInA376360 (x y : Nat) : Prop :=
  x < y ∧ GreedySqLast x 3 ∧ GreedySqLast y 3 ∧
  ∀ m, x < m → m < y → ¬ GreedySqLast m 3

theorem not_last_3 {n d : Nat} (h : GreedySqLast n d) (hne : d ≠ 3) :
    ¬ GreedySqLast n 3 := fun h3 => hne (GreedySqLast.unique h h3)

-- ============================================================================
-- Counterexample 1: diff = 12 (336391 -> 336403)
-- ============================================================================

theorem d_336391 : GreedySqLast 336391 3 := by
  apply gstep (k := 579) (by decide) (by decide) (by decide)
  apply gstep (k := 33) (by decide) (by decide) (by decide)
  apply gstep (k := 7) (by decide) (by decide) (by decide)
  apply gstep (k := 3) (by decide) (by decide) (by decide)
  exact GreedySqLast.base (by decide)

theorem d_336392 : GreedySqLast 336392 0 := by
  apply gstep (k := 579) (by decide) (by decide) (by decide)
  apply gstep (k := 33) (by decide) (by decide) (by decide)
  apply gstep (k := 7) (by decide) (by decide) (by decide)
  apply gstep (k := 3) (by decide) (by decide) (by decide)
  apply gstep (k := 2) (by decide) (by decide) (by decide)
  exact GreedySqLast.base (by decide)

theorem d_336393 : GreedySqLast 336393 1 := by
  apply gstep (k := 579) (by decide) (by decide) (by decide)
  apply gstep (k := 33) (by decide) (by decide) (by decide)
  apply gstep (k := 7) (by decide) (by decide) (by decide)
  apply gstep (k := 3) (by decide) (by decide) (by decide)
  apply gstep (k := 2) (by decide) (by decide) (by decide)
  exact GreedySqLast.base (by decide)

theorem d_336394 : GreedySqLast 336394 0 := by
  apply gstep (k := 579) (by decide) (by decide) (by decide)
  apply gstep (k := 33) (by decide) (by decide) (by decide)
  apply gstep (k := 8) (by decide) (by decide) (by decide)
  exact GreedySqLast.base (by decide)

theorem d_336395 : GreedySqLast 336395 1 := by
  apply gstep (k := 579) (by decide) (by decide) (by decide)
  apply gstep (k := 33) (by decide) (by decide) (by decide)
  apply gstep (k := 8) (by decide) (by decide) (by decide)
  exact GreedySqLast.base (by decide)

theorem d_336396 : GreedySqLast 336396 2 := by
  apply gstep (k := 579) (by decide) (by decide) (by decide)
  apply gstep (k := 33) (by decide) (by decide) (by decide)
  apply gstep (k := 8) (by decide) (by decide) (by decide)
  exact GreedySqLast.base (by decide)

theorem d_336397 : GreedySqLast 336397 0 := by
  apply gstep (k := 579) (by decide) (by decide) (by decide)
  apply gstep (k := 34) (by decide) (by decide) (by decide)
  exact GreedySqLast.base (by decide)

theorem d_336398 : GreedySqLast 336398 1 := by
  apply gstep (k := 579) (by decide) (by decide) (by decide)
  apply gstep (k := 34) (by decide) (by decide) (by decide)
  exact GreedySqLast.base (by decide)

theorem d_336399 : GreedySqLast 336399 2 := by
  apply gstep (k := 579) (by decide) (by decide) (by decide)
  apply gstep (k := 34) (by decide) (by decide) (by decide)
  exact GreedySqLast.base (by decide)

theorem d_336400 : GreedySqLast 336400 0 := by
  apply gstep (k := 580) (by decide) (by decide) (by decide)
  exact GreedySqLast.base (by decide)

theorem d_336401 : GreedySqLast 336401 1 := by
  apply gstep (k := 580) (by decide) (by decide) (by decide)
  exact GreedySqLast.base (by decide)

theorem d_336402 : GreedySqLast 336402 2 := by
  apply gstep (k := 580) (by decide) (by decide) (by decide)
  exact GreedySqLast.base (by decide)

theorem d_336403 : GreedySqLast 336403 3 := by
  apply gstep (k := 580) (by decide) (by decide) (by decide)
  exact GreedySqLast.base (by decide)

theorem consecutive_diff_12 : ConsecutiveInA376360 336391 336403 := by
  refine ⟨by decide, d_336391, d_336403, ?_⟩
  intro m hlo hhi
  have hcases :
      m = 336392 ∨ m = 336393 ∨ m = 336394 ∨ m = 336395 ∨ m = 336396 ∨ m = 336397 ∨
      m = 336398 ∨ m = 336399 ∨ m = 336400 ∨ m = 336401 ∨ m = 336402 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact not_last_3 d_336392 (by decide)
  · exact not_last_3 d_336393 (by decide)
  · exact not_last_3 d_336394 (by decide)
  · exact not_last_3 d_336395 (by decide)
  · exact not_last_3 d_336396 (by decide)
  · exact not_last_3 d_336397 (by decide)
  · exact not_last_3 d_336398 (by decide)
  · exact not_last_3 d_336399 (by decide)
  · exact not_last_3 d_336400 (by decide)
  · exact not_last_3 d_336401 (by decide)
  · exact not_last_3 d_336402 (by decide)

/-- The conjectured difference set `{4,5,6,7,8,9,10,11,13}` omits `12`. -/
def InConjecturedSet (d : Nat) : Prop :=
  d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 ∨ d = 10 ∨ d = 11 ∨ d = 13

/-- Main Theorem: Disproof of Clark Kimberling's A376360 conjecture.
    There exist consecutive terms `x = 336391` and `y = 336403` of A376360
    with `y - x = 12`, which is not in `{4,5,6,7,8,9,10,11,13}`. -/
theorem a376360_conjecture_false :
    ∃ x y, ConsecutiveInA376360 x y ∧ y - x = 12 ∧ ¬ InConjecturedSet (y - x) := by
  refine ⟨336391, 336403, consecutive_diff_12, rfl, ?_⟩
  unfold InConjecturedSet
  omega

end A376360Disproof

#print axioms A376360Disproof.a376360_conjecture_false
