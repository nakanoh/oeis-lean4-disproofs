/-
  OEIS A115026 — Formal Disproof of Harvey P. Dale's Conjecture (Jun 08 2022)
  ==========================================================================
  Sequence A115026:
    Limiting value of n under iteration of A101337(n), where A101337(n) is
    the sum of each base-10 digit of n raised to the power of the number of
    base-10 digits of n. When the trajectory enters a cycle, a(n) is the
    smallest value in the cycle.

  Conjecture (Harvey P. Dale, Jun 08 2022):
    "Conjecture: no term is greater than 370."

  Disproof:
    The conjecture is false. The smallest counterexample is n = 119:
      119 -> 1^3 + 1^3 + 9^3 = 731
      731 -> 7^3 + 3^3 + 1^3 = 371
      371 -> 3^3 + 7^3 + 1^3 = 371  (fixed point)
    Hence a(119) = 371 > 370.

    More generally, every base-10 narcissistic (Armstrong) number m > 370
    (e.g., 371, 407, 1634, ...) is a fixed point of A101337 and therefore
    satisfies a(m) = m > 370. Non-trivial cycles with much larger minima
    also occur, such as the 2-cycle {58618, 76438} reached from n = 177
    (giving a(177) = 58618).

  Standalone pure Lean 4 (zero Mathlib, zero sorry, zero native_decide).
-/

namespace OEIS_A115026

/-- Extract base-10 digits of `n` (least significant first), using structural
    fuel so kernel reduction is completely transparent. -/
def digitsAux : Nat → Nat → List Nat
  | 0, _ => []
  | fuel + 1, n =>
    if n < 10 then [n]
    else (n % 10) :: digitsAux fuel (n / 10)

/-- Base-10 digits of `n` (for `n ≥ 1`, accurate whenever `n < 10^20`). -/
def digits10 (n : Nat) : List Nat :=
  digitsAux (n + 1) n

/-- Number of base-10 digits of `n`. -/
def numDigits (n : Nat) : Nat :=
  (digits10 n).length

/-- OEIS A101337(n): sum of each base-10 digit of `n` raised to the power
    of the number of base-10 digits of `n`. -/
def A101337 (n : Nat) : Nat :=
  let ds := digits10 n
  let k := ds.length
  ds.foldl (fun acc d => acc + d ^ k) 0

/-- `k`-fold iteration of `A101337` starting at `n`. -/
def iterF : Nat → Nat → Nat
  | 0, n => n
  | k + 1, n => iterF k (A101337 n)

/-- Verify OEIS A115026 Example: 89 -> 145 -> 190 -> 730 -> 370 -> 370. -/
theorem example_89 :
    A101337 89 = 145 ∧
    A101337 145 = 190 ∧
    A101337 190 = 730 ∧
    A101337 730 = 370 ∧
    A101337 370 = 370 := by
  decide

/-- Verify the smallest counterexample trajectory: 119 -> 731 -> 371 -> 371. -/
theorem traj_119 :
    A101337 119 = 731 ∧
    A101337 731 = 371 ∧
    A101337 371 = 371 := by
  decide

/-- Verify fixed points 407 and 1634 (narcissistic numbers > 370). -/
theorem fixed_points_gt_370 :
    A101337 371 = 371 ∧
    A101337 407 = 407 ∧
    A101337 1634 = 1634 := by
  decide

/-- Verify the 2-cycle {58618, 76438} reached from n = 177 in 15 steps. -/
theorem cycle_177 :
    iterF 15 177 = 76438 ∧
    A101337 76438 = 58618 ∧
    A101337 58618 = 76438 := by
  decide

/-- Helper: if `x` is a fixed point of `A101337`, then `iterF m x = x` for all `m`. -/
theorem iterF_fixed {x : Nat} (hfix : A101337 x = x) : ∀ m, iterF m x = x
  | 0 => rfl
  | m + 1 => by
    simp only [iterF, hfix]
    exact iterF_fixed hfix m

/-- Helper: iteration composition `iterF (k + m) n = iterF m (iterF k n)`. -/
theorem iterF_add (k m n : Nat) : iterF (k + m) n = iterF m (iterF k n) := by
  induction k generalizing n with
  | zero =>
    simp [iterF]
  | succ k ih =>
    have h : k + 1 + m = (k + m) + 1 := Nat.succ_add k m
    rw [h]
    simp only [iterF]
    exact ih (A101337 n)

/-- A nonempty periodic orbit of `A101337` starting at `c` with period `p ≥ 1`:
    `iterF p c = c` and `c` is reached from `n` after `t` steps.
    The limiting value `L` of `n` (i.e. `A115026(n) = L`) is the minimum value
    attained along this periodic orbit:
    - `∃ j < p, iterF j c = L`, and
    - `∀ j < p, L ≤ iterF j c`. -/
def IsLimitingValue (n L : Nat) : Prop :=
  ∃ t c p : Nat,
    p ≥ 1 ∧
    iterF t n = c ∧
    iterF p c = c ∧
    (∃ j, j < p ∧ iterF j c = L) ∧
    (∀ j, j < p → L ≤ iterF j c)

/-- If `n` reaches a fixed point `x`, then `x` is a limiting value of `n`. -/
theorem isLimitingValue_of_fixed {n t x : Nat}
    (hreach : iterF t n = x) (hfix : A101337 x = x) :
    IsLimitingValue n x := by
  refine ⟨t, x, 1, Nat.le_refl 1, hreach, ?_, ⟨0, Nat.zero_lt_one, rfl⟩, ?_⟩
  · show iterF 0 (A101337 x) = x; exact hfix
  · intro j hj
    have hj0 : j = 0 := Nat.lt_one_iff.mp hj
    subst hj0
    exact Nat.le_refl x

/-- Uniqueness for fixed-point trajectories: if `n` reaches a fixed point `x`,
    then EVERY limiting value `L` of `n` equals `x`. -/
theorem isLimitingValue_unique_of_fixed {n t x L : Nat}
    (hreach : iterF t n = x) (hfix : A101337 x = x) (hL : IsLimitingValue n L) :
    L = x := by
  rcases hL with ⟨t', c, p, hp, hreach', hper, ⟨j, _, hjL⟩, _⟩
  -- For any m, iterF (t + m) n = x
  have h_after_t : ∀ m, iterF (t + m) n = x := by
    intro m
    rw [iterF_add, hreach]
    exact iterF_fixed hfix m
  -- Since p ≥ 1, choose k large enough that t' + k * p ≥ t
  have hkp_iter : ∀ k, iterF (k * p) c = c := by
    intro k
    induction k with
    | zero => rw [Nat.zero_mul]; rfl
    | succ k ih =>
      have hmul : (k + 1) * p = k * p + p := Nat.succ_mul k p
      rw [hmul, iterF_add, ih, hper]
  have hge : t ≤ t' + t * p := by
    have h1 : t ≤ t * p := Nat.le_mul_of_pos_right t hp
    exact Nat.le_trans h1 (Nat.le_add_left (t * p) t')
  have hsub : t + (t' + t * p - t) = t' + t * p := Nat.add_sub_of_le hge
  have hc_eq_x : c = x := by
    have h1 : iterF (t' + t * p) n = c := by
      rw [iterF_add, hreach', hkp_iter t]
    have h2 : iterF (t' + t * p) n = x := by
      rw [← hsub]
      exact h_after_t (t' + t * p - t)
    exact h1.symm.trans h2
  rw [← hjL, hc_eq_x]
  exact iterF_fixed hfix j

/-- Main counterexample: `A115026(119) = 371` (existence and uniqueness). -/
theorem A115026_119 : IsLimitingValue 119 371 :=
  isLimitingValue_of_fixed (t := 2) (by decide) (by decide)

theorem A115026_119_unique (L : Nat) (hL : IsLimitingValue 119 L) : L = 371 :=
  isLimitingValue_unique_of_fixed (t := 2) (by decide) (by decide) hL

/-- Formal disproof of Harvey P. Dale's conjecture on OEIS A115026:
    it is NOT true that every term a(n) (for n ≥ 1) satisfies a(n) ≤ 370. -/
theorem disproof_A115026_conjecture :
    ¬ (∀ n L, n ≥ 1 → IsLimitingValue n L → L ≤ 370) := by
  intro hconj
  have hle : 371 ≤ 370 := hconj 119 371 (by decide) A115026_119
  exact Nat.not_succ_le_self 370 hle

/-- Additional counterexamples: fixed points 371, 407, 1634, and the 2-cycle
    at n = 177 with minimum 58618. -/
theorem A115026_371 : IsLimitingValue 371 371 :=
  isLimitingValue_of_fixed (t := 0) rfl (by decide)

theorem A115026_407 : IsLimitingValue 407 407 :=
  isLimitingValue_of_fixed (t := 0) rfl (by decide)

theorem A115026_1634 : IsLimitingValue 1634 1634 :=
  isLimitingValue_of_fixed (t := 0) rfl (by decide)

theorem A115026_177 : IsLimitingValue 177 58618 := by
  refine ⟨15, 76438, 2, by decide, by decide, by decide, ⟨1, by decide, by decide⟩, ?_⟩
  intro j hj
  match j with
  | 0 => decide
  | 1 => decide
  | k + 2 => exact absurd hj (Nat.not_lt.mpr (Nat.le_add_left 2 k))

end OEIS_A115026

#print axioms OEIS_A115026.disproof_A115026_conjecture
#print axioms OEIS_A115026.A115026_119_unique
#print axioms OEIS_A115026.A115026_177
