/-
OEIS A376359 — Disproof of Conjecture on Consecutive Differences

OEIS entry: https://oeis.org/A376359
Definition: Positions of numbers in A007961 (greedy square-base representation)
            that end in 2.
Conjecture (Clark Kimberling, Sep 25 2024):
  "{a(n+1) - a(n) : n >= 1} = {3,4,5,6,7,8,9,10}."

Counterexample (consecutive terms in A376359):
  x = 274332960 (= 16562^2 + 181^2 + 18^2 + 5^2 + 2^2 + 2)
  y = 274332971 (= 16563^2 + 2)
  Gap: y - x = 11 ∉ {3,4,5,6,7,8,9,10}.

Author: Hirofumi Nakano (formalized with Google Gemini)
Lean version: 4.37.1 (standalone pure Lean 4, zero Mathlib, zero sorry, zero native_decide)
-/

namespace A376359Disproof

/-- `GreedySqLast n d` holds iff the greedy square-base representation (A007961)
    of `n` has last digit (coefficient of `1^2`) equal to `d`. -/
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

theorem gstep {n k d : Nat}
    (hk : 2 ≤ k) (hlo : k * k ≤ n) (hhi : n < (k + 1) * (k + 1))
    (hrest : GreedySqLast (n - k * k) d) : GreedySqLast n d :=
  GreedySqLast.step hk hlo hhi hrest

def ConsecutiveInA376359 (x y : Nat) : Prop :=
  x < y ∧ GreedySqLast x 2 ∧ GreedySqLast y 2 ∧
  ∀ m, x < m → m < y → ¬ GreedySqLast m 2

theorem not_last_2 {n d : Nat} (h : GreedySqLast n d) (hne : d ≠ 2) :
    ¬ GreedySqLast n 2 := fun h2 => hne (GreedySqLast.unique h h2)

theorem d_274332960 : GreedySqLast 274332960 2 := by
  apply gstep (k := 16562) (by decide) (by decide) (by decide)
  apply gstep (k := 181) (by decide) (by decide) (by decide)
  apply gstep (k := 18) (by decide) (by decide) (by decide)
  apply gstep (k := 5) (by decide) (by decide) (by decide)
  apply gstep (k := 2) (by decide) (by decide) (by decide)
  exact GreedySqLast.base (by decide)

theorem d_274332961 : GreedySqLast 274332961 3 := by
  apply gstep (k := 16562) (by decide) (by decide) (by decide)
  apply gstep (k := 181) (by decide) (by decide) (by decide)
  apply gstep (k := 18) (by decide) (by decide) (by decide)
  apply gstep (k := 5) (by decide) (by decide) (by decide)
  apply gstep (k := 2) (by decide) (by decide) (by decide)
  exact GreedySqLast.base (by decide)

theorem d_274332962 : GreedySqLast 274332962 0 := by
  apply gstep (k := 16562) (by decide) (by decide) (by decide)
  apply gstep (k := 181) (by decide) (by decide) (by decide)
  apply gstep (k := 18) (by decide) (by decide) (by decide)
  apply gstep (k := 5) (by decide) (by decide) (by decide)
  apply gstep (k := 2) (by decide) (by decide) (by decide)
  apply gstep (k := 2) (by decide) (by decide) (by decide)
  exact GreedySqLast.base (by decide)

theorem d_274332963 : GreedySqLast 274332963 0 := by
  apply gstep (k := 16562) (by decide) (by decide) (by decide)
  apply gstep (k := 181) (by decide) (by decide) (by decide)
  apply gstep (k := 18) (by decide) (by decide) (by decide)
  apply gstep (k := 5) (by decide) (by decide) (by decide)
  apply gstep (k := 3) (by decide) (by decide) (by decide)
  exact GreedySqLast.base (by decide)

theorem d_274332964 : GreedySqLast 274332964 1 := by
  apply gstep (k := 16562) (by decide) (by decide) (by decide)
  apply gstep (k := 181) (by decide) (by decide) (by decide)
  apply gstep (k := 18) (by decide) (by decide) (by decide)
  apply gstep (k := 5) (by decide) (by decide) (by decide)
  apply gstep (k := 3) (by decide) (by decide) (by decide)
  exact GreedySqLast.base (by decide)

theorem d_274332965 : GreedySqLast 274332965 0 := by
  apply gstep (k := 16562) (by decide) (by decide) (by decide)
  apply gstep (k := 181) (by decide) (by decide) (by decide)
  apply gstep (k := 18) (by decide) (by decide) (by decide)
  apply gstep (k := 6) (by decide) (by decide) (by decide)
  exact GreedySqLast.base (by decide)

theorem d_274332966 : GreedySqLast 274332966 0 := by
  apply gstep (k := 16562) (by decide) (by decide) (by decide)
  apply gstep (k := 181) (by decide) (by decide) (by decide)
  apply gstep (k := 19) (by decide) (by decide) (by decide)
  exact GreedySqLast.base (by decide)

theorem d_274332967 : GreedySqLast 274332967 1 := by
  apply gstep (k := 16562) (by decide) (by decide) (by decide)
  apply gstep (k := 181) (by decide) (by decide) (by decide)
  apply gstep (k := 19) (by decide) (by decide) (by decide)
  exact GreedySqLast.base (by decide)

theorem d_274332968 : GreedySqLast 274332968 0 := by
  apply gstep (k := 16562) (by decide) (by decide) (by decide)
  apply gstep (k := 182) (by decide) (by decide) (by decide)
  exact GreedySqLast.base (by decide)

theorem d_274332969 : GreedySqLast 274332969 0 := by
  apply gstep (k := 16563) (by decide) (by decide) (by decide)
  exact GreedySqLast.base (by decide)

theorem d_274332970 : GreedySqLast 274332970 1 := by
  apply gstep (k := 16563) (by decide) (by decide) (by decide)
  exact GreedySqLast.base (by decide)

theorem d_274332971 : GreedySqLast 274332971 2 := by
  apply gstep (k := 16563) (by decide) (by decide) (by decide)
  exact GreedySqLast.base (by decide)

theorem consecutive_diff_11 : ConsecutiveInA376359 274332960 274332971 := by
  refine ⟨by decide, d_274332960, d_274332971, ?_⟩
  intro m hlo hhi
  have hcases :
      m = 274332961 ∨ m = 274332962 ∨ m = 274332963 ∨ m = 274332964 ∨ m = 274332965 ∨
      m = 274332966 ∨ m = 274332967 ∨ m = 274332968 ∨ m = 274332969 ∨ m = 274332970 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact not_last_2 d_274332961 (by decide)
  · exact not_last_2 d_274332962 (by decide)
  · exact not_last_2 d_274332963 (by decide)
  · exact not_last_2 d_274332964 (by decide)
  · exact not_last_2 d_274332965 (by decide)
  · exact not_last_2 d_274332966 (by decide)
  · exact not_last_2 d_274332967 (by decide)
  · exact not_last_2 d_274332968 (by decide)
  · exact not_last_2 d_274332969 (by decide)
  · exact not_last_2 d_274332970 (by decide)

/-- Main Theorem: Disproof of Clark Kimberling's A376359 conjecture.
    Consecutive terms 274332960 and 274332971 have gap 11 > 10. -/
theorem a376359_conjecture_false :
    ∃ x y, ConsecutiveInA376359 x y ∧ y - x = 11 ∧ ¬ (3 ≤ y - x ∧ y - x ≤ 10) := by
  exact ⟨274332960, 274332971, consecutive_diff_11, rfl, by decide⟩

end A376359Disproof

#print axioms A376359Disproof.a376359_conjecture_false
