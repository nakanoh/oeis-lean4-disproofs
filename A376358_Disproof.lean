/-
OEIS A376358 — Disproof of Conjecture on Consecutive Differences

OEIS entry: https://oeis.org/A376358
Definition: Positions of numbers in A007961 (greedy square-base representation)
            that end in 1.
Conjecture (Clark Kimberling, Sep 25 2024):
  "{a(n+1) - a(n) : n >= 1} = {2,3,4,5,6,7}."

Counterexample (consecutive terms in A376358):
  x = 4425078149918885279096870717
      (= 66521260886417^2 + 11534405^2 + 4802^2 + 97^2 + 13^2 + 4^2 + 2^2 + 1)
  y = 4425078149918885279096870725
      (= 66521260886418^2 + 1)
  Gap: y - x = 8 ∉ {2,3,4,5,6,7}.

Author: Hirofumi Nakano (formalized with Google Gemini)
Lean version: 4.37.1 (standalone pure Lean 4, zero Mathlib, zero sorry, zero native_decide)
-/

namespace A376358Disproof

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

def ConsecutiveInA376358 (x y : Nat) : Prop :=
  x < y ∧ GreedySqLast x 1 ∧ GreedySqLast y 1 ∧
  ∀ m, x < m → m < y → ¬ GreedySqLast m 1

theorem not_last_1 {n d : Nat} (h : GreedySqLast n d) (hne : d ≠ 1) :
    ¬ GreedySqLast n 1 := fun h1 => hne (GreedySqLast.unique h h1)

def N0 : Nat := 4425078149918885279096870717
def K1 : Nat := 66521260886417

theorem d_0 : GreedySqLast N0 1 := by
  apply gstep (k := K1) (by decide) (by decide) (by decide)
  apply gstep (k := 11534405) (by decide) (by decide) (by decide)
  apply gstep (k := 4802) (by decide) (by decide) (by decide)
  apply gstep (k := 97) (by decide) (by decide) (by decide)
  apply gstep (k := 13) (by decide) (by decide) (by decide)
  apply gstep (k := 4) (by decide) (by decide) (by decide)
  apply gstep (k := 2) (by decide) (by decide) (by decide)
  exact GreedySqLast.base (by decide)

theorem d_1 : GreedySqLast (N0 + 1) 2 := by
  apply gstep (k := K1) (by decide) (by decide) (by decide)
  apply gstep (k := 11534405) (by decide) (by decide) (by decide)
  apply gstep (k := 4802) (by decide) (by decide) (by decide)
  apply gstep (k := 97) (by decide) (by decide) (by decide)
  apply gstep (k := 13) (by decide) (by decide) (by decide)
  apply gstep (k := 4) (by decide) (by decide) (by decide)
  apply gstep (k := 2) (by decide) (by decide) (by decide)
  exact GreedySqLast.base (by decide)

theorem d_2 : GreedySqLast (N0 + 2) 3 := by
  apply gstep (k := K1) (by decide) (by decide) (by decide)
  apply gstep (k := 11534405) (by decide) (by decide) (by decide)
  apply gstep (k := 4802) (by decide) (by decide) (by decide)
  apply gstep (k := 97) (by decide) (by decide) (by decide)
  apply gstep (k := 13) (by decide) (by decide) (by decide)
  apply gstep (k := 4) (by decide) (by decide) (by decide)
  apply gstep (k := 2) (by decide) (by decide) (by decide)
  exact GreedySqLast.base (by decide)

theorem d_3 : GreedySqLast (N0 + 3) 0 := by
  apply gstep (k := K1) (by decide) (by decide) (by decide)
  apply gstep (k := 11534405) (by decide) (by decide) (by decide)
  apply gstep (k := 4802) (by decide) (by decide) (by decide)
  apply gstep (k := 97) (by decide) (by decide) (by decide)
  apply gstep (k := 13) (by decide) (by decide) (by decide)
  apply gstep (k := 4) (by decide) (by decide) (by decide)
  apply gstep (k := 2) (by decide) (by decide) (by decide)
  apply gstep (k := 2) (by decide) (by decide) (by decide)
  exact GreedySqLast.base (by decide)

theorem d_4 : GreedySqLast (N0 + 4) 0 := by
  apply gstep (k := K1) (by decide) (by decide) (by decide)
  apply gstep (k := 11534405) (by decide) (by decide) (by decide)
  apply gstep (k := 4802) (by decide) (by decide) (by decide)
  apply gstep (k := 97) (by decide) (by decide) (by decide)
  apply gstep (k := 13) (by decide) (by decide) (by decide)
  apply gstep (k := 5) (by decide) (by decide) (by decide)
  exact GreedySqLast.base (by decide)

theorem d_5 : GreedySqLast (N0 + 5) 0 := by
  apply gstep (k := K1) (by decide) (by decide) (by decide)
  apply gstep (k := 11534405) (by decide) (by decide) (by decide)
  apply gstep (k := 4802) (by decide) (by decide) (by decide)
  apply gstep (k := 98) (by decide) (by decide) (by decide)
  exact GreedySqLast.base (by decide)

theorem d_6 : GreedySqLast (N0 + 6) 0 := by
  apply gstep (k := K1) (by decide) (by decide) (by decide)
  apply gstep (k := 11534405) (by decide) (by decide) (by decide)
  apply gstep (k := 4803) (by decide) (by decide) (by decide)
  exact GreedySqLast.base (by decide)

theorem d_7 : GreedySqLast (N0 + 7) 0 := by
  apply gstep (k := K1 + 1) (by decide) (by decide) (by decide)
  exact GreedySqLast.base (by decide)

theorem d_8 : GreedySqLast (N0 + 8) 1 := by
  apply gstep (k := K1 + 1) (by decide) (by decide) (by decide)
  exact GreedySqLast.base (by decide)

theorem consecutive_diff_8 : ConsecutiveInA376358 N0 (N0 + 8) := by
  refine ⟨by decide, d_0, d_8, ?_⟩
  intro m hlo hhi
  have hcases :
      m = N0 + 1 ∨ m = N0 + 2 ∨ m = N0 + 3 ∨ m = N0 + 4 ∨
      m = N0 + 5 ∨ m = N0 + 6 ∨ m = N0 + 7 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact not_last_1 d_1 (by decide)
  · exact not_last_1 d_2 (by decide)
  · exact not_last_1 d_3 (by decide)
  · exact not_last_1 d_4 (by decide)
  · exact not_last_1 d_5 (by decide)
  · exact not_last_1 d_6 (by decide)
  · exact not_last_1 d_7 (by decide)

/-- Main Theorem: Disproof of Clark Kimberling's A376358 conjecture.
    Consecutive terms `N0 = 4425078149918885279096870717` and `N0 + 8`
    have gap `8 ∉ {2,3,4,5,6,7}`. -/
theorem a376358_conjecture_false :
    ∃ x y, ConsecutiveInA376358 x y ∧ y - x = 8 ∧ ¬ (2 ≤ y - x ∧ y - x ≤ 7) := by
  exact ⟨N0, N0 + 8, consecutive_diff_8, by decide, by decide⟩

end A376358Disproof

#print axioms A376358Disproof.a376358_conjecture_false
