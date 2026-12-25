/-
OEIS A376452 — Infinite-Family Disproof of Conjecture on Complement Differences

OEIS entry: https://oeis.org/A376452
Definition: Positions of numbers in A376450 (greedy quarter-squares base
            q(m) = floor(m^2 / 4), m >= 2) that end in 0.
Complement: b = A376453 (positions of numbers in A376450 that end in 1).
Conjecture (Clark Kimberling, Sep 28 2024):
  "if (b(n)) denotes the complement of this sequence, then
   {b(n+1) - b(n) : n >= 1} = {2,3,4,5}."

Refutation (Infinite Family + Concrete Witness):
  Define the even tower m_0 = 4, m_{h+1} = 2 * (q(m_h) + 1).
  For EVERY h >= 0, the integers
      x_h = q(m_h) - (h + 1)  and  y_h = q(m_h) + 1
  are consecutive terms of b = A376453 with gap y_h - x_h = h + 2.
  Thus {b(n+1) - b(n) : n >= 1} contains EVERY integer >= 2 (unbounded!).
  At h = 4: m_4 = 916660, x_4 = 210066388895, y_4 = 210066388901, gap = 6.

Author: Hirofumi Nakano (formalized with Google Gemini)
Lean version: 4.37.1 (standalone pure Lean 4, zero Mathlib, zero sorry, zero native_decide)
-/

namespace A376452Disproof

/-- Quarter-square place value `q(m) = floor(m^2 / 4)` (A002620). -/
def q (m : Nat) : Nat := (m * m) / 4

theorem q_even (t : Nat) : q (2 * t) = t * t := by
  unfold q
  have h : 2 * t * (2 * t) = 4 * (t * t) := by
    calc 2 * t * (2 * t) = 2 * (t * (2 * t)) := Nat.mul_assoc 2 t (2 * t)
      _ = 2 * (2 * (t * t)) := by
            rw [Nat.mul_left_comm t 2 t]
      _ = (2 * 2) * (t * t) := (Nat.mul_assoc 2 2 (t * t)).symm
      _ = 4 * (t * t) := rfl
  rw [h, Nat.mul_div_right _ (by decide)]

theorem q_odd_pred (t : Nat) (ht : 1 ≤ t) : q (2 * t - 1) = t * t - t := by
  unfold q
  obtain ⟨u, rfl⟩ : ∃ u, t = u + 1 := ⟨t - 1, by omega⟩
  have h1 : 2 * (u + 1) - 1 = 2 * u + 1 := by omega
  rw [h1]
  have h2 : (2 * u + 1) * (2 * u + 1) = 4 * (u * u + u) + 1 := by
    have a1 : (2 * u + 1) * (2 * u + 1) = 2 * u * (2 * u) + 2 * u + 2 * u + 1 := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
      omega
    have a2 : 2 * u * (2 * u) = 4 * (u * u) := by
      calc 2 * u * (2 * u) = 2 * (u * (2 * u)) := Nat.mul_assoc 2 u (2 * u)
        _ = 2 * (2 * (u * u)) := by rw [Nat.mul_left_comm u 2 u]
        _ = 4 * (u * u) := by rw [← Nat.mul_assoc]
    omega
  rw [h2]
  have h3 : (4 * (u * u + u) + 1) / 4 = u * u + u := by omega
  rw [h3]
  have h4 : (u + 1) * (u + 1) - (u + 1) = u * u + u := by
    have : (u + 1) * (u + 1) = u * u + 2 * u + 1 := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
    omega
  exact h4.symm

theorem q_strict_mono {a b : Nat} (ha : 2 ≤ a) (hlt : a < b) : q a < q b := by
  unfold q
  have hstep : a + 1 ≤ b := hlt
  have hsq : (a + 1) * (a + 1) ≤ b * b := Nat.mul_le_mul hstep hstep
  have hgap : a * a + 4 ≤ (a + 1) * (a + 1) := by
    have : (a + 1) * (a + 1) = a * a + 2 * a + 1 := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
    omega
  omega

theorem q_mono {a b : Nat} (ha : 2 ≤ a) (hle : a ≤ b) : q a ≤ q b := by
  by_cases h : a = b
  · subst h; exact Nat.le_refl _
  · exact Nat.le_of_lt (q_strict_mono ha (by omega))

/-- `GreedyQSLast n d` holds iff the greedy quarter-square representation (A376450)
    of `n` has last digit (coefficient of `q(2) = 1`) equal to `d ∈ {0, 1}`. -/
inductive GreedyQSLast : Nat → Nat → Prop
  | base {n : Nat} (h : n < 2) : GreedyQSLast n n
  | step {n m d : Nat} (hm : 3 ≤ m) (hlo : q m ≤ n) (hhi : n < q (m + 1))
      (hrest : GreedyQSLast (n - q m) d) : GreedyQSLast n d

theorem q_bracket_unique {n m1 m2 : Nat} (hm1 : 3 ≤ m1) (hm2 : 3 ≤ m2)
    (h1lo : q m1 ≤ n) (h1hi : n < q (m1 + 1))
    (h2lo : q m2 ≤ n) (h2hi : n < q (m2 + 1)) : m1 = m2 := by
  by_cases hlt : m1 < m2
  · have hle : q (m1 + 1) ≤ q m2 := q_mono (by omega) hlt
    omega
  · by_cases hgt : m2 < m1
    · have hle : q (m2 + 1) ≤ q m1 := q_mono (by omega) hgt
      omega
    · omega

theorem GreedyQSLast.unique {n d1 d2 : Nat}
    (h1 : GreedyQSLast n d1) (h2 : GreedyQSLast n d2) : d1 = d2 := by
  induction h1 generalizing d2 with
  | base hlt =>
    cases h2 with
    | base _ => rfl
    | @step _ m2 _ hm hlo _ _ =>
      have h2 : q 3 ≤ q m2 := q_mono (by decide) hm
      have hq3 : q 3 = 2 := rfl
      omega
  | @step _ m1 _ hm1 hlo1 hhi1 _ ih =>
    cases h2 with
    | base hlt2 =>
      have h2 : q 3 ≤ q m1 := q_mono (by decide) hm1
      have hq3 : q 3 = 2 := rfl
      omega
    | @step _ m2 _ hm2 hlo2 hhi2 hrest2 =>
      have hmeq : m1 = m2 := q_bracket_unique hm1 hm2 hlo1 hhi1 hlo2 hhi2
      subst hmeq
      exact ih hrest2

def ConsecutiveInA376453 (x y : Nat) : Prop :=
  x < y ∧ GreedyQSLast x 1 ∧ GreedyQSLast y 1 ∧
  ∀ z, x < z → z < y → ¬ GreedyQSLast z 1

theorem not_last_1 {n d : Nat} (h : GreedyQSLast n d) (hne : d ≠ 1) :
    ¬ GreedyQSLast n 1 := fun h1 => hne (GreedyQSLast.unique h h1)

/-- Even-index tower `t_0 = 2`, `t_{h+1} = q(2 * t_h) + 1 = t_h^2 + 1`.
    Then `m_h = 2 * t_h` satisfies `q(m_h) = t_h^2` and `q(m_h - 1) = t_h^2 - t_h`. -/
def towerT : Nat → Nat
  | 0 => 2
  | h + 1 => towerT h * towerT h + 1

theorem towerT_ge (h : Nat) : h + 2 ≤ towerT h := by
  induction h with
  | zero => decide
  | succ h ih =>
    unfold towerT
    have hmul : (h + 2) * (h + 2) ≤ towerT h * towerT h := Nat.mul_le_mul ih ih
    have hexp : (h + 2) * (h + 2) = h * h + 4 * h + 4 := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
    omega

theorem q_even_succ_gt (t : Nat) (ht : 2 ≤ t) : t * t + 1 < q (2 * t + 1) := by
  have h := q_odd_pred (t + 1) (by omega)
  have heq : 2 * (t + 1) - 1 = 2 * t + 1 := by omega
  rw [heq] at h
  rw [h]
  have hsq : (t + 1) * (t + 1) - (t + 1) = t * t + t := by
    have : (t + 1) * (t + 1) = t * t + 2 * t + 1 := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
    omega
  omega

/-- Key Tower Lemma: For every `h : Nat`, setting `t = towerT h`,
    1. `q(2*t) - (h + 1)` ends in `1`,
    2. for every `j ≤ h`, `q(2*t) - j` ends in `0`,
    3. `q(2*t) + 1` ends in `1`. -/
theorem tower_last_digits (h : Nat) :
    GreedyQSLast (towerT h * towerT h - (h + 1)) 1 ∧
    (∀ j, j ≤ h → GreedyQSLast (towerT h * towerT h - j) 0) ∧
    GreedyQSLast (towerT h * towerT h + 1) 1 := by
  induction h with
  | zero =>
    refine ⟨?_, ?_, ?_⟩
    · -- 4 - 1 = 3 = q(3) + 1
      apply GreedyQSLast.step (m := 3) (by decide) (by decide) (by decide)
      exact GreedyQSLast.base (by decide)
    · intro j hj
      have hj0 : j = 0 := by omega
      subst hj0
      -- 4 = q(4) + 0
      apply GreedyQSLast.step (m := 4) (by decide) (by decide) (by decide)
      exact GreedyQSLast.base (by decide)
    · -- 5 = q(4) + 1
      apply GreedyQSLast.step (m := 4) (by decide) (by decide) (by decide)
      exact GreedyQSLast.base (by decide)
  | succ h ih =>
    rcases ih with ⟨ih_left, ih_mid, ih_right⟩
    have htge : h + 2 ≤ towerT h := towerT_ge h
    have htle : towerT h ≤ towerT h * towerT h := by
      have := Nat.mul_le_mul_left (towerT h) (show 1 ≤ towerT h by omega)
      omega
    have hTdef : towerT (h + 1) = towerT h * towerT h + 1 := rfl
    have hTge : 5 ≤ towerT (h + 1) := by
      have : 2 * 2 ≤ towerT h * towerT h := Nat.mul_le_mul (by omega) (by omega)
      omega
    have hTleTT : towerT (h + 1) ≤ towerT (h + 1) * towerT (h + 1) := by
      have := Nat.mul_le_mul_left (towerT (h + 1)) (show 1 ≤ towerT (h + 1) by omega)
      omega
    have hq2T : q (2 * towerT (h + 1)) = towerT (h + 1) * towerT (h + 1) :=
      q_even (towerT (h + 1))
    have hq2Tm1 : q (2 * towerT (h + 1) - 1) =
        towerT (h + 1) * towerT (h + 1) - towerT (h + 1) :=
      q_odd_pred (towerT (h + 1)) (by omega)
    refine ⟨?_, ?_, ?_⟩
    · -- Part 1: T^2 - (h + 2) has greedy step m = 2*T - 1, remainder = t^2 - (h + 1)
      have hrem : towerT (h + 1) * towerT (h + 1) - (h + 1 + 1) - q (2 * towerT (h + 1) - 1) =
          towerT h * towerT h - (h + 1) := by
        rw [hq2Tm1]
        omega
      apply GreedyQSLast.step (m := 2 * towerT (h + 1) - 1) (by omega)
      · rw [hq2Tm1]; omega
      · have heq : 2 * towerT (h + 1) - 1 + 1 = 2 * towerT (h + 1) := by omega
        rw [heq, hq2T]; omega
      · rw [hrem]; exact ih_left
    · -- Part 2: ∀ j ≤ h + 1, T^2 - j ends in 0
      intro j hj
      by_cases hj0 : j = 0
      · subst hj0
        apply GreedyQSLast.step (m := 2 * towerT (h + 1)) (by omega)
        · rw [hq2T]; omega
        · have := q_even_succ_gt (towerT (h + 1)) (by omega); omega
        · rw [hq2T, Nat.sub_zero, Nat.sub_self]
          exact GreedyQSLast.base (by decide)
      · have hrem : towerT (h + 1) * towerT (h + 1) - j - q (2 * towerT (h + 1) - 1) =
            towerT h * towerT h - (j - 1) := by
          rw [hq2Tm1]
          omega
        apply GreedyQSLast.step (m := 2 * towerT (h + 1) - 1) (by omega)
        · rw [hq2Tm1]; omega
        · have heq : 2 * towerT (h + 1) - 1 + 1 = 2 * towerT (h + 1) := by omega
          rw [heq, hq2T]; omega
        · rw [hrem]; exact ih_mid (j - 1) (by omega)
    · -- Part 3: T^2 + 1 has greedy step m = 2*T, remainder = 1
      apply GreedyQSLast.step (m := 2 * towerT (h + 1)) (by omega)
      · rw [hq2T]; omega
      · exact q_even_succ_gt (towerT (h + 1)) (by omega)
      · rw [hq2T]
        have : towerT (h + 1) * towerT (h + 1) + 1 - towerT (h + 1) * towerT (h + 1) = 1 := by omega
        rw [this]
        exact GreedyQSLast.base (by decide)

/-- Infinite-Family Theorem: Every integer gap `h + 2` (`h ≥ 0`) occurs between
    consecutive terms of `b = A376453`, the complement of A376452. -/
theorem a376452_infinite_family (h : Nat) :
    ∃ x y, ConsecutiveInA376453 x y ∧ y - x = h + 2 := by
  have htd := tower_last_digits h
  rcases htd with ⟨hleft, hmid, hright⟩
  let t := towerT h
  have htge : h + 2 ≤ t := towerT_ge h
  have hsqge : h + 1 ≤ t * t := by
    have := Nat.mul_le_mul_left t (show 1 ≤ t by omega)
    omega
  refine ⟨t * t - (h + 1), t * t + 1, ?_, by omega⟩
  refine ⟨by omega, hleft, hright, ?_⟩
  intro z hlo hhi
  have hjeq : z = t * t - (t * t - z) := by omega
  have hjle : t * t - z ≤ h := by omega
  rw [hjeq]
  exact not_last_1 (hmid (t * t - z) hjle) (by decide)

/-- Concrete Counterexample (`h = 4`): `210066388895` and `210066388901`
    are consecutive in `b = A376453` with gap `6 ∉ {2,3,4,5}`. -/
theorem a376452_conjecture_false :
    ∃ x y, ConsecutiveInA376453 x y ∧ y - x = 6 ∧ ¬ (2 ≤ y - x ∧ y - x ≤ 5) := by
  obtain ⟨x, y, hcons, hgap⟩ := a376452_infinite_family 4
  exact ⟨x, y, hcons, hgap, by omega⟩

end A376452Disproof

#print axioms A376452Disproof.a376452_infinite_family
#print axioms A376452Disproof.a376452_conjecture_false
