/-
  OEIS A001566 Conjecture Disproof (Standalone Pure Lean 4, zero Mathlib, zero sorry)
  =====================================================================================
  Sequence:  a(0) = 3; thereafter a(n) = a(n-1)^2 - 2.
  URL:       https://oeis.org/A001566
  Conjecture (Gerald McGarvey, Aug 08 2004):
    "Starting with 7, the terms end with 7,47,07,47,07,..., of the form 8a+7 where
     a = 0,1,55,121771,... Conjecture: Every a is squarefree..."
    (Note: 7, 47, 2207, 4870847 satisfy (A001566(n) - 7) / 40 = 0, 1, 55, 121771, ...;
     the literal 8a+7 was a typo for 40a+7.)

  Disproof:
    At n = 10, A001566(10) ≡ 7 (mod 14440) where 14440 = 40 * 19^2.
    Therefore 19^2 = 361 divides BOTH (A001566(10) - 7) / 40 and (A001566(10) - 7) / 8,
    refuting squarefreeness under both the intended (40a+7) and literal (8a+7) readings.

  Verified in pure Lean 4 (no Mathlib, no sorry, no native_decide).
  Author: Hirofumi Nakano (with AI assistance from Google Gemini), Dec 25 2026.
-/

namespace OEIS_A001566

/-- OEIS A001566: a(0) = 3, a(n+1) = a(n)^2 - 2. -/
def a : Nat → Nat
  | 0     => 3
  | n + 1 => a n * a n - 2

/-- Modular reduction of A001566 modulo m (for m ≥ 3). -/
def aMod (m : Nat) : Nat → Nat
  | 0     => 3 % m
  | n + 1 =>
    let x := aMod m n
    (x * x + m - 2) % m

theorem a_ge_three : ∀ n, 3 ≤ a n
  | 0 => by decide
  | n + 1 => by
    have h := a_ge_three n
    have h9 : 9 ≤ a n * a n := Nat.mul_le_mul h h
    simp only [a]
    omega

theorem a_mod_eq (m : Nat) (hm : 3 ≤ m) : ∀ n, a n % m = aMod m n
  | 0 => rfl
  | n + 1 => by
    have hge : 3 ≤ a n := a_ge_three n
    have hsq : 2 ≤ a n * a n := by
      have : 9 ≤ a n * a n := Nat.mul_le_mul hge hge
      omega
    have ih : a n % m = aMod m n := a_mod_eq m hm n
    simp only [a, aMod]
    have hmul : (a n * a n) % m = (aMod m n * aMod m n) % m := by
      rw [Nat.mul_mod, ih]
    have h1 : (a n * a n - 2 + m) % m = (a n * a n - 2) % m := by
      rw [Nat.add_mod_right]
    have h2 : a n * a n - 2 + m = a n * a n + (m - 2) := by omega
    rw [← h1, h2, Nat.add_mod, hmul, ← Nat.add_mod]
    have h3 : aMod m n * aMod m n + (m - 2) = aMod m n * aMod m n + m - 2 := by omega
    rw [h3]

/-- First 5 terms match OEIS A001566 DATA: 3, 7, 47, 2207, 4870847. -/
theorem data_check :
    a 0 = 3 ∧ a 1 = 7 ∧ a 2 = 47 ∧ a 3 = 2207 ∧ a 4 = 4870847 := by
  decide

/-- At n = 10, A001566(10) ≡ 7 (mod 40 * 19^2). -/
theorem a10_mod_14440 : a 10 % 14440 = 7 := by
  rw [a_mod_eq 14440 (by decide) 10]
  rfl

/-- Therefore 40 * 19^2 divides a(10) - 7, and a(10) ≥ 7. -/
theorem a10_ge_7 : 7 ≤ a 10 := by
  have h := a10_mod_14440
  omega

/-- Disproof of McGarvey's squarefreeness conjecture under the intended formula (a(n) - 7) / 40. -/
theorem disproof_intended_40 : 19 * 19 ∣ (a 10 - 7) / 40 := by
  have hmod : a 10 % 14440 = 7 := a10_mod_14440
  have hge : 7 ≤ a 10 := a10_ge_7
  refine ⟨a 10 / 14440, ?_⟩
  omega

/-- Disproof of McGarvey's squarefreeness conjecture under the literal formula (a(n) - 7) / 8. -/
theorem disproof_literal_8 : 19 * 19 ∣ (a 10 - 7) / 8 := by
  have hmod : a 10 % 14440 = 7 := a10_mod_14440
  have hge : 7 ≤ a 10 := a10_ge_7
  refine ⟨5 * (a 10 / 14440), ?_⟩
  omega

/-- Strict monotonicity proves a(10) > 7. -/
theorem a_strict_mono : ∀ n, a n < a (n + 1) := by
  intro n
  have h := a_ge_three n
  simp only [a]
  have hsq : 3 * a n ≤ a n * a n := Nat.mul_le_mul_right (a n) h
  omega

theorem a_mono_le : ∀ m n, m ≤ n → a m ≤ a n := by
  intro m n hle
  induction hle with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (Nat.le_of_lt (a_strict_mono _))

theorem a10_gt_7 : 7 < a 10 := by
  have h2 : a 2 = 47 := by decide
  have hle : a 2 ≤ a 10 := a_mono_le 2 10 (by decide)
  omega

/-- Main theorem: at n = 10, c = (a(10) - 7)/40 is a positive multiple of 19^2 (not squarefree). -/
theorem main_disproof :
    0 < (a 10 - 7) / 40 ∧ (a 10 - 7) % 40 = 0 ∧ 19 * 19 ∣ (a 10 - 7) / 40 := by
  refine ⟨?_, ?_, disproof_intended_40⟩
  · have hmod := a10_mod_14440
    have hgt := a10_gt_7
    omega
  · have hmod := a10_mod_14440
    have hge := a10_ge_7
    omega

end OEIS_A001566

#print axioms OEIS_A001566.main_disproof
#print axioms OEIS_A001566.disproof_literal_8
