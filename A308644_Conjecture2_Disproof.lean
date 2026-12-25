/-
  Disproof of OEIS A308644, Conjecture 2 (r = 3)

  Conjecture (Zhi-Wei Sun, June 13, 2019, https://oeis.org/A308644):
    Let r be 1 or 3. Then any positive integer n can be written as
      (3^a * 4^b)^2 + c * (3 * c + 1) / 2 + d * (7 * d + r) / 2,
    where a and b are nonnegative integers, and c and d are integers.

  This file proves that Conjecture 2 is FALSE for r = 3, with explicit
  counterexample n = 7654105.

  Verified in pure Lean 4 (no Mathlib, no sorry, no native_decide).
-/

namespace A308644Disproof

def targetN : Nat := 7654105

/-- Structurally recursive binary search for an integer square root candidate (up to 14000). -/
def bsearch (x lo hi : Nat) : Nat → Nat
  | 0 => lo
  | fuel + 1 =>
    let mid := (lo + hi) / 2
    if mid * mid ≤ x then bsearch x mid hi fuel
    else bsearch x lo mid fuel

def fastSqrt (x : Nat) : Nat := bsearch x 0 14000 15

/-- Fast quadratic non-residue filter modulo 5, 7, 11, 13, with binary-search witness. -/
def isNonSquare (x : Nat) : Bool :=
  let m5 := x % 5
  if m5 == 2 || m5 == 3 then true
  else
  let m7 := x % 7
  if m7 == 3 || m7 == 5 || m7 == 6 then true
  else
  let m11 := x % 11
  if m11 == 2 || m11 == 6 || m11 == 7 || m11 == 8 || m11 == 10 then true
  else
  let m13 := x % 13
  if m13 == 2 || m13 == 5 || m13 == 6 || m13 == 7 || m13 == 8 || m13 == 11 then true
  else
  let r := fastSqrt x
  r * r < x && x < (r + 1) * (r + 1)

private theorem sq_mod5 (k : Nat) : (k * k) % 5 = 0 ∨ (k * k) % 5 = 1 ∨ (k * k) % 5 = 4 := by
  have h : k % 5 < 5 := Nat.mod_lt k (by decide)
  rw [Nat.mul_mod]
  generalize k % 5 = r at h ⊢
  match r with
  | 0 | 1 | 2 | 3 | 4 => decide
  | _ + 5 => omega

private theorem sq_mod7 (k : Nat) :
    (k * k) % 7 = 0 ∨ (k * k) % 7 = 1 ∨ (k * k) % 7 = 2 ∨ (k * k) % 7 = 4 := by
  have h : k % 7 < 7 := Nat.mod_lt k (by decide)
  rw [Nat.mul_mod]
  generalize k % 7 = r at h ⊢
  match r with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 => decide
  | _ + 7 => omega

private theorem sq_mod11 (k : Nat) :
    (k * k) % 11 = 0 ∨ (k * k) % 11 = 1 ∨ (k * k) % 11 = 3 ∨
    (k * k) % 11 = 4 ∨ (k * k) % 11 = 5 ∨ (k * k) % 11 = 9 := by
  have h : k % 11 < 11 := Nat.mod_lt k (by decide)
  rw [Nat.mul_mod]
  generalize k % 11 = r at h ⊢
  match r with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 => decide
  | _ + 11 => omega

private theorem sq_mod13 (k : Nat) :
    (k * k) % 13 = 0 ∨ (k * k) % 13 = 1 ∨ (k * k) % 13 = 3 ∨ (k * k) % 13 = 4 ∨
    (k * k) % 13 = 9 ∨ (k * k) % 13 = 10 ∨ (k * k) % 13 = 12 := by
  have h : k % 13 < 13 := Nat.mod_lt k (by decide)
  rw [Nat.mul_mod]
  generalize k % 13 = r at h ⊢
  match r with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 => decide
  | _ + 13 => omega

theorem not_sq_of_isNonSquare (x : Nat) (h : isNonSquare x = true) : ∀ k : Nat, k * k ≠ x := by
  intro k hk
  subst hk
  unfold isNonSquare at h
  dsimp only at h
  split at h
  · rename_i h5
    have := sq_mod5 k
    simp only [Bool.or_eq_true, beq_iff_eq] at h5
    omega
  · split at h
    · rename_i h7
      have := sq_mod7 k
      simp only [Bool.or_eq_true, beq_iff_eq] at h7
      omega
    · split at h
      · rename_i h11
        have := sq_mod11 k
        simp only [Bool.or_eq_true, beq_iff_eq] at h11
        omega
      · split at h
        · rename_i h13
          have := sq_mod13 k
          simp only [Bool.or_eq_true, beq_iff_eq] at h13
          omega
        · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
          rcases h with ⟨hlo, hhi⟩
          generalize fastSqrt (k * k) = r at hlo hhi
          by_cases hkr : k ≤ r
          · have : k * k ≤ r * r := Nat.mul_le_mul hkr hkr
            omega
          · have hkr' : r + 1 ≤ k := by omega
            have : (r + 1) * (r + 1) ≤ k * k := Nat.mul_le_mul hkr' hkr'
            omega

/-- d*(7*d+3)/2 for d = u (nonnegative) and d = -(u+1) (negative). -/
def qPos (u : Nat) : Nat := u * (7 * u + 3) / 2
def qNeg (u : Nat) : Nat := (u + 1) * (7 * u + 4) / 2

def checkU (M u : Nat) : Bool :=
  (if qPos u ≤ M then isNonSquare (24 * (M - qPos u) + 1) else true) &&
  (if qNeg u ≤ M then isNonSquare (24 * (M - qNeg u) + 1) else true)

/-- Binary-tree range checker over [lo, lo + 2^k) (depth k = 11 covers 0..2047). -/
def checkPow2 (M : Nat) : Nat → Nat → Bool
  | 0, lo => checkU M lo
  | k + 1, lo => checkPow2 M k lo && checkPow2 M k (lo + 2 ^ k)

theorem checkU_sound (M u : Nat) (h : checkU M u = true) :
    (qPos u ≤ M → ∀ k : Nat, k * k ≠ 24 * (M - qPos u) + 1) ∧
    (qNeg u ≤ M → ∀ k : Nat, k * k ≠ 24 * (M - qNeg u) + 1) := by
  unfold checkU at h
  simp only [Bool.and_eq_true] at h
  constructor
  · intro hle
    have hp := h.1
    simp only [hle, ↓reduceIte] at hp
    exact not_sq_of_isNonSquare _ hp
  · intro hle
    have hn := h.2
    simp only [hle, ↓reduceIte] at hn
    exact not_sq_of_isNonSquare _ hn

theorem checkPow2_sound (M : Nat) :
    ∀ k lo, checkPow2 M k lo = true →
      ∀ u, lo ≤ u → u < lo + 2 ^ k → checkU M u = true := by
  intro k
  induction k with
  | zero =>
    intro lo h u hlo hhi
    have hu : u = lo := by omega
    subst hu
    exact h
  | succ k ih =>
    intro lo h u hlo hhi
    unfold checkPow2 at h
    simp only [Bool.and_eq_true] at h
    have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by
      rw [Nat.pow_succ]; omega
    by_cases hmid : u < lo + 2 ^ k
    · exact ih lo h.1 u hlo hmid
    · exact ih (lo + 2 ^ k) h.2 u (by omega) (by omega)

def checkPair (a b : Nat) : Bool :=
  let s := (3 ^ a * 4 ^ b) ^ 2
  if s ≤ targetN then
    checkPow2 (targetN - s) 11 0
  else
    true

-- Pure-kernel verification of every (a, b) with a < 8, b < 6 (no native_decide).
private theorem cp_0_0 : checkPair 0 0 = true := by decide
private theorem cp_0_1 : checkPair 0 1 = true := by decide
private theorem cp_0_2 : checkPair 0 2 = true := by decide
private theorem cp_0_3 : checkPair 0 3 = true := by decide
private theorem cp_0_4 : checkPair 0 4 = true := by decide
private theorem cp_0_5 : checkPair 0 5 = true := by decide

private theorem cp_1_0 : checkPair 1 0 = true := by decide
private theorem cp_1_1 : checkPair 1 1 = true := by decide
private theorem cp_1_2 : checkPair 1 2 = true := by decide
private theorem cp_1_3 : checkPair 1 3 = true := by decide
private theorem cp_1_4 : checkPair 1 4 = true := by decide
private theorem cp_1_5 : checkPair 1 5 = true := by decide

private theorem cp_2_0 : checkPair 2 0 = true := by decide
private theorem cp_2_1 : checkPair 2 1 = true := by decide
private theorem cp_2_2 : checkPair 2 2 = true := by decide
private theorem cp_2_3 : checkPair 2 3 = true := by decide
private theorem cp_2_4 : checkPair 2 4 = true := by decide
private theorem cp_2_5 : checkPair 2 5 = true := by decide

private theorem cp_3_0 : checkPair 3 0 = true := by decide
private theorem cp_3_1 : checkPair 3 1 = true := by decide
private theorem cp_3_2 : checkPair 3 2 = true := by decide
private theorem cp_3_3 : checkPair 3 3 = true := by decide
private theorem cp_3_4 : checkPair 3 4 = true := by decide
private theorem cp_3_5 : checkPair 3 5 = true := by decide

private theorem cp_4_0 : checkPair 4 0 = true := by decide
private theorem cp_4_1 : checkPair 4 1 = true := by decide
private theorem cp_4_2 : checkPair 4 2 = true := by decide
private theorem cp_4_3 : checkPair 4 3 = true := by decide
private theorem cp_4_4 : checkPair 4 4 = true := by decide
private theorem cp_4_5 : checkPair 4 5 = true := by decide

private theorem cp_5_0 : checkPair 5 0 = true := by decide
private theorem cp_5_1 : checkPair 5 1 = true := by decide
private theorem cp_5_2 : checkPair 5 2 = true := by decide
private theorem cp_5_3 : checkPair 5 3 = true := by decide
private theorem cp_5_4 : checkPair 5 4 = true := by decide
private theorem cp_5_5 : checkPair 5 5 = true := by decide

private theorem cp_6_0 : checkPair 6 0 = true := by decide
private theorem cp_6_1 : checkPair 6 1 = true := by decide
private theorem cp_6_2 : checkPair 6 2 = true := by decide
private theorem cp_6_3 : checkPair 6 3 = true := by decide
private theorem cp_6_4 : checkPair 6 4 = true := by decide
private theorem cp_6_5 : checkPair 6 5 = true := by decide

private theorem cp_7_0 : checkPair 7 0 = true := by decide
private theorem cp_7_1 : checkPair 7 1 = true := by decide
private theorem cp_7_2 : checkPair 7 2 = true := by decide
private theorem cp_7_3 : checkPair 7 3 = true := by decide
private theorem cp_7_4 : checkPair 7 4 = true := by decide
private theorem cp_7_5 : checkPair 7 5 = true := by decide

theorem all_pairs_verified (a b : Nat) (ha : a < 8) (hb : b < 6) : checkPair a b = true := by
  match a, b with
  | 0, 0 => exact cp_0_0 | 0, 1 => exact cp_0_1 | 0, 2 => exact cp_0_2
  | 0, 3 => exact cp_0_3 | 0, 4 => exact cp_0_4 | 0, 5 => exact cp_0_5
  | 1, 0 => exact cp_1_0 | 1, 1 => exact cp_1_1 | 1, 2 => exact cp_1_2
  | 1, 3 => exact cp_1_3 | 1, 4 => exact cp_1_4 | 1, 5 => exact cp_1_5
  | 2, 0 => exact cp_2_0 | 2, 1 => exact cp_2_1 | 2, 2 => exact cp_2_2
  | 2, 3 => exact cp_2_3 | 2, 4 => exact cp_2_4 | 2, 5 => exact cp_2_5
  | 3, 0 => exact cp_3_0 | 3, 1 => exact cp_3_1 | 3, 2 => exact cp_3_2
  | 3, 3 => exact cp_3_3 | 3, 4 => exact cp_3_4 | 3, 5 => exact cp_3_5
  | 4, 0 => exact cp_4_0 | 4, 1 => exact cp_4_1 | 4, 2 => exact cp_4_2
  | 4, 3 => exact cp_4_3 | 4, 4 => exact cp_4_4 | 4, 5 => exact cp_4_5
  | 5, 0 => exact cp_5_0 | 5, 1 => exact cp_5_1 | 5, 2 => exact cp_5_2
  | 5, 3 => exact cp_5_3 | 5, 4 => exact cp_5_4 | 5, 5 => exact cp_5_5
  | 6, 0 => exact cp_6_0 | 6, 1 => exact cp_6_1 | 6, 2 => exact cp_6_2
  | 6, 3 => exact cp_6_3 | 6, 4 => exact cp_6_4 | 6, 5 => exact cp_6_5
  | 7, 0 => exact cp_7_0 | 7, 1 => exact cp_7_1 | 7, 2 => exact cp_7_2
  | 7, 3 => exact cp_7_3 | 7, 4 => exact cp_7_4 | 7, 5 => exact cp_7_5
  | _ + 8, _ => omega
  | _, _ + 6 => omega

-- Algebraic lemmas connecting the Int equation to the Nat check

private theorem pent_even (c : Int) : 2 ∣ c * (3 * c + 1) := by
  have h := Int.emod_two_eq c
  rcases h with h0 | h1
  · refine ⟨(c / 2) * (3 * c + 1), ?_⟩
    have hc : c = 2 * (c / 2) := by omega
    conv => lhs; arg 1; rw [hc]
    rw [Int.mul_assoc]
  · refine ⟨c * ((3 * c + 1) / 2), ?_⟩
    have hc : 3 * c + 1 = 2 * ((3 * c + 1) / 2) := by omega
    conv => lhs; arg 2; rw [hc]
    rw [Int.mul_left_comm]

private theorem nonag3_even (d : Int) : 2 ∣ d * (7 * d + 3) := by
  have h := Int.emod_two_eq d
  rcases h with h0 | h1
  · refine ⟨(d / 2) * (7 * d + 3), ?_⟩
    have hd : d = 2 * (d / 2) := by omega
    conv => lhs; arg 1; rw [hd]
    rw [Int.mul_assoc]
  · refine ⟨d * ((7 * d + 3) / 2), ?_⟩
    have hd : 7 * d + 3 = 2 * ((7 * d + 3) / 2) := by omega
    conv => lhs; arg 2; rw [hd]
    rw [Int.mul_left_comm]

private theorem pent_nonneg (c : Int) : 0 ≤ c * (3 * c + 1) := by
  by_cases hc : 0 ≤ c
  · exact Int.mul_nonneg hc (by omega)
  · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)

private theorem nonag3_nonneg (d : Int) : 0 ≤ d * (7 * d + 3) := by
  by_cases hd : 0 ≤ d
  · exact Int.mul_nonneg hd (by omega)
  · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)

private theorem pow3_gt_of_ge8 {a : Nat} (ha : 8 ≤ a) : 2766 < 3 ^ a := by
  have h1 : 3 ^ 8 ≤ 3 ^ a := Nat.pow_le_pow_right (by decide) ha
  have h2 : 2766 < 3 ^ 8 := by decide
  omega

private theorem pow4_gt_of_ge6 {b : Nat} (hb : 6 ≤ b) : 2766 < 4 ^ b := by
  have h1 : 4 ^ 6 ≤ 4 ^ b := Nat.pow_le_pow_right (by decide) hb
  have h2 : 2766 < 4 ^ 6 := by decide
  omega

/-- Main counterexample theorem: 7654105 has no representation of the conjectured form. -/
theorem no_representation_7654105 :
    ∀ (a b : Nat) (c d : Int),
      ((3 ^ a * 4 ^ b : Int) ^ 2) + c * (3 * c + 1) / 2 + d * (7 * d + 3) / 2 ≠ (targetN : Int) := by
  intro a b c d heq
  -- Clear divisions by 2 using evenness
  have hpc : 2 * (c * (3 * c + 1) / 2) = c * (3 * c + 1) := by
    rcases pent_even c with ⟨k, hk⟩
    rw [hk, Int.mul_ediv_cancel_left k (by decide)]
  have hqd : 2 * (d * (7 * d + 3) / 2) = d * (7 * d + 3) := by
    rcases nonag3_even d with ⟨k, hk⟩
    rw [hk, Int.mul_ediv_cancel_left k (by decide)]
  have hpc_nn : 0 ≤ c * (3 * c + 1) / 2 := by
    have := pent_nonneg c; omega
  have hqd_nn : 0 ≤ d * (7 * d + 3) / 2 := by
    have := nonag3_nonneg d; omega
  -- Bound s = (3^a * 4^b)^2 ≤ targetN
  let sNat : Nat := (3 ^ a * 4 ^ b) ^ 2
  have hs_cast : ((3 ^ a * 4 ^ b : Int) ^ 2) = (sNat : Int) := by
    simp [sNat]
  have hs_le : sNat ≤ targetN := by omega
  -- Bound a < 8 and b < 6
  have hprod_le : 3 ^ a * 4 ^ b ≤ 2766 := by
    by_cases hle : 3 ^ a * 4 ^ b ≤ 2766
    · exact hle
    · have h1 : 2767 ≤ 3 ^ a * 4 ^ b := by omega
      have h2 : 2767 * 2767 ≤ (3 ^ a * 4 ^ b) * (3 ^ a * 4 ^ b) := Nat.mul_le_mul h1 h1
      have h3 : sNat = (3 ^ a * 4 ^ b) * (3 ^ a * 4 ^ b) := Nat.pow_two _
      dsimp [targetN] at hs_le
      omega
  have ha : a < 8 := by
    by_cases hlt : a < 8
    · exact hlt
    · have h1 : 2766 < 3 ^ a := pow3_gt_of_ge8 (by omega)
      have h2 : 1 ≤ 4 ^ b := Nat.one_le_pow b 4 (by decide)
      have h3 : 3 ^ a * 1 ≤ 3 ^ a * 4 ^ b := Nat.mul_le_mul_left _ h2
      omega
  have hb : b < 6 := by
    by_cases hlt : b < 6
    · exact hlt
    · have h1 : 2766 < 4 ^ b := pow4_gt_of_ge6 (by omega)
      have h2 : 1 ≤ 3 ^ a := Nat.one_le_pow a 3 (by decide)
      have h3 : 1 * 4 ^ b ≤ 3 ^ a * 4 ^ b := Nat.mul_le_mul_right _ h2
      omega
  -- Extract the verified checkPow2 for (a, b)
  have hpair : checkPair a b = true := all_pairs_verified a b ha hb
  unfold checkPair at hpair
  have hs_le' : (3 ^ a * 4 ^ b) ^ 2 ≤ targetN := hs_le
  simp only [hs_le', ↓reduceIte] at hpair
  -- Convert (6*c + 1)^2 = 24 * (c*(3*c+1)/2) + 1 into a Nat square
  let kNat : Nat := (6 * c + 1).natAbs
  have hk_sq : (kNat : Int) * (kNat : Int) = (6 * c + 1) * (6 * c + 1) := by
    dsimp [kNat]
    exact Int.natAbs_mul_self
  have hpent_id : (6 * c + 1) * (6 * c + 1) = 24 * (c * (3 * c + 1) / 2) + 1 := by
    have h1 : (6 * c + 1) * (6 * c + 1) = 36 * (c * c) + 12 * c + 1 := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add]
      have h66 : (6 * c) * (6 * c) = 36 * (c * c) := by
        rw [Int.mul_assoc, Int.mul_left_comm c 6 c, ← Int.mul_assoc]; omega
      omega
    have h2 : 12 * (c * (3 * c + 1)) + 1 = 36 * (c * c) + 12 * c + 1 := by
      rw [Int.mul_add, Int.mul_add]
      have h12 : 12 * (c * (3 * c)) = 36 * (c * c) := by
        rw [Int.mul_left_comm c 3 c, ← Int.mul_assoc]; omega
      omega
    omega
  -- Split on d ≥ 0 vs d < 0
  cases d with
  | ofNat u =>
    have hq_eq : (Int.ofNat u) * (7 * (Int.ofNat u) + 3) / 2 = (qPos u : Int) := by
      dsimp [qPos]
    have hq_le : qPos u ≤ targetN - sNat := by omega
    have hu_lt : u < 2 ^ 11 := by
      by_cases hlt : u < 2 ^ 11
      · exact hlt
      · have h1 : 1480 ≤ u := by omega
        have h2 : 1480 * (7 * 1480 + 3) ≤ u * (7 * u + 3) :=
          Nat.mul_le_mul h1 (by omega)
        have h3 : qPos 1480 ≤ qPos u := Nat.div_le_div_right h2
        have h4 : targetN < qPos 1480 := by decide
        omega
    have hu_check := checkPow2_sound (targetN - sNat) 11 0 hpair u (Nat.zero_le u) (by omega)
    have hrem : (c * (3 * c + 1) / 2) = ((targetN - sNat - qPos u : Nat) : Int) := by omega
    have hk_eq : kNat * kNat = 24 * (targetN - sNat - qPos u) + 1 := by
      have : ((kNat * kNat : Nat) : Int) = ((24 * (targetN - sNat - qPos u) + 1 : Nat) : Int) := by
        rw [Int.natCast_mul, hk_sq, hpent_id, hrem, Int.natCast_add, Int.natCast_mul]
        rfl
      exact Int.ofNat.inj this
    exact (checkU_sound _ _ hu_check).1 hq_le kNat hk_eq
  | negSucc u =>
    have hq_eq : (Int.negSucc u) * (7 * (Int.negSucc u) + 3) / 2 = (qNeg u : Int) := by
      dsimp [qNeg]
      have h1 : (Int.negSucc u) * (7 * (Int.negSucc u) + 3) = (((u + 1) * (7 * u + 4) : Nat) : Int) := by
        have hns : Int.negSucc u = -((u + 1 : Nat) : Int) := rfl
        rw [hns]
        have h7 : 7 * (-((u + 1 : Nat) : Int)) + 3 = -((7 * u + 4 : Nat) : Int) := by omega
        rw [h7, Int.neg_mul_neg, ← Int.natCast_mul]
      rw [h1]
      rfl
    have hq_le : qNeg u ≤ targetN - sNat := by omega
    have hu_lt : u < 2 ^ 11 := by
      by_cases hlt : u < 2 ^ 11
      · exact hlt
      · have h1 : 1480 ≤ u := by omega
        have h2 : (1480 + 1) * (7 * 1480 + 4) ≤ (u + 1) * (7 * u + 4) :=
          Nat.mul_le_mul (by omega) (by omega)
        have h3 : qNeg 1480 ≤ qNeg u := Nat.div_le_div_right h2
        have h4 : targetN < qNeg 1480 := by decide
        omega
    have hu_check := checkPow2_sound (targetN - sNat) 11 0 hpair u (Nat.zero_le u) (by omega)
    have hrem : (c * (3 * c + 1) / 2) = ((targetN - sNat - qNeg u : Nat) : Int) := by omega
    have hk_eq : kNat * kNat = 24 * (targetN - sNat - qNeg u) + 1 := by
      have : ((kNat * kNat : Nat) : Int) = ((24 * (targetN - sNat - qNeg u) + 1 : Nat) : Int) := by
        rw [Int.natCast_mul, hk_sq, hpent_id, hrem, Int.natCast_add, Int.natCast_mul]
        rfl
      exact Int.ofNat.inj this
    exact (checkU_sound _ _ hu_check).2 hq_le kNat hk_eq

/-- Refutation of OEIS A308644 Conjecture 2 (r = 3). -/
theorem a308644_conj2_r3_false :
    ¬ (∀ n : Nat, 0 < n →
      ∃ (a b : Nat) (c d : Int),
        ((3 ^ a * 4 ^ b : Int) ^ 2) + c * (3 * c + 1) / 2 + d * (7 * d + 3) / 2 = (n : Int)) := by
  intro hconj
  rcases hconj targetN (by decide) with ⟨a, b, c, d, heq⟩
  exact no_representation_7654105 a b c d heq

end A308644Disproof

#print axioms A308644Disproof.a308644_conj2_r3_false
