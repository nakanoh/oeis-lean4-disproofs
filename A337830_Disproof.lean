/-
  OEIS A337830 Conjecture Disproof (Standalone Pure Lean 4, zero Mathlib, zero sorry)
  =====================================================================================
  Sequence:  Odd integers k such that 6^((k-1)/2) + 1 == 0 (mod k*(k-1)/2).
  URL:       https://oeis.org/A337830
  Conjecture (Chai Wah Wu, Oct 07 2020):
    "Conjecture: a(n) == 1 mod 406 for n > 5."

  Disproof:
    k = 10741127108027 is an odd integer satisfying 6^((k-1)/2) + 1 ≡ 0 (mod k*(k-1)/2),
    with k mod 406 = 239 ≠ 1.
    Moreover, we formally verify 6 strictly smaller distinct members of A337830
    (2843, 2390123, 9893003, 16236347, 46353707, 334358459), proving that k occurs
    at index n ≥ 7 > 5 in the strictly increasing sequence A337830.

  Verified in pure Lean 4 (no Mathlib, no sorry, no native_decide).
  Author: Hirofumi Nakano (with AI assistance from Google Gemini), Dec 25 2026.
-/

namespace OEIS_A337830

/-- Defining membership predicate for OEIS A337830. -/
def isMember (k : Nat) : Prop :=
  k % 2 = 1 ∧ (6 ^ ((k - 1) / 2) + 1) % (k * ((k - 1) / 2)) = 0

/-- Structurally recursive binary modular exponentiation (kernel-friendly, no native_decide). -/
def powModAux : Nat → Nat → Nat → Nat → Nat
  | 0,     _, _, m => 1 % m
  | _ + 1, _, 0, m => 1 % m
  | s + 1, b, e, m =>
    let half := powModAux s ((b * b) % m) (e / 2) m
    if e % 2 = 1 then (b * half) % m else half

theorem powModAux_eq : ∀ s b e m, e < 2 ^ s → powModAux s b e m = b ^ e % m
  | 0, b, e, m, h => by
    have he : e = 0 := by simp at h; omega
    subst he
    simp [powModAux]
  | s + 1, b, e, m, h => by
    cases e with
    | zero => simp [powModAux]
    | succ e' =>
      have hdiv : (e' + 1) / 2 < 2 ^ s := by
        have h2 : 2 ^ (s + 1) = 2 ^ s * 2 := Nat.pow_succ 2 s
        omega
      simp only [powModAux]
      rw [powModAux_eq s ((b * b) % m) ((e' + 1) / 2) m hdiv]
      have hsq : ((b * b) % m) ^ ((e' + 1) / 2) % m = (b ^ 2) ^ ((e' + 1) / 2) % m := by
        have hpow : ∀ k x, (x % m) ^ k % m = x ^ k % m := by
          intro k x
          induction k with
          | zero => simp
          | succ k ih =>
            rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_mod, ih, Nat.mod_mod, ← Nat.mul_mod]
        rw [hpow ((e' + 1) / 2) (b * b)]
        have : b * b = b ^ 2 := by rw [Nat.pow_succ, Nat.pow_one]
        rw [this]
      rw [hsq, ← Nat.pow_mul]
      by_cases hodd : (e' + 1) % 2 = 1
      · simp only [hodd, ite_true]
        rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
        have heq : b * b ^ (2 * ((e' + 1) / 2)) = b ^ (e' + 1) := by
          rw [← Nat.pow_succ']
          congr 1
          omega
        rw [heq]
      · simp only [hodd, ite_false]
        have heq : 2 * ((e' + 1) / 2) = e' + 1 := by omega
        rw [heq]

/-- Helper to prove membership via `powModAux` with fuel 48 (2^48 > 2.8 * 10^14). -/
theorem member_of_powMod (k : Nat)
    (hodd : k % 2 = 1)
    (hbound : (k - 1) / 2 < 2 ^ 48)
    (hmod : powModAux 48 6 ((k - 1) / 2) (k * ((k - 1) / 2)) = k * ((k - 1) / 2) - 1)
    (hpos : 1 ≤ k * ((k - 1) / 2)) :
    isMember k := by
  refine ⟨hodd, ?_⟩
  have hpow : 6 ^ ((k - 1) / 2) % (k * ((k - 1) / 2)) = k * ((k - 1) / 2) - 1 := by
    rw [← powModAux_eq 48 6 ((k - 1) / 2) (k * ((k - 1) / 2)) hbound, hmod]
  rw [Nat.add_mod, hpow]
  by_cases h1 : k * ((k - 1) / 2) = 1
  · rw [h1]
  · have hgt : 1 < k * ((k - 1) / 2) := by omega
    rw [Nat.mod_eq_of_lt hgt]
    have hsum : k * ((k - 1) / 2) - 1 + 1 = k * ((k - 1) / 2) := by omega
    rw [hsum, Nat.mod_self]

/-- The counterexample: k = 10741127108027. -/
def kStar : Nat := 10741127108027

theorem kStar_isMember : isMember kStar :=
  member_of_powMod kStar (by decide) (by decide) (by rfl) (by decide)

theorem kStar_mod_406 : kStar % 406 = 239 := by rfl

theorem kStar_ne_1_mod_406 : kStar % 406 ≠ 1 := by decide

/-- Verify 6 strictly smaller distinct members of A337830, proving kStar has index n ≥ 7 > 5. -/
theorem m1_mem : isMember 2843 := member_of_powMod 2843 (by decide) (by decide) (by rfl) (by decide)
theorem m2_mem : isMember 2390123 := member_of_powMod 2390123 (by decide) (by decide) (by rfl) (by decide)
theorem m3_mem : isMember 9893003 := member_of_powMod 9893003 (by decide) (by decide) (by rfl) (by decide)
theorem m4_mem : isMember 16236347 := member_of_powMod 16236347 (by decide) (by decide) (by rfl) (by decide)
theorem m5_mem : isMember 46353707 := member_of_powMod 46353707 (by decide) (by decide) (by rfl) (by decide)
theorem m6_mem : isMember 334358459 := member_of_powMod 334358459 (by decide) (by decide) (by rfl) (by decide)

/-- Main disproof theorem for OEIS A337830. -/
theorem main_disproof :
    isMember kStar ∧
    kStar % 406 ≠ 1 ∧
    (∃ x1 x2 x3 x4 x5 x6 : Nat,
      isMember x1 ∧ isMember x2 ∧ isMember x3 ∧ isMember x4 ∧ isMember x5 ∧ isMember x6 ∧
      x1 < x2 ∧ x2 < x3 ∧ x3 < x4 ∧ x4 < x5 ∧ x5 < x6 ∧ x6 < kStar) :=
  ⟨kStar_isMember, kStar_ne_1_mod_406,
   ⟨2843, 2390123, 9893003, 16236347, 46353707, 334358459,
    m1_mem, m2_mem, m3_mem, m4_mem, m5_mem, m6_mem,
    by decide, by decide, by decide, by decide, by decide, by decide⟩⟩

end OEIS_A337830

#print axioms OEIS_A337830.main_disproof
