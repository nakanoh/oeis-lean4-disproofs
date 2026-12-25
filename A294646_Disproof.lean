/-!
# Formal Disproof of the OEIS A294646 Conjecture

**OEIS Sequence**: [A294646](https://oeis.org/A294646)
`a(n) = (1/2)^(2*n) mod (2*n+1)` for `n ≥ 1`.
Equivalently (OEIS Comments): `a(n)` is the unique `k` with `1 ≤ k ≤ 2*n`
such that `k * 2^(2*n) ≡ 1 (mod 2*n + 1)`.
Since `2 * (n + 1) = (2 * n + 1) + 1 ≡ 1 (mod 2*n + 1)`, the modular inverse
of `2` modulo `2*n + 1` is `n + 1`, so `a(n) = (n + 1)^(2*n) mod (2*n + 1)`.

**Conjecture (OEIS A294646, Robert Israel & Thomas Ordowski, Nov 05 2017)**:
> `Conjecture: a(n) is never 2 or 2*n or 2*n-2.`

(On Dec 20, 2026, Robert Israel proved `a(n)` is never `2` or `2*n`, leaving
the `2*n - 2` case open.)

**Disproof**:
The `2*n - 2` part of the conjecture is **FALSE**.
For `p = 67` and `q = 3 * 2^66 + 1 = 221360928884514619393` (the 11th Thabit
prime of the second kind, A039687(11)), let
  `2*n + 1 = p * q = 14831182235262479499331`,
  `n = 7415591117631239749665`.
Then:
  `a(n) = (n + 1)^(2*n) mod (2*n + 1) = 14831182235262479499328 = 2*n - 2`,
and equivalently:
  `(2*n - 2) * 2^(2*n) ≡ 1 (mod 2*n + 1)`.

**Verification & AI Disclosure**:
Developed with AI assistance (Google Gemini) and independently verified by
the Lean 4 kernel (`v4.37.1`) with zero Mathlib dependencies, zero `sorry`,
zero `native_decide`, zero compiler warnings, and only standard Lean axioms.
-/

namespace OEIS_A294646

/-- Mathematical definition of OEIS A294646:
    `a(n) = (1/2)^(2*n) mod (2*n+1) = (n + 1)^(2*n) mod (2*n + 1)`. -/
def a294646 (n : Nat) : Nat :=
  ((n + 1) ^ (2 * n)) % (2 * n + 1)

/-- Structurally recursive binary modular exponentiation `b^e mod m` (kernel-reducible). -/
def powModAux : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, m => 1 % m
  | fuel + 1, b, e, m =>
    if e == 0 then
      1 % m
    else
      let half := powModAux fuel b (e / 2) m
      let sq := (half * half) % m
      if e % 2 == 0 then sq else (sq * (b % m)) % m

/-- Proof that `powModAux fuel b e m = (b ^ e) % m` whenever `e < 2 ^ fuel`. -/
theorem powModAux_eq : ∀ (fuel b e m : Nat), e < 2 ^ fuel → powModAux fuel b e m = (b ^ e) % m
  | 0, _, e, m, hlt => by
    have he : e = 0 := by omega
    subst he
    simp [powModAux]
  | fuel + 1, b, e, m, hlt => by
    unfold powModAux
    by_cases h0 : e = 0
    · subst h0
      simp
    · have hbe : (e == 0) = false := beq_false_of_ne h0
      simp only [hbe, Bool.false_eq_true, ↓reduceIte]
      have hdiv : e / 2 < 2 ^ fuel := by
        rw [Nat.pow_succ] at hlt
        omega
      rw [powModAux_eq fuel b (e / 2) m hdiv]
      have hsq : ((b ^ (e / 2) % m) * (b ^ (e / 2) % m)) % m = (b ^ (e / 2 + e / 2)) % m := by
        rw [← Nat.mul_mod, ← Nat.pow_add]
      by_cases hpar : e % 2 = 0
      · have hbp : (e % 2 == 0) = true := beq_iff_eq.mpr hpar
        simp only [hbp, ↓reduceIte]
        rw [hsq]
        have heq : e / 2 + e / 2 = e := by omega
        rw [heq]
      · have hbp : (e % 2 == 0) = false := beq_false_of_ne hpar
        simp only [hbp, Bool.false_eq_true, ↓reduceIte]
        rw [hsq, ← Nat.mul_mod]
        have heq : b ^ (e / 2 + e / 2) * b = b ^ e := by
          rw [← Nat.pow_succ]
          congr 1
          omega
        rw [heq]

/-- General bridge linking `a294646 n` to `powModAux` for any `n` and sufficient `fuel`. -/
theorem a294646_eq_powModAux (n fuel : Nat) (h : 2 * n < 2 ^ fuel) :
    a294646 n = powModAux fuel (n + 1) (2 * n) (2 * n + 1) :=
  (powModAux_eq fuel (n + 1) (2 * n) (2 * n + 1) h).symm

/-- Equivalence with the OEIS comment definition:
    `a294646 n * 2^(2*n) ≡ 1 (mod 2*n + 1)` for every `n ≥ 1`. -/
theorem a294646_mul_pow2_mod (n : Nat) (hn : n ≥ 1) :
    (a294646 n * 2 ^ (2 * n)) % (2 * n + 1) = 1 := by
  unfold a294646
  rw [Nat.mod_mul_mod, ← Nat.mul_pow]
  have hbase : ((n + 1) * 2) % (2 * n + 1) = 1 := by
    have h1 : (n + 1) * 2 = (2 * n + 1) + 1 := by omega
    rw [h1, Nat.add_mod_left]
    exact Nat.mod_eq_of_lt (by omega)
  have hpow : ∀ k : Nat, (((n + 1) * 2) ^ k) % (2 * n + 1) = 1 := by
    intro k
    induction k with
    | zero =>
      simp only [Nat.pow_zero]
      exact Nat.mod_eq_of_lt (by omega)
    | succ k ih =>
      rw [Nat.pow_succ, Nat.mul_mod, ih, hbase]
      exact Nat.mod_eq_of_lt (by omega)
  exact hpow (2 * n)

/-- Verify that `powModAux` (and hence `a294646`) matches OEIS A294646 DATA for `n = 1..25`. -/
theorem oeis_data_match :
    (List.range 25).map (fun i => powModAux 10 (i + 2) (2 * (i + 1)) (2 * (i + 1) + 1)) =
    [1, 1, 1, 7, 1, 1, 4, 1, 1, 16, 1, 11, 25, 1, 1, 25, 4, 1, 10, 1, 1, 16, 1, 36, 13] := by
  rfl

/-- The explicit counterexample index `N = (67 * (3 * 2^66 + 1) - 1) / 2`. -/
def counterexampleN : Nat := 7415591117631239749665

/-- Structural factorization of `2 * counterexampleN + 1 = 67 * (3 * 2^66 + 1)`. -/
theorem counterexample_factorization :
    2 * counterexampleN + 1 = 67 * (3 * 2 ^ 66 + 1) := by
  rfl

/-- Bound `2 * counterexampleN < 2 ^ 74` for fuel sufficiency. -/
theorem counterexample_exp_bound : 2 * counterexampleN < 2 ^ 74 := by
  decide

set_option maxRecDepth 4000 in
/-- Kernel-verified computation of `powModAux` at `counterexampleN`. -/
theorem powModAux_counterexample :
    powModAux 74 (counterexampleN + 1) (2 * counterexampleN) (2 * counterexampleN + 1) =
    2 * counterexampleN - 2 := by
  rfl

/-- Exact value of OEIS A294646 at `n = 7415591117631239749665`:
    `a(7415591117631239749665) = 2 * 7415591117631239749665 - 2 = 14831182235262479499328`. -/
theorem a294646_counterexample :
    a294646 counterexampleN = 2 * counterexampleN - 2 :=
  Eq.trans (a294646_eq_powModAux counterexampleN 74 counterexample_exp_bound)
    powModAux_counterexample

/-- Direct verification of the OEIS comment property at `counterexampleN`:
    `(2*N - 2) * 2^(2*N) ≡ 1 (mod 2*N + 1)`. -/
theorem counterexample_inverse_check :
    ((2 * counterexampleN - 2) * 2 ^ (2 * counterexampleN)) % (2 * counterexampleN + 1) = 1 := by
  rw [← a294646_counterexample]
  exact a294646_mul_pow2_mod counterexampleN (by decide)

/-- Main Disproof Theorem (specific `2*n - 2` claim):
    It is FALSE that `a(n) ≠ 2*n - 2` for all `n ≥ 1`. -/
theorem a294646_conjecture_false :
    ¬ (∀ n : Nat, n ≥ 1 → a294646 n ≠ 2 * n - 2) := by
  intro h
  exact h counterexampleN (by decide) a294646_counterexample

/-- Main Disproof Theorem (full OEIS A294646 conjecture):
    It is FALSE that `a(n)` is never `2`, `2*n`, or `2*n - 2` for all `n ≥ 1`. -/
theorem a294646_full_conjecture_false :
    ¬ (∀ n : Nat, n ≥ 1 → a294646 n ≠ 2 ∧ a294646 n ≠ 2 * n ∧ a294646 n ≠ 2 * n - 2) := by
  intro h
  exact (h counterexampleN (by decide)).2.2 a294646_counterexample

#print axioms a294646_counterexample
#print axioms counterexample_inverse_check
#print axioms a294646_conjecture_false
#print axioms a294646_full_conjecture_false

end OEIS_A294646
