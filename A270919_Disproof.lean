/-
OEIS A270919 — Boundary Disproof of Supercongruence Conjecture (p = 2)

OEIS entry: https://oeis.org/A270919
Definition: a(n) = [x^n] Product_{k>=1} ((1 + x^k) / (1 - x^k))^n.
            (Vaclav Kotesovec, Mar 25 2016)
Conjecture (Peter Bala, Apr 18 2023):
  "the supercongruence a(p) == 2*p + 2 (mod p^2) holds for all primes p."
  (Note: The conjecture in OEIS %C omits an "odd prime" restriction;
   odd primes p = 3..43 satisfy the supercongruence, whereas p = 2 fails.)

Counterexample:
  p = 2 (prime):
  Product_{k>=1} ((1 + x^k)/(1 - x^k))
    = (1 + 2x + 2x^2 + O(x^3)) * (1 + 2x^2 + O(x^3))
    = 1 + 2x + 4x^2 + O(x^3).
  Squaring gives (1 + 2x + 4x^2 + O(x^3))^2 = 1 + 4x + 12x^2 + O(x^3),
  so a(2) = 12.
  However, 2*p + 2 = 6 and p^2 = 4, and 12 ≡ 0 ≢ 2 ≡ 6 (mod 4).

Author: Hirofumi Nakano (formalized with Google Gemini)
Lean version: 4.37.1 (standalone pure Lean 4, zero Mathlib, zero sorry, zero native_decide)
-/

namespace A270919Disproof

/-- Elementary primality predicate in pure Lean 4. -/
def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d, d ∣ p → d = 1 ∨ d = p

theorem two_is_prime : IsPrime 2 := by
  refine ⟨by decide, ?_⟩
  intro d hd
  rcases hd with ⟨k, hk⟩
  have h1 : d ≤ 2 := by
    cases k with
    | zero => simp at hk
    | succ k' =>
      have : d * 1 ≤ d * (k' + 1) := Nat.mul_le_mul_left d (by omega)
      omega
  have hne0 : d ≠ 0 := by
    intro h0; subst h0; simp at hk
  omega

/-- Truncated polynomial multiplication modulo `x^(deg + 1)`.
    Polynomials are represented as coefficient lists `[c_0, c_1, ..., c_deg]`. -/
def polyCoeff (p : List Nat) (i : Nat) : Nat :=
  match p, i with
  | [], _ => 0
  | c :: _, 0 => c
  | _ :: cs, i + 1 => polyCoeff cs i

def polyMulCoeff (p q : List Nat) (i : Nat) : Nat :=
  let rec go (j acc : Nat) : Nat :=
    match j with
    | 0 => acc + polyCoeff p 0 * polyCoeff q i
    | j' + 1 => go j' (acc + polyCoeff p (j' + 1) * polyCoeff q (i - (j' + 1)))
  go i 0

def polyMul (deg : Nat) (p q : List Nat) : List Nat :=
  (List.range (deg + 1)).map (fun i => polyMulCoeff p q i)

def polyPow (deg : Nat) (p : List Nat) : Nat → List Nat
  | 0 => 1 :: List.replicate deg 0
  | k + 1 => polyMul deg (polyPow deg p k) p

/-- Truncated expansion of `(1 + x^k) / (1 - x^k) = 1 + 2*x^k + 2*x^(2k) + ...`
    modulo `x^(deg + 1)` for `k ≥ 1`. -/
def factorK (deg k : Nat) : List Nat :=
  (List.range (deg + 1)).map (fun i =>
    if i == 0 then 1 else if i % k == 0 then 2 else 0)

/-- Truncated product `Product_{k=1..deg} ((1 + x^k) / (1 - x^k))` mod `x^(deg + 1)`.
    Factors with `k > deg` equal `1 + O(x^(deg + 1))` and do not affect degree `≤ deg`. -/
def baseSeries (deg : Nat) : List Nat :=
  let rec go (k : Nat) (acc : List Nat) : List Nat :=
    match k with
    | 0 => acc
    | k' + 1 => go k' (polyMul deg acc (factorK deg (k' + 1)))
  go deg (1 :: List.replicate deg 0)

/-- OEIS A270919(n) = `[x^n] (Product_{k>=1} (1 + x^k)/(1 - x^k))^n`. -/
def a (n : Nat) : Nat :=
  polyCoeff (polyPow n (baseSeries n) n) n

-- Sanity check against OEIS A270919 DATA: 1, 2, 12, 80, 552, 3912
theorem a_data_check :
    a 0 = 1 ∧ a 1 = 2 ∧ a 2 = 12 ∧ a 3 = 80 ∧ a 4 = 552 ∧ a 5 = 3912 := by
  decide

/-- Main Theorem: Disproof of Peter Bala's A270919 supercongruence conjecture
    stated for "all primes p". At `p = 2`, `a(2) = 12` fails
    `a(p) ≡ 2*p + 2 (mod p^2)` since `12 % 4 = 0 ≠ 2 = 6 % 4`. -/
theorem a270919_conjecture_false :
    ∃ p, IsPrime p ∧ a p % (p * p) ≠ (2 * p + 2) % (p * p) := by
  exact ⟨2, two_is_prime, by decide⟩

end A270919Disproof

#print axioms A270919Disproof.a270919_conjecture_false
