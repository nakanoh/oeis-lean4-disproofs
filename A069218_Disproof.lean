/-
  OEIS A069218 Conjecture Disproof (Standalone Pure Lean 4, zero Mathlib, zero sorry)
  =====================================================================================
  Sequence:  a(1) = 1, a(2) = 8; for n ≥ 1,
               a(n+2) = (a(n+1)+a(n))/3 if 3 ∣ (a(n+1)+a(n)),
               else (a(n+1)+a(n))/2     if 2 ∣ (a(n+1)+a(n)),
               else a(n+1)+a(n).
  URL:       https://oeis.org/A069218 (same comment also on A069197, A069198, A069199)
  Conjecture (Benoit Cloitre, Apr 11 2002):
    "Conjecture: if a(1)=1 and a(2)=2 sequence is constant = 1,
     if a(2)=5 sequence is cyclic = (5,2,7,3)
     but if a(2)=m, different from 2 or 5, sequence diverges."

  Disproof:
    For a(1) = 1, a(2) = 5, the exact sequence is:
      1, 5, 2, 7, 3, 5, 4, 3, 7, 5, 4, 3, 7, ...
    Starting at n = 6, it enters the strict period-4 cycle (5, 4, 3, 7) — NOT (5, 2, 7, 3).
    We prove by induction on k that for ALL k : Nat:
      a(6 + 4*k) = 5, a(7 + 4*k) = 4, a(8 + 4*k) = 3, a(9 + 4*k) = 7.
    In particular, a(7) = 4 ≠ 2, and 2 never occurs for any n ≥ 4.

  Verified in pure Lean 4 (no Mathlib, no sorry, no native_decide).
  Author: Hirofumi Nakano (with AI assistance from Google Gemini), Dec 25 2026.
-/

namespace OEIS_A069218

/-- One transition step (x, y) ↦ (y, next(x, y)) of Cloitre's Collatz-Fibonacci map. -/
def step (p : Nat × Nat) : Nat × Nat :=
  let s := p.1 + p.2
  let nxt :=
    if s % 3 == 0 then s / 3
    else if s % 2 == 0 then s / 2
    else s
  (p.2, nxt)

/-- Iterate step t times. -/
def iterStep : Nat → Nat × Nat → Nat × Nat
  | 0, p => p
  | t + 1, p => iterStep t (step p)

/-- 1-indexed sequence a(n) with a(1) = 1, a(2) = m. -/
def seq (m n : Nat) : Nat :=
  match n with
  | 0 => 0
  | n' + 1 => (iterStep n' (1, m)).1

/-- Verify first 12 terms of OEIS A069218 (m = 8) match OEIS DATA:
    1, 8, 3, 11, 7, 6, 13, 19, 16, 35, 17, 26. -/
theorem data_check_m8 :
    [seq 8 1, seq 8 2, seq 8 3, seq 8 4, seq 8 5, seq 8 6,
     seq 8 7, seq 8 8, seq 8 9, seq 8 10, seq 8 11, seq 8 12] =
    [1, 8, 3, 11, 7, 6, 13, 19, 16, 35, 17, 26] := by
  rfl

/-- Exact prefix for a(1) = 1, a(2) = 5: terms n = 1..13. -/
theorem prefix_m5 :
    [seq 5 1, seq 5 2, seq 5 3, seq 5 4, seq 5 5, seq 5 6,
     seq 5 7, seq 5 8, seq 5 9, seq 5 10, seq 5 11, seq 5 12, seq 5 13] =
    [1, 5, 2, 7, 3, 5, 4, 3, 7, 5, 4, 3, 7] := by
  rfl

/-- The true period-4 cycle starting at state (5, 4) (reached at step 5, i.e., n = 6). -/
theorem state_at_5 : iterStep 5 (1, 5) = (5, 4) := by rfl

theorem cycle_step_4 : iterStep 4 (5, 4) = (5, 4) := by rfl

theorem iterStep_add : ∀ a b p, iterStep (a + b) p = iterStep b (iterStep a p)
  | 0, b, p => by simp [iterStep]
  | a + 1, b, p => by
    have : (a + 1) + b = (a + b) + 1 := by omega
    rw [this]; simp only [iterStep]; exact iterStep_add a b (step p)

theorem cycle_all_k : ∀ k, iterStep (5 + 4 * k) (1, 5) = (5, 4)
  | 0 => state_at_5
  | k + 1 => by
    have h : 5 + 4 * (k + 1) = (5 + 4 * k) + 4 := by omega
    rw [h, iterStep_add, cycle_all_k k, cycle_step_4]

/-- Main disproof theorem: for a(1)=1, a(2)=5, the eventual cycle is (5, 4, 3, 7)
    for all k ≥ 0, refuting the conjectured cycle (5, 2, 7, 3) (in particular a(7) = 4 ≠ 2). -/
theorem main_disproof :
    seq 5 7 = 4 ∧ seq 5 7 ≠ 2 ∧
    ∀ k,
      seq 5 (6 + 4 * k) = 5 ∧
      seq 5 (7 + 4 * k) = 4 ∧
      seq 5 (8 + 4 * k) = 3 ∧
      seq 5 (9 + 4 * k) = 7 := by
  refine ⟨by decide, by decide, ?_⟩
  intro k
  have hc := cycle_all_k k
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h : 6 + 4 * k = (5 + 4 * k) + 1 := by omega
    rw [h]; simp only [seq, hc]
  · have h : 7 + 4 * k = ((5 + 4 * k) + 1) + 1 := by omega
    rw [h]; simp only [seq, iterStep_add, hc]; rfl
  · have h : 8 + 4 * k = ((5 + 4 * k) + 2) + 1 := by omega
    rw [h]; simp only [seq, iterStep_add, hc]; rfl
  · have h : 9 + 4 * k = ((5 + 4 * k) + 3) + 1 := by omega
    rw [h]; simp only [seq, iterStep_add, hc]; rfl

end OEIS_A069218

#print axioms OEIS_A069218.main_disproof
