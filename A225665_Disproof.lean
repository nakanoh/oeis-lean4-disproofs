/-
  OEIS A225665 Conjecture Disproof (Standalone Pure Lean 4, zero Mathlib, zero sorry)
  =====================================================================================
  Sequence:  Number of nonrepeating vectors in Clark Kimberling's counting procedure
             starting with the digits of (n base 16).
  URL:       https://oeis.org/A225665
  Conjecture (Clark Kimberling, May 12 2013):
    "Conjecture: if a(n) is odd for only finitely many n."
    (i.e., a(n) is odd for only finitely many n.)

  Disproof (Universal Infinite Family Theorem):
    For EVERY k ≥ 3, n = 16^k has base-16 digit vector [1, 0, ..., 0] (k zeros).
    We prove formally by induction on k that:
      - H(0) = 1 :: replicate k 0
      - H(1) = [k, 1]
      - H(2*j + 3) = [k - 1 - j, 2] for all 0 ≤ j ≤ k - 3
      - H(2*k - 3) = [2, 2] = H(2*k + 3) (entering the standard 6-cycle),
      - No earlier vector H(t) (t < 2*k - 3) lies in the 6-cycle.
    Hence a(16^k) = 2*k - 3 (which is ODD) for EVERY k ≥ 3, proving there are
    infinitely many n with a(n) odd.

  Verified in pure Lean 4 (no Mathlib, no sorry, no native_decide).
  Author: Hirofumi Nakano (with AI assistance from Google Gemini), Dec 25 2026.
-/

namespace OEIS_A225665

def listMax : List Nat → Nat
  | [] => 0
  | x :: xs => max x (listMax xs)

def countOcc (k : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => (if x == k then 1 else 0) + countOcc k xs

def countStep (s : List Nat) : List Nat :=
  let m := listMax s
  (List.range (m + 1)).map (fun k => countOcc k s)

def iterStep : Nat → List Nat → List Nat
  | 0, s => s
  | t + 1, s => iterStep t (countStep s)

def digitsOfPow16 (k : Nat) : List Nat := 1 :: List.replicate k 0

def fromDigits16 (ds : List Nat) : Nat :=
  ds.foldl (fun acc d => acc * 16 + d) 0

theorem foldl_zero_pow16 (k : Nat) : ∀ acc,
    (List.replicate k 0).foldl (fun a d => a * 16 + d) acc = acc * 16 ^ k := by
  induction k with
  | zero => intro acc; simp
  | succ k ih =>
    intro acc
    simp only [List.replicate_succ, List.foldl_cons, Nat.add_zero]
    rw [ih (acc * 16), Nat.pow_succ, Nat.mul_assoc]
    have : 16 * 16 ^ k = 16 ^ k * 16 := Nat.mul_comm 16 (16 ^ k)
    rw [this]

theorem fromDigits16_pow16 (k : Nat) : fromDigits16 (digitsOfPow16 k) = 16 ^ k := by
  simp only [fromDigits16, digitsOfPow16, List.foldl_cons, Nat.zero_mul, Nat.zero_add]
  rw [foldl_zero_pow16, Nat.one_mul]

theorem listMax_replicate_zero : ∀ k, listMax (List.replicate k 0) = 0
  | 0 => rfl
  | k + 1 => by simp [List.replicate_succ, listMax, listMax_replicate_zero k]

theorem countOcc_replicate_zero (t : Nat) : ∀ k,
    countOcc t (List.replicate k 0) = if t = 0 then k else 0
  | 0 => by simp [countOcc]
  | k + 1 => by
    simp only [List.replicate_succ, countOcc, countOcc_replicate_zero t k]
    by_cases ht : t = 0
    · subst ht; simp; omega
    · have hne : (0 == t) = false := by
        cases t with
        | zero => contradiction
        | succ _ => rfl
      simp [hne, ht]

theorem step_pow16 (k : Nat) : countStep (digitsOfPow16 k) = [k, 1] := by
  simp only [countStep, digitsOfPow16, listMax, listMax_replicate_zero]
  have hm : max 1 0 = 1 := rfl
  rw [hm]
  simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append,
             List.map_cons, List.map_nil, countOcc, countOcc_replicate_zero]
  simp

theorem countOcc_append (t : Nat) : ∀ l1 l2, countOcc t (l1 ++ l2) = countOcc t l1 + countOcc t l2
  | [], _ => by simp [countOcc]
  | x :: xs, l2 => by simp [countOcc, countOcc_append t xs l2, Nat.add_assoc]

theorem listMax_append : ∀ l1 l2, listMax (l1 ++ l2) = max (listMax l1) (listMax l2)
  | [], _ => by simp [listMax]
  | x :: xs, l2 => by simp [listMax, listMax_append xs l2, Nat.max_assoc]

def indicator2 (a b x : Nat) : Nat :=
  (if b == x then 1 else 0) + (if a == x then 1 else 0)

theorem countOcc_indicator2 (a b : Nat) (hab : a < b) :
    ∀ m,
      countOcc 0 ((List.range m).map (indicator2 a b)) =
        m - (if a < m then 1 else 0) - (if b < m then 1 else 0) ∧
      countOcc 1 ((List.range m).map (indicator2 a b)) =
        (if a < m then 1 else 0) + (if b < m then 1 else 0) ∧
      listMax ((List.range m).map (indicator2 a b)) =
        (if a < m ∨ b < m then 1 else 0) := by
  intro m
  induction m with
  | zero => simp [countOcc, listMax]
  | succ m ih =>
    rcases ih with ⟨ih0, ih1, ihm⟩
    have hmap : (List.range (m + 1)).map (indicator2 a b) =
        (List.range m).map (indicator2 a b) ++ [indicator2 a b m] := by
      rw [List.range_succ, List.map_append, List.map_cons, List.map_nil]
    rw [hmap, countOcc_append, countOcc_append, listMax_append, ih0, ih1, ihm]
    by_cases hbm : b = m
    · subst hbm
      have hval : indicator2 a b b = 1 := by
        have hne : (a == b) = false := beq_false_of_ne (by omega)
        simp [indicator2, hne]
      rw [hval]
      have h0 : countOcc 0 [1] = 0 := rfl
      have h1 : countOcc 1 [1] = 1 := rfl
      have hm : listMax [1] = 1 := rfl
      rw [h0, h1, hm]
      have ha1 : a < b := hab
      have ha2 : a < b + 1 := by omega
      have hb1 : ¬ (b < b) := by omega
      have hb2 : b < b + 1 := by omega
      simp [ha1, ha2, hb1, hb2]
    · by_cases ham : a = m
      · subst ham
        have hval : indicator2 a b a = 1 := by
          have hne : (b == a) = false := beq_false_of_ne (by omega)
          simp [indicator2, hne]
        rw [hval]
        have h0 : countOcc 0 [1] = 0 := rfl
        have h1 : countOcc 1 [1] = 1 := rfl
        have hm : listMax [1] = 1 := rfl
        rw [h0, h1, hm]
        have ha1 : ¬ (a < a) := by omega
        have ha2 : a < a + 1 := by omega
        have hb1 : ¬ (b < a) := by omega
        have hb2 : ¬ (b < a + 1) := by omega
        simp [ha1, ha2, hb1, hb2]
      · have hval : indicator2 a b m = 0 := by
          have hne1 : (b == m) = false := beq_false_of_ne hbm
          have hne2 : (a == m) = false := beq_false_of_ne ham
          simp [indicator2, hne1, hne2]
        rw [hval]
        have h0 : countOcc 0 [0] = 1 := rfl
        have h1 : countOcc 1 [0] = 0 := rfl
        have hm : listMax [0] = 0 := rfl
        rw [h0, h1, hm]
        have ha_iff : (a < m + 1) ↔ (a < m) := by omega
        have hb_iff : (b < m + 1) ↔ (b < m) := by omega
        simp only [ha_iff, hb_iff, Nat.add_zero, Nat.max_zero]
        refine ⟨?_, trivial, trivial⟩
        by_cases ha : a < m <;> by_cases hb : b < m <;> simp [ha, hb] <;> omega

theorem two_step_pair (a b : Nat) (hab : a < b) :
    countStep (countStep [b, a]) = [b - 1, 2] := by
  have hmax : listMax [b, a] = b := by
    simp only [listMax, Nat.max_zero]
    omega
  have h1 : countStep [b, a] = (List.range (b + 1)).map (indicator2 a b) := by
    simp only [countStep, hmax, countOcc, Nat.add_zero]; rfl
  rw [h1]
  have hinfo := countOcc_indicator2 a b hab (b + 1)
  have ha : a < b + 1 := by omega
  have hb : b < b + 1 := by omega
  rcases hinfo with ⟨h0, h1', hm⟩
  simp only [ha, hb, ite_true, true_or] at h0 h1' hm
  have hstep : countStep ((List.range (b + 1)).map (indicator2 a b)) =
      [countOcc 0 ((List.range (b + 1)).map (indicator2 a b)),
       countOcc 1 ((List.range (b + 1)).map (indicator2 a b))] := by
    simp only [countStep, hm]
    rfl
  rw [hstep, h0, h1']
  have : b + 1 - 1 - 1 = b - 1 := by omega
  rw [this]

theorem iterStep_add : ∀ a b s, iterStep (a + b) s = iterStep b (iterStep a s)
  | 0, b, s => by simp [iterStep]
  | a + 1, b, s => by
    have : (a + 1) + b = (a + b) + 1 := by omega
    rw [this]; simp only [iterStep]; exact iterStep_add a b (countStep s)

theorem iter_pair_down : ∀ j m, 2 + j ≤ m → iterStep (2 * j) [m, 2] = [m - j, 2]
  | 0, m, _ => by simp [iterStep]
  | j + 1, m, h => by
    have hgt : 2 < m := by omega
    have hsplit : 2 * (j + 1) = 2 + 2 * j := by omega
    rw [hsplit, iterStep_add]
    have h2 : iterStep 2 [m, 2] = countStep (countStep [m, 2]) := rfl
    rw [h2, two_step_pair 2 m hgt, iter_pair_down j (m - 1) (by omega)]
    congr 1; omega

theorem iter_pow16_reaches_22 (k : Nat) (hk : 3 ≤ k) :
    iterStep (2 * k - 3) (digitsOfPow16 k) = [2, 2] := by
  have hsplit : 2 * k - 3 = 3 + 2 * (k - 3) := by omega
  rw [hsplit, iterStep_add]
  have h3 : iterStep 3 (digitsOfPow16 k) = [k - 1, 2] := by
    simp only [iterStep]
    rw [step_pow16, two_step_pair 1 k (by omega)]
  rw [h3, iter_pair_down (k - 3) (k - 1) (by omega)]
  congr 1; omega

theorem cycle_6 : iterStep 6 [2, 2] = [2, 2] := by decide

theorem iter_pow16_odd_step (k j : Nat) (hk : 3 ≤ k) (hj : j < k - 3) :
    iterStep (2 * j + 3) (digitsOfPow16 k) = [k - 1 - j, 2] := by
  have hcomm : 2 * j + 3 = 3 + 2 * j := by omega
  rw [hcomm, iterStep_add]
  have h3 : iterStep 3 (digitsOfPow16 k) = [k - 1, 2] := by
    simp only [iterStep]
    rw [step_pow16, two_step_pair 1 k (by omega)]
  rw [h3, iter_pair_down j (k - 1) (by omega)]

theorem getLast_replicate_zero : ∀ k, (0 :: List.replicate k 0).getLast? = some 0
  | 0 => rfl
  | k + 1 => by
    simp only [List.replicate_succ, List.getLast?_cons_cons]
    exact getLast_replicate_zero k

theorem preperiod_signature (k : Nat) (hk : 3 ≤ k) :
    iterStep (2 * k - 3) (digitsOfPow16 k) = [2, 2] ∧
    iterStep (2 * k + 3) (digitsOfPow16 k) = [2, 2] ∧
    (∀ t, t < 2 * k - 3 →
      iterStep t (digitsOfPow16 k) ∉
        [[2, 2], [0, 0, 2], [2, 0, 1], [1, 1, 1], [0, 3], [1, 0, 0, 1]]) ∧
    (2 * k - 3) % 2 = 1 := by
  have hreach := iter_pow16_reaches_22 k hk
  refine ⟨hreach, ?_, ?_, by omega⟩
  · have hsum : 2 * k + 3 = (2 * k - 3) + 6 := by omega
    rw [hsum, iterStep_add, hreach]
    exact cycle_6
  · intro t ht
    by_cases ht0 : t = 0
    · subst ht0
      simp only [iterStep, digitsOfPow16, List.mem_cons, List.not_mem_nil, or_false]
      intro hmem
      rcases hmem with h | h | h | h | h | h
      · have := congrArg List.length h; simp at this; omega
      · have := congrArg List.head? h; simp at this
      · have := congrArg List.head? h; simp at this
      · have := congrArg List.length h; simp at this; omega
      · have := congrArg List.head? h; simp at this
      · have hlast := congrArg List.getLast? h
        cases k with
        | zero => omega
        | succ k' =>
          simp only [List.replicate_succ, List.getLast?_cons_cons] at hlast
          rw [getLast_replicate_zero] at hlast
          simp at hlast
    · by_cases ht1 : t = 1
      · subst ht1
        simp only [iterStep, step_pow16, List.mem_cons, List.not_mem_nil, or_false]
        intro hmem
        rcases hmem with h | h | h | h | h | h <;> (have := congrArg List.head? h; simp at this; omega)
      · by_cases ht2 : t = 2
        · subst ht2
          have hstep2 : iterStep 2 (digitsOfPow16 k) = countStep [k, 1] := by
            simp only [iterStep, step_pow16]
          rw [hstep2]
          have hlen : (countStep [k, 1]).length = k + 1 := by
            simp only [countStep, listMax, Nat.max_zero]
            have : max k 1 = k := by omega
            rw [this]; simp
          have hhead : (countStep [k, 1]).head? = some 0 := by
            simp only [countStep, listMax, Nat.max_zero]
            have : max k 1 = k := by omega
            rw [this]
            have hocc0 : countOcc 0 [k, 1] = 0 := by
              have hk0 : (k == 0) = false := beq_false_of_ne (by omega)
              simp [countOcc, hk0]
            cases k with
            | zero => omega
            | succ k' =>
              simp only [List.range_succ_eq_map, List.map_cons, List.head?_cons]
              exact congrArg some hocc0
          simp only [List.mem_cons, List.not_mem_nil, or_false]
          intro hmem
          rcases hmem with h | h | h | h | h | h
          · rw [h] at hlen; simp at hlen; omega
          · rw [h] at hlen; simp at hlen; omega
          · rw [h] at hlen; simp at hlen; omega
          · rw [h] at hlen; simp at hlen; omega
          · rw [h] at hlen; simp at hlen; omega
          · rw [h] at hhead; simp at hhead
        · by_cases hodd : t % 2 = 1
          · let j := (t - 3) / 2
            have ht_eq : t = 2 * j + 3 := by omega
            have hj : j < k - 3 := by omega
            rw [ht_eq, iter_pow16_odd_step k j hk hj]
            simp only [List.mem_cons, List.not_mem_nil, or_false]
            intro hmem
            rcases hmem with h | h | h | h | h | h <;> (have := congrArg List.head? h; simp at this; omega)
          · let j := (t - 4) / 2
            have ht_eq : t = (2 * j + 3) + 1 := by omega
            have hj : j < k - 3 := by omega
            have hstep : iterStep t (digitsOfPow16 k) = countStep [k - 1 - j, 2] := by
              rw [ht_eq, iterStep_add, iter_pow16_odd_step k j hk hj]
              rfl
            rw [hstep]
            have hm_ge : 3 ≤ k - 1 - j := by omega
            have hlen : (countStep [k - 1 - j, 2]).length = k - j := by
              simp only [countStep, listMax, Nat.max_zero]
              have : max (k - 1 - j) 2 = k - 1 - j := by omega
              rw [this]; simp; omega
            have hhead : (countStep [k - 1 - j, 2]).head? = some 0 := by
              simp only [countStep, listMax, Nat.max_zero]
              have : max (k - 1 - j) 2 = k - 1 - j := by omega
              rw [this]
              have hocc0 : countOcc 0 [k - 1 - j, 2] = 0 := by
                have hne : (k - 1 - j == 0) = false := beq_false_of_ne (by omega)
                simp [countOcc, hne]
              cases hval : k - 1 - j with
              | zero => omega
              | succ m' =>
                simp only [List.range_succ_eq_map, List.map_cons, List.head?_cons]
                rw [← hval, hocc0]
            simp only [List.mem_cons, List.not_mem_nil, or_false]
            intro hmem
            rcases hmem with h | h | h | h | h | h
            · rw [h] at hlen; simp at hlen; omega
            · rw [h] at hlen; simp at hlen; omega
            · rw [h] at hlen; simp at hlen; omega
            · rw [h] at hlen; simp at hlen; omega
            · rw [h] at hlen; simp at hlen; omega
            · rw [h] at hhead; simp at hhead

theorem main_disproof (N : Nat) :
    ∃ k : Nat,
      3 ≤ k ∧
      N ≤ fromDigits16 (digitsOfPow16 k) ∧
      iterStep (2 * k - 3) (digitsOfPow16 k) = [2, 2] ∧
      iterStep (2 * k + 3) (digitsOfPow16 k) = [2, 2] ∧
      (∀ t, t < 2 * k - 3 →
        iterStep t (digitsOfPow16 k) ∉
          [[2, 2], [0, 0, 2], [2, 0, 1], [1, 1, 1], [0, 3], [1, 0, 0, 1]]) ∧
      (2 * k - 3) % 2 = 1 := by
  refine ⟨max N 3, by omega, ?_, ?_⟩
  · rw [fromDigits16_pow16]
    have hpow : ∀ m, m ≤ 16 ^ m := by
      intro m
      induction m with
      | zero => decide
      | succ m ih =>
        rw [Nat.pow_succ]
        have : 1 ≤ 16 ^ m := Nat.one_le_pow m 16 (by decide)
        omega
    have := hpow (max N 3)
    omega
  · exact preperiod_signature (max N 3) (by omega)

end OEIS_A225665

#print axioms OEIS_A225665.main_disproof
