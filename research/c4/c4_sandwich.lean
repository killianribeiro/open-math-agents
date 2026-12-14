import Mathlib

/-! Prover C4: credit accounting for
CollatzConjecture.collatz_conjecture.R2.H2.R1.H3.R2.H2.R1.H2.
collatzStep is copied verbatim from FormalConjectures/Wikipedia/CollatzConjecture.lean
(the module's .olean is not built locally). -/

namespace CollatzConjecture
def collatzStep (n : ℕ) : ℕ :=
  if Even n then n / 2 else 3 * n + 1
end CollatzConjecture

open CollatzConjecture

namespace C4

/-- number of even entries among the first m orbit values of x -/
def E (x m : ℕ) : ℕ := ((Finset.range m).filter (fun i => collatzStep^[i] x % 2 = 0)).card

theorem E_succ (x m : ℕ) :
    E x (m + 1) = E x m + (if collatzStep^[m] x % 2 = 0 then 1 else 0) := by
  simp only [E, Finset.card_filter, Finset.sum_range_succ]

theorem E_le (x m : ℕ) : E x m ≤ m := by
  unfold E
  exact (Finset.card_filter_le _ _).trans (by simp)

theorem step_even {n : ℕ} (h : n % 2 = 0) : collatzStep n = n / 2 :=
  if_pos (Nat.even_iff.mpr h)

theorem step_odd {n : ℕ} (h : n % 2 = 1) : collatzStep n = 3 * n + 1 :=
  if_neg (by rw [Nat.even_iff]; omega)

/-! ## Part A: Collatz (reaching 1) implies the H2 conclusion -/

theorem cyc (x k j : ℕ) (h : collatzStep^[k] x = 1) : collatzStep^[k + 3 * j] x = 1 := by
  induction j with
  | zero => simpa using h
  | succ j ih =>
    rw [show k + 3 * (j + 1) = 3 + (k + 3 * j) by ring, Function.iterate_add_apply, ih]
    decide

theorem E_cycle (x k j : ℕ) (h : collatzStep^[k] x = 1) : 2 * j ≤ E x (k + 3 * j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h0 := cyc x k j h
    have h1 : collatzStep^[k + 3 * j + 1] x = 4 := by
      rw [Nat.add_comm _ 1, Function.iterate_add_apply, h0]; decide
    have h2 : collatzStep^[k + 3 * j + 2] x = 2 := by
      rw [Nat.add_comm _ 2, Function.iterate_add_apply, h0]; decide
    rw [show k + 3 * (j + 1) = k + 3 * j + 2 + 1 by ring, E_succ, E_succ, E_succ, h0, h1, h2]
    simp only [Nat.reduceMod]
    split_ifs <;> omega

/-- If the orbit of x reaches 1, the H2 conclusion holds for x
(the cycle 1 → 4 → 2 → 1 earns 44·2 − 27·3 = +7 per lap). -/
theorem tail_of_reaches_one (x : ℕ) (h : ∃ k, collatzStep^[k] x = 1) :
    ∃ m, 27 * m + 10 ≤ 44 * E x m := by
  obtain ⟨k, hk⟩ := h
  refine ⟨k + 3 * (27 * k + 10), ?_⟩
  have := E_cycle x k (27 * k + 10) hk
  omega

/-! ## Part B: the H2 conclusion forces a drop below the start (finite stopping time) -/

/-- multiplicative invariant: N^O · 2^E · x_m ≤ (3N+1)^O · x while all values stay ≥ N -/
theorem invariant (x N : ℕ) : ∀ m, (∀ i < m, N ≤ collatzStep^[i] x) →
    N ^ (m - E x m) * 2 ^ (E x m) * collatzStep^[m] x ≤ (3 * N + 1) ^ (m - E x m) * x := by
  intro m
  induction m with
  | zero => intro _; simp [E]
  | succ m ih =>
    intro hall
    have ih' := ih (fun i hi => hall i (by omega))
    have hN := hall m (by omega)
    have hEm := E_le x m
    rw [E_succ, Function.iterate_succ_apply']
    set y := collatzStep^[m] x with hy
    rcases Nat.mod_two_eq_zero_or_one y with hp | hp
    · rw [if_pos hp, step_even hp, show m + 1 - (E x m + 1) = m - E x m by omega]
      have : 2 * (y / 2) = y := by omega
      calc N ^ (m - E x m) * 2 ^ (E x m + 1) * (y / 2)
          = N ^ (m - E x m) * 2 ^ (E x m) * (2 * (y / 2)) := by ring
        _ = N ^ (m - E x m) * 2 ^ (E x m) * y := by rw [this]
        _ ≤ _ := ih'
    · rw [if_neg (by omega), step_odd hp, show m + 1 - (E x m + 0) = (m - E x m) + 1 by omega,
        Nat.add_zero]
      have hloc : N * (3 * y + 1) ≤ (3 * N + 1) * y := by nlinarith
      calc N ^ (m - E x m + 1) * 2 ^ (E x m) * (3 * y + 1)
          = (N ^ (m - E x m) * 2 ^ (E x m)) * (N * (3 * y + 1)) := by ring
        _ ≤ (N ^ (m - E x m) * 2 ^ (E x m)) * ((3 * N + 1) * y) := Nat.mul_le_mul_left _ hloc
        _ = (N ^ (m - E x m) * 2 ^ (E x m) * y) * (3 * N + 1) := by ring
        _ ≤ ((3 * N + 1) ^ (m - E x m) * x) * (3 * N + 1) := Nat.mul_le_mul_right _ ih'
        _ = _ := by ring

theorem key_ineq (n : ℕ) (hn : 1000 ≤ n) : (3 * n + 1) ^ 17 < 2 ^ 27 * n ^ 17 := by
  have h1 : (3 * n + 1) * 1000 ≤ 3001 * n := by omega
  have h2 : ((3 * n + 1) * 1000) ^ 17 ≤ (3001 * n) ^ 17 := Nat.pow_le_pow_left h1 17
  have h3 : (3001 : ℕ) ^ 17 < 2 ^ 27 * 1000 ^ 17 := by norm_num
  have hpos : 0 < n ^ 17 := by positivity
  rw [mul_pow, mul_pow] at h2
  have h4 : 3001 ^ 17 * n ^ 17 < 2 ^ 27 * 1000 ^ 17 * n ^ 17 := by
    exact Nat.mul_lt_mul_of_pos_right h3 hpos
  have h5 : (3 * n + 1) ^ 17 * 1000 ^ 17 < (2 ^ 27 * n ^ 17) * 1000 ^ 17 := by
    calc (3 * n + 1) ^ 17 * 1000 ^ 17 ≤ 3001 ^ 17 * n ^ 17 := h2
      _ < 2 ^ 27 * 1000 ^ 17 * n ^ 17 := h4
      _ = (2 ^ 27 * n ^ 17) * 1000 ^ 17 := by ring
  exact Nat.lt_of_mul_lt_mul_right h5

/-- If the orbit of y scores 27m+10 ≤ 44·E, then with 2y ≤ 3n+1, n ≥ 1000, some orbit
value among the first m+1 drops below n. -/
theorem drop_of_score (n y m : ℕ) (hn : 1000 ≤ n) (hy : 2 * y ≤ 3 * n + 1)
    (hs : 27 * m + 10 ≤ 44 * E y m) : ∃ i ≤ m, collatzStep^[i] y < n := by
  by_contra hcon
  simp only [not_exists, not_and, not_lt] at hcon
  have hall : ∀ i < m, n ≤ collatzStep^[i] y := fun i hi => hcon i hi.le
  have hinv := invariant y n m hall
  have hxm := hcon m le_rfl
  set e := E y m
  set o := m - e
  have hem : e ≤ m := E_le y m
  have hoe : 27 * o + 10 ≤ 17 * e := by omega
  set a := 2 ^ 27 * n ^ 17
  set b := (3 * n + 1) ^ 17
  have hba : b < a := key_ineq n hn
  have h17 := Nat.pow_le_pow_left hinv 17
  rw [mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul] at h17
  have hL : a ^ o * (2 ^ 10 * n ^ 17) ≤ n ^ (o * 17) * 2 ^ (e * 17) * (collatzStep^[m] y) ^ 17 := by
    have e1 : a ^ o * (2 ^ 10 * n ^ 17) = n ^ (o * 17) * 2 ^ (27 * o + 10) * n ^ 17 := by
      simp only [a, mul_pow, ← pow_mul]; ring
    rw [e1]
    have p1 : 2 ^ (27 * o + 10) ≤ 2 ^ (e * 17) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have p2 : n ^ 17 ≤ (collatzStep^[m] y) ^ 17 := Nat.pow_le_pow_left hxm 17
    exact Nat.mul_le_mul (Nat.mul_le_mul_left _ p1) p2
  have hR : (3 * n + 1) ^ (o * 17) * y ^ 17 ≤ a ^ o * y ^ 17 := by
    rw [pow_mul']
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hba.le o)
  have hc : a ^ o * (2 ^ 10 * n ^ 17) ≤ a ^ o * y ^ 17 := hL.trans (h17.trans hR)
  have hapos : 0 < a ^ o := by positivity
  have hy17 : 2 ^ 10 * n ^ 17 ≤ y ^ 17 := Nat.le_of_mul_le_mul_left hc hapos
  have hy2 : (2 * y) ^ 17 ≤ (3 * n + 1) ^ 17 := Nat.pow_le_pow_left hy 17
  rw [mul_pow] at hy2
  have : a ≤ b := by
    calc a = 2 ^ 17 * (2 ^ 10 * n ^ 17) := by simp only [a]; ring
      _ ≤ 2 ^ 17 * y ^ 17 := Nat.mul_le_mul_left _ hy17
      _ ≤ b := hy2
  omega

/-- The H2 conclusion for an odd n ≥ 1000 gives n a finite stopping time. -/
theorem stopping_of_tail (n : ℕ) (hn : 1000 ≤ n) (hodd : n % 2 = 1)
    (h : ∃ m, 27 * m + 10 ≤ 44 *
      ((Finset.range m).filter (fun i => collatzStep^[i] ((3 * n + 1) / 2) % 2 = 0)).card) :
    ∃ t, collatzStep^[t] n < n := by
  obtain ⟨m, hm⟩ := h
  obtain ⟨i, -, hi⟩ := drop_of_score n ((3 * n + 1) / 2) m hn (by omega) hm
  refine ⟨i + 2, ?_⟩
  have htwo : collatzStep^[2] n = (3 * n + 1) / 2 := by
    show collatzStep (collatzStep n) = (3 * n + 1) / 2
    rw [step_odd hodd, step_even (by omega)]
  rw [Function.iterate_add_apply, htwo]
  exact hi

/-- Conversely the H2 conclusion holds for odd n > 1 whenever the orbit of n reaches 1. -/
theorem tail_of_collatz (n : ℕ) (hodd : n % 2 = 1) (h : ∃ k, collatzStep^[k] n = 1) (hn : 1 < n) :
    ∃ m, 27 * m + 10 ≤ 44 *
      ((Finset.range m).filter (fun i => collatzStep^[i] ((3 * n + 1) / 2) % 2 = 0)).card := by
  obtain ⟨k, hk⟩ := h
  have htwo : collatzStep^[2] n = (3 * n + 1) / 2 := by
    show collatzStep (collatzStep n) = (3 * n + 1) / 2
    rw [step_odd hodd, step_even (by omega)]
  have hk2 : 2 ≤ k := by
    rcases k with _ | _ | k
    · simp at hk; omega
    · rw [Function.iterate_one, step_odd hodd] at hk; omega
    · omega
  apply tail_of_reaches_one
  refine ⟨k - 2, ?_⟩
  rw [← htwo, ← Function.iterate_add_apply, show k - 2 + 2 = k by omega, hk]

end C4

namespace C4

/-- verbatim copy of the leaf statement H2 -/
def H2 : Prop :=
  ∀ n : ℕ, 32768 ≤ n →
    n % 1024 ∈ ([27, 31, 47, 63, 71, 91, 103, 111, 127, 155, 159, 167, 191, 207, 223, 231, 239, 251, 255, 283, 303, 319, 327, 359, 383, 411, 415, 447, 463, 479, 487, 495, 511, 539, 543, 559, 603, 615, 623, 639, 667, 671, 679, 703, 719, 743, 751, 763, 767, 795, 799, 831, 839, 859, 871, 879, 895, 927, 935, 959, 991, 1007, 1019, 1023] : List ℕ) →
    n % 4096 ∉ ([231, 383, 463, 615, 879, 935, 1019, 1087, 1231, 1435, 1647, 1703, 1787, 1823, 1855, 2031, 2203, 2239, 2351, 2587, 2591, 2907, 2975, 3119, 3143, 3295, 3559, 3675, 3911, 4063] : List ℕ) →
    n % 3 ≠ 2 →
    ∃ m : ℕ,
      27 * m + 10 ≤ 44 *
        ((Finset.range m).filter (fun i => collatzStep^[i] ((3 * n + 1) / 2) % 2 = 0)).card

/-- Sandwich, upper side: H2 implies every eligible n has finite stopping time. -/
theorem H2_implies_stopping (h : H2) : ∀ n : ℕ, 32768 ≤ n →
    n % 1024 ∈ ([27, 31, 47, 63, 71, 91, 103, 111, 127, 155, 159, 167, 191, 207, 223, 231, 239, 251, 255, 283, 303, 319, 327, 359, 383, 411, 415, 447, 463, 479, 487, 495, 511, 539, 543, 559, 603, 615, 623, 639, 667, 671, 679, 703, 719, 743, 751, 763, 767, 795, 799, 831, 839, 859, 871, 879, 895, 927, 935, 959, 991, 1007, 1019, 1023] : List ℕ) → n % 4096 ∉ ([231, 383, 463, 615, 879, 935, 1019, 1087, 1231, 1435, 1647, 1703, 1787, 1823, 1855, 2031, 2203, 2239, 2351, 2587, 2591, 2907, 2975, 3119, 3143, 3295, 3559, 3675, 3911, 4063] : List ℕ) → n % 3 ≠ 2 →
    ∃ t, collatzStep^[t] n < n := by
  intro n hn h1 h2 h3
  have hodd : n % 2 = 1 := by
    have := List.all_eq_true.mp (show ([27, 31, 47, 63, 71, 91, 103, 111, 127, 155, 159, 167, 191, 207, 223, 231, 239, 251, 255, 283, 303, 319, 327, 359, 383, 411, 415, 447, 463, 479, 487, 495, 511, 539, 543, 559, 603, 615, 623, 639, 667, 671, 679, 703, 719, 743, 751, 763, 767, 795, 799, 831, 839, 859, 871, 879, 895, 927, 935, 959, 991, 1007, 1019, 1023] : List ℕ).all (fun x => decide (x % 2 = 1)) = true by decide)
      (n % 1024) h1
    have := of_decide_eq_true this
    omega
  exact stopping_of_tail n (by omega) hodd (h n hn h1 h2 h3)

/-- Sandwich, lower side: the Collatz conjecture implies H2. -/
theorem collatz_implies_H2 (hc : ∀ n : ℕ, n > 0 → ∃ m, collatzStep^[m] n = 1) : H2 := by
  intro n hn h1 _ _
  have hodd : n % 2 = 1 := by
    have := List.all_eq_true.mp (show ([27, 31, 47, 63, 71, 91, 103, 111, 127, 155, 159, 167, 191, 207, 223, 231, 239, 251, 255, 283, 303, 319, 327, 359, 383, 411, 415, 447, 463, 479, 487, 495, 511, 539, 543, 559, 603, 615, 623, 639, 667, 671, 679, 703, 719, 743, 751, 763, 767, 795, 799, 831, 839, 859, 871, 879, 895, 927, 935, 959, 991, 1007, 1019, 1023] : List ℕ).all (fun x => decide (x % 2 = 1)) = true by decide)
      (n % 1024) h1
    have := of_decide_eq_true this
    omega
  exact tail_of_collatz n hodd (hc n (by omega)) (by omega)

end C4

#print axioms C4.H2_implies_stopping
#print axioms C4.collatz_implies_H2
