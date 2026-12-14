import Mathlib

/-!
C2 (odd-run / halving-run decomposition) helper lemmas for
CollatzConjecture.collatz_conjecture.R2.H2.R1.H3.R2.H2.R1.H2.

All lemmas are stated for an arbitrary f : ℕ → ℕ satisfying the defining equation of
CollatzConjecture.collatzStep, so they apply to it with hf := fun _ => rfl.
-/

namespace C2Runs

open Finset

variable (f : ℕ → ℕ) (hf : ∀ n, f n = if Even n then n / 2 else 3 * n + 1)
include hf

/-- number of even values among the first m iterates of y -/
def E (f : ℕ → ℕ) (y m : ℕ) : ℕ := ((Finset.range m).filter (fun i => f^[i] y % 2 = 0)).card

omit hf in
theorem E_add (y a b : ℕ) : E f y (a + b) = E f y a + E f (f^[a] y) b := by
  unfold E
  simp only [Finset.card_filter]
  rw [Finset.sum_range_add]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [Nat.add_comm a i, Function.iterate_add_apply]

theorem step_odd (x : ℕ) (hx : x % 2 = 1) : f x = 3 * x + 1 := by
  rw [hf, if_neg (by rw [Nat.even_iff]; omega)]

theorem step_even (x : ℕ) (hx : x % 2 = 0) : f x = x / 2 := by
  rw [hf, if_pos (by rw [Nat.even_iff]; omega)]

/-- one accelerated step x ↦ (3x+1)/2 for odd x -/
theorem two_steps_odd (x : ℕ) (hx : x % 2 = 1) : f^[2] x = (3 * x + 1) / 2 := by
  rw [Function.iterate_succ_apply', Function.iterate_one, step_odd f hf x hx,
    step_even f hf _ (by omega)]

theorem E_two_odd (x : ℕ) (hx : x % 2 = 1) : E f x 2 = 1 := by
  unfold E
  simp only [Finset.card_filter, Finset.sum_range_succ, Finset.sum_range_zero,
    Function.iterate_zero_apply, Function.iterate_one, step_odd f hf x hx]
  have : (3 * x + 1) % 2 = 0 := by omega
  simp [this, hx]

/-- Odd run closed form. If x + 1 = 2^j * w with w ≥ 1, then after j accelerated
odd steps (2j plain steps) the value is 3^j * w - 1, and exactly j of those 2j iterates are even. -/
theorem odd_run (j : ℕ) : ∀ x w : ℕ, 1 ≤ w → x + 1 = 2 ^ j * w →
    f^[2 * j] x + 1 = 3 ^ j * w ∧ E f x (2 * j) = j := by
  induction j with
  | zero => intro x w _ h; simp [E] at h ⊢; omega
  | succ j ih =>
    intro x w hw h
    have hpos : 1 ≤ 2 ^ j * w := Nat.one_le_iff_ne_zero.mpr
      (Nat.mul_ne_zero (by positivity) (by omega))
    have h2 : x + 1 = 2 * (2 ^ j * w) := by rw [h, pow_succ]; ring
    have hx : x % 2 = 1 := by omega
    have hT : (3 * x + 1) / 2 + 1 = 2 ^ j * (3 * w) := by
      have : (3 * x + 1) / 2 = 3 * (2 ^ j * w) - 1 := by omega
      rw [this]; have : 1 ≤ 3 * (2 ^ j * w) := by omega
      rw [Nat.sub_add_cancel this]; ring
    obtain ⟨ih1, ih2⟩ := ih ((3 * x + 1) / 2) (3 * w) (by omega) hT
    have hsplit : 2 * (j + 1) = 2 * j + 2 := by ring
    constructor
    · rw [hsplit, Function.iterate_add_apply, two_steps_odd f hf x hx, ih1]; ring
    · rw [show 2 * (j + 1) = 2 + 2 * j by ring, E_add, E_two_odd f hf x hx,
        two_steps_odd f hf x hx, ih2]; ring

/-- Halving run. f^[v] (2^v * z) = z, and all v of those iterates are even. -/
theorem halving_run (v : ℕ) : ∀ z : ℕ, f^[v] (2 ^ v * z) = z ∧ E f (2 ^ v * z) v = v := by
  induction v with
  | zero => intro z; simp [E]
  | succ v ih =>
    intro z
    have he : (2 ^ (v + 1) * z) % 2 = 0 := by rw [pow_succ]; simp [Nat.mul_mod, Nat.mul_assoc]
    have h1 : f (2 ^ (v + 1) * z) = 2 ^ v * z := by
      rw [step_even f hf _ he, pow_succ]
      rw [show 2 ^ v * 2 * z = 2 * (2 ^ v * z) by ring]; simp
    obtain ⟨a, b⟩ := ih z
    constructor
    · rw [Function.iterate_succ_apply, h1, a]
    · generalize hy : 2 ^ (v + 1) * z = y at h1 he ⊢
      rw [show v + 1 = 1 + v by ring, E_add, Function.iterate_one, h1, b]
      have h1' : E f y 1 = 1 := by simp [E, Finset.range_one, Finset.filter_singleton, he]
      omega

/-- collatzStep^[2j] (2^k u - 1) = 3^j 2^(k-j) u - 1 for j ≤ k, u ≥ 1. -/
theorem iterate_pow_two_mul_sub_one (k u j : ℕ) (hu : 1 ≤ u) (hj : j ≤ k) :
    f^[2 * j] (2 ^ k * u - 1) = 3 ^ j * 2 ^ (k - j) * u - 1 := by
  have hpos : 1 ≤ 2 ^ k * u := Nat.one_le_iff_ne_zero.mpr
    (Nat.mul_ne_zero (by positivity) (by omega))
  have hk : 2 ^ k * u - 1 + 1 = 2 ^ j * (2 ^ (k - j) * u) := by
    rw [Nat.sub_add_cancel hpos, ← Nat.mul_assoc, ← pow_add, Nat.add_sub_cancel' hj]
  obtain ⟨h1, -⟩ := odd_run f hf j _ _ (Nat.one_le_iff_ne_zero.mpr
    (Nat.mul_ne_zero (by positivity) (by omega))) hk
  rw [← Nat.mul_assoc] at h1
  omega

/-- Run-decomposition payoff for H2. Write n + 1 = 2^k * w (k ≥ 1) and 3^k w - 1 = 2^v z.
Starting from (3n+1)/2 the remaining k-1 odd steps and then v halvings give a prefix of
length m = 2(k-1)+v with (k-1)+v even iterates. If 10 k ≤ 17 v the deficit 27 m + 10 is paid. -/
theorem H2_payoff (n k w v z : ℕ) (hk : 1 ≤ k) (hw : 1 ≤ w) (hn : n + 1 = 2 ^ k * w)
    (hz : 3 ^ k * w - 1 = 2 ^ v * z) (hv : 10 * k ≤ 17 * v) :
    ∃ m : ℕ, 27 * m + 10 ≤ 44 *
      ((Finset.range m).filter (fun i => f^[i] ((3 * n + 1) / 2) % 2 = 0)).card := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have h2 : n + 1 = 2 * (2 ^ k' * w) := by rw [hn, pow_succ]; ring
  have hpos : 1 ≤ 2 ^ k' * w := Nat.one_le_iff_ne_zero.mpr
      (Nat.mul_ne_zero (by positivity) (by omega))
  have hT : (3 * n + 1) / 2 + 1 = 2 ^ k' * (3 * w) := by
    have : (3 * n + 1) / 2 = 3 * (2 ^ k' * w) - 1 := by omega
    rw [this, Nat.sub_add_cancel (by omega)]; ring
  obtain ⟨o1, o2⟩ := odd_run f hf k' _ (3 * w) (by omega) hT
  have hval : f^[2 * k'] ((3 * n + 1) / 2) = 2 ^ v * z := by
    rw [← hz]; have : 3 ^ k' * (3 * w) = 3 ^ (k' + 1) * w := by ring
    omega
  obtain ⟨-, h2'⟩ := halving_run f hf v z
  refine ⟨2 * k' + v, ?_⟩
  have := E_add f ((3 * n + 1) / 2) (2 * k') v
  rw [hval, h2', o2] at this
  unfold E at this
  rw [this]; omega


/-- integer score 44·(#evens) − 27·(length); H2 asks for a prefix with score ≥ 10 -/
def S (f : ℕ → ℕ) (y m : ℕ) : ℤ := 44 * (E f y m : ℤ) - 27 * (m : ℤ)

omit hf in
theorem S_add (y a b : ℕ) : S f y (a + b) = S f y a + S f (f^[a] y) b := by
  unfold S; rw [E_add]; push_cast; ring

omit hf in
theorem exists_iff_score (y : ℕ) :
    (∃ m : ℕ, 27 * m + 10 ≤ 44 * ((Finset.range m).filter (fun i => f^[i] y % 2 = 0)).card) ↔
      ∃ m : ℕ, 10 ≤ S f y m := by
  constructor
  · rintro ⟨m, hm⟩; refine ⟨m, ?_⟩; unfold S E; omega
  · rintro ⟨m, hm⟩; refine ⟨m, ?_⟩; unfold S E at hm; omega

/-- One block = maximal-style odd run of length j followed by v halvings.
If y + 1 = 2^j w (w ≥ 1) and 3^j w - 1 = 2^v z then after 2j + v plain steps we are at z,
and the score changed by 17 v - 10 j. Blocks chain via S_add. -/
theorem block (y j w v z : ℕ) (hw : 1 ≤ w) (hy : y + 1 = 2 ^ j * w)
    (hz : 3 ^ j * w - 1 = 2 ^ v * z) :
    f^[2 * j + v] y = z ∧ S f y (2 * j + v) = 17 * (v : ℤ) - 10 * (j : ℤ) := by
  obtain ⟨o1, o2⟩ := odd_run f hf j y w hw hy
  have hval : f^[2 * j] y = 2 ^ v * z := by omega
  obtain ⟨h1, h2⟩ := halving_run f hf v z
  constructor
  · rw [Nat.add_comm, Function.iterate_add_apply, hval, h1]
  · rw [S_add, hval]
    unfold S; rw [o2, h2]; push_cast; ring

omit hf in
/-- Chaining two blocks: score accumulates. (Restatement of S_add on iterates.) -/
theorem score_chain (y a b : ℕ) (s t : ℤ) (ha : S f y a = s) (hb : S f (f^[a] y) b = t) :
    S f y (a + b) = s + t := by rw [S_add, ha, hb]

end C2Runs
