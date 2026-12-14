import Mathlib

/-! # Erdős 827 n_five_le, H3 of prover 16's split: closure invariants of chord cycles (prover 20)

Chord model (prover 13/19): fix the vertex a (translated to 0) and a radius r. A radius class is a
union of chord paths/cycles in the circle Γ(0, r): a cycle of length n is a closed polygon
u₀, u₁, …, u_{n-1}, u_n = u₀ with ‖u_i‖ = r, and the class points are y_i = u_i + u_{i+1}
(y_i = x_i - a; u_i = circumcentre of a x_{i-1} x_i, minus a).

* chord_prod : u v on a circle of radius r ⇒ u * v * conj (u + v) = r² (u + v).
* even_cycle_prod_real : (NEW multiplicative closure) for an even chord cycle of length 2m,
  Z = ∏_{i<m} y_{2i} * conj y_{2i+1} is REAL.  Equivalently Σ_{A} arg y ≡ Σ_{B} arg y (mod π)
  for the bipartition A (even positions) / B (odd positions) of the cycle.  Together with the
  additive closure Σ_A y = Σ_B y (prover 13, alt_sum_even_cycle) an even cycle class imposes 3 real
  conditions on its bipartition.
* odd_cycle_centre : for an odd chord cycle of length 2m+1, 2 u₀ = Σ_{j<2m+1} (-1)^j y_j, so the
  polygon (hence the radius r = ‖Σ (-1)^j y_j‖ / 2) is determined by the cyclic point sequence.
* even_chord_cycle_prod_real / odd_chord_cycle_radius : the same statements in the ℝ² chord model
  (x_j = o_j + o_{j+1} - a, dist (o j) a = r), via toC.
-/

namespace OMA.Erdos827P20
open ComplexConjugate Finset

lemma mul_conj_eq (u : ℂ) (r : ℝ) (hu : ‖u‖ = r) : u * conj u = (r : ℂ) ^ 2 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hu]; push_cast; ring

/-- Two points of a circle of radius r about 0: u v conj(u+v) = r² (u+v). -/
theorem chord_prod (u v : ℂ) (r : ℝ) (hu : ‖u‖ = r) (hv : ‖v‖ = r) :
    u * v * conj (u + v) = (r : ℂ) ^ 2 * (u + v) := by
  have h1 := mul_conj_eq u r hu
  have h2 := mul_conj_eq v r hv
  rw [map_add]
  linear_combination v * h1 + u * h2

/-- Telescoping form of the multiplicative closure along an even chord walk. -/
theorem even_walk_prod (u : ℕ → ℂ) (r : ℝ) (hu : ∀ i, ‖u i‖ = r) (k : ℕ) :
    u (2 * k) * ((r : ℂ) ^ 2) ^ k *
        ∏ i ∈ range k, ((u (2 * i) + u (2 * i + 1)) * conj (u (2 * i + 1) + u (2 * i + 2)))
      = u 0 * ((r : ℂ) ^ 2) ^ k *
        ∏ i ∈ range k, (conj (u (2 * i) + u (2 * i + 1)) * (u (2 * i + 1) + u (2 * i + 2))) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [prod_range_succ, prod_range_succ]
    have e1 := chord_prod (u (2 * k)) (u (2 * k + 1)) r (hu _) (hu _)
    have e2 := chord_prod (u (2 * k + 1)) (u (2 * k + 2)) r (hu _) (hu _)
    have h22 : 2 * (k + 1) = 2 * k + 2 := by ring
    rw [h22]
    set A := ∏ i ∈ range k, ((u (2 * i) + u (2 * i + 1)) * conj (u (2 * i + 1) + u (2 * i + 2)))
    set B := ∏ i ∈ range k, (conj (u (2 * i) + u (2 * i + 1)) * (u (2 * i + 1) + u (2 * i + 2)))
    set c : ℂ := (r : ℂ) ^ 2
    set y0 := u (2 * k) + u (2 * k + 1)
    set y1 := u (2 * k + 1) + u (2 * k + 2)
    linear_combination (-(u (2 * k + 2) * c ^ k * A * conj y1)) * e1
      + (u (2 * k + 2) * u (2 * k + 1) * conj y0 * conj y1) * ih
      + (u 0 * c ^ k * B * conj y0) * e2

/-- NEW: multiplicative closure of an even chord cycle.  If u₀, …, u_{2m} = u₀ lie on the circle of
radius r > 0 about 0 and y_i = u_i + u_{i+1}, then ∏_{i<m} y_{2i} · conj y_{2i+1} is real. -/
theorem even_cycle_prod_real (u : ℕ → ℂ) (r : ℝ) (hr : r ≠ 0) (hu : ∀ i, ‖u i‖ = r) (m : ℕ)
    (hcyc : u (2 * m) = u 0) :
    (∏ i ∈ range m, ((u (2 * i) + u (2 * i + 1)) * conj (u (2 * i + 1) + u (2 * i + 2)))).im = 0 := by
  have h := even_walk_prod u r hu m
  rw [hcyc] at h
  have hu0 : u 0 ≠ 0 := by
    intro h0; have := hu 0; rw [h0, norm_zero] at this; exact hr this.symm
  have hc : ((r : ℂ) ^ 2) ^ m ≠ 0 := pow_ne_zero _ (pow_ne_zero _ (by exact_mod_cast hr))
  have h' := mul_left_cancel₀ (mul_ne_zero hu0 hc) h
  set A := ∏ i ∈ range m, ((u (2 * i) + u (2 * i + 1)) * conj (u (2 * i + 1) + u (2 * i + 2)))
  have hB : (∏ i ∈ range m, (conj (u (2 * i) + u (2 * i + 1)) * (u (2 * i + 1) + u (2 * i + 2))))
      = conj A := by
    simp only [A, map_prod, map_mul, Complex.conj_conj]
  rw [hB] at h'
  exact Complex.conj_eq_iff_im.mp h'.symm

/-- Odd chord walk: the alternating sum of 2m+1 consecutive chord points is u₀ + u_{2m+1}. -/
theorem odd_walk_sum (u : ℕ → ℂ) (m : ℕ) :
    ∑ j ∈ range (2 * m + 1), (-1 : ℂ) ^ j * (u j + u (j + 1)) = u 0 + u (2 * m + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) + 1 = 2 * m + 1 + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih]
    have e1 : (-1 : ℂ) ^ (2 * m + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
    have e2 : (-1 : ℂ) ^ (2 * m + 1 + 1) = 1 := by rw [pow_succ, e1]; norm_num
    rw [e1, e2]; ring

/-- Odd chord cycle: 2 u₀ = Σ_{j<2m+1} (-1)^j y_j; so the radius of an odd cycle class is
‖Σ (-1)^j y_j‖ / 2, determined by its cyclic point sequence. -/
theorem odd_cycle_centre (u : ℕ → ℂ) (m : ℕ) (hcyc : u (2 * m + 1) = u 0) :
    ∑ j ∈ range (2 * m + 1), (-1 : ℂ) ^ j * (u j + u (j + 1)) = 2 * u 0 := by
  rw [odd_walk_sum, hcyc]; ring

theorem odd_cycle_radius (u : ℕ → ℂ) (r : ℝ) (hu : ‖u 0‖ = r) (m : ℕ) (hcyc : u (2 * m + 1) = u 0) :
    ‖∑ j ∈ range (2 * m + 1), (-1 : ℂ) ^ j * (u j + u (j + 1))‖ = 2 * r := by
  rw [odd_cycle_centre u m hcyc, norm_mul, hu]; norm_num


/-! ## Geometric form in ℝ² (chord model of prover 13: x_j = o_j + o_{j+1} - a, dist (o j) a = r) -/

/-- Same map as prover 14's toC. -/
def toC (p : EuclideanSpace ℝ (Fin 2)) : ℂ := ⟨p 0, p 1⟩

lemma norm_toC_sub (p q : EuclideanSpace ℝ (Fin 2)) : ‖toC p - toC q‖ = dist p q := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Complex.norm_def, Complex.normSq_apply]
  simp only [toC, Complex.sub_re, Complex.sub_im, Real.dist_eq, sq_abs]
  congr 1; ring

lemma toC_chord (o o' a : EuclideanSpace ℝ (Fin 2)) :
    toC (o + o' - a) - toC a = (toC o - toC a) + (toC o' - toC a) := by
  apply Complex.ext <;> simp [toC] <;> ring

/-- NEW (geometric form): along a closed chord cycle of even length 2m in the circle Γ(a, r), r ≠ 0,
with class points x_j = o_j + o_{j+1} - a, the number ∏_{i<m} (x_{2i} - a) · conj (x_{2i+1} - a)
(computed in ℂ) is real, i.e. Σ_{even j} arg(x_j - a) ≡ Σ_{odd j} arg(x_j - a) (mod π). -/
theorem even_chord_cycle_prod_real (o : ℕ → EuclideanSpace ℝ (Fin 2)) (a : EuclideanSpace ℝ (Fin 2))
    (r : ℝ) (hr : r ≠ 0) (ho : ∀ j, dist (o j) a = r) (m : ℕ) (hcyc : o (2 * m) = o 0) :
    (∏ i ∈ range m, ((toC (o (2 * i) + o (2 * i + 1) - a) - toC a) *
        conj (toC (o (2 * i + 1) + o (2 * i + 2) - a) - toC a))).im = 0 := by
  have h := even_cycle_prod_real (fun j => toC (o j) - toC a) r hr
    (fun j => by rw [norm_toC_sub]; exact ho j) m (by simp only [hcyc])
  simpa only [toC_chord] using h

/-- Odd chord cycle in ℝ² form: ‖Σ_{j<2m+1} (-1)^j (x_j - a)‖ = 2r. -/
theorem odd_chord_cycle_radius (o : ℕ → EuclideanSpace ℝ (Fin 2)) (a : EuclideanSpace ℝ (Fin 2))
    (r : ℝ) (ho : dist (o 0) a = r) (m : ℕ) (hcyc : o (2 * m + 1) = o 0) :
    ‖∑ j ∈ range (2 * m + 1), (-1 : ℂ) ^ j * (toC (o j + o (j + 1) - a) - toC a)‖ = 2 * r := by
  have h := odd_cycle_radius (fun j => toC (o j) - toC a) r (by rw [norm_toC_sub]; exact ho) m
    (by simp only [hcyc])
  simpa only [toC_chord] using h

end OMA.Erdos827P20
