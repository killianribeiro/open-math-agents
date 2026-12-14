import FormalConjectures.ErdosProblems.«827»
import Mathlib

/-! # Erdős 827 leaf H2: low-degree curve intersection bounds (prover 14)

Mathlib has no Bézout theorem. We prove the low-degree cases needed, by elimination in complex
coordinates z = x + iy, w = conj z = x - iy: every real conic/circle equation becomes a polynomial
identity in (z, w); eliminating w gives a nonzero one-variable polynomial over ℂ of degree ≤ 4
(resp. ≤ 2) vanishing at the complex coordinate of every common point, and a nonzero complex
polynomial has at most natDegree roots.

Rectangular conic: A (x² - y²) + 2 B x y + D x + E y + F = 0 with (A, B) ≠ (0, 0).
-/

namespace OMA.Erdos827Bezout
open EuclideanGeometry Polynomial Complex

/-- Complex coordinate of a point of ℝ². -/
def toC (p : ℝ²) : ℂ := ⟨p 0, p 1⟩

lemma toC_injective : Function.Injective toC := by
  intro p q h
  have h0 : p 0 = q 0 := congrArg Complex.re h
  have h1 : p 1 = q 1 := congrArg Complex.im h
  ext i; fin_cases i <;> simp [h0, h1]

/-- Root counting: a finite set of points whose complex coordinates are roots of a nonzero
polynomial has at most natDegree elements. -/
lemma card_le_of_poly (S : Finset ℝ²) (P : ℂ[X]) (hP : P ≠ 0)
    (h : ∀ p ∈ S, P.eval (toC p) = 0) : S.card ≤ P.natDegree := by
  classical
  have hsub : S.image toC ⊆ P.roots.toFinset := by
    intro z hz
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hz
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP).mpr (h p hp))
  calc S.card = (S.image toC).card := (Finset.card_image_of_injective S toC_injective).symm
    _ ≤ P.roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ P.roots.card := Multiset.toFinset_card_le _
    _ ≤ P.natDegree := Polynomial.card_roots' P

/-- The rectangular conic as a real polynomial in the coordinates. -/
def rconic (A B D E F : ℝ) (p : ℝ²) : ℝ :=
  A * (p 0 ^ 2 - p 1 ^ 2) + 2 * B * p 0 * p 1 + D * p 0 + E * p 1 + F

/-- Complex form: 2·rconic = α z² + conj α w² + β z + conj β w + 2F with α = A - iB, β = D - iE. -/
lemma rconic_complex (A B D E F : ℝ) (p : ℝ²) :
    ((⟨A, -B⟩ : ℂ) * toC p ^ 2 + (⟨A, B⟩ : ℂ) * (starRingEnd ℂ (toC p)) ^ 2
      + (⟨D, -E⟩ : ℂ) * toC p + (⟨D, E⟩ : ℂ) * (starRingEnd ℂ (toC p)) + 2 * (F : ℂ))
      = ((2 * rconic A B D E F p : ℝ) : ℂ) := by
  apply Complex.ext <;> simp [toC, rconic, pow_two, Complex.conj_re, Complex.conj_im] <;> ring

/-- Circle (x - a)² + (y - b)² = s in complex form: (w - conj c)(z - c) = s. -/
lemma circle_complex (a b s : ℝ) (p : ℝ²) (h : (p 0 - a) ^ 2 + (p 1 - b) ^ 2 = s) :
    (starRingEnd ℂ (toC p) - ⟨a, -b⟩) * (toC p - ⟨a, b⟩) = (s : ℂ) := by
  apply Complex.ext <;> simp [toC, Complex.conj_re, Complex.conj_im] <;> nlinarith [h]


/-- **(1)** A rectangular conic and a circle meet in at most 4 points. -/
theorem rconic_circle_card_le_four (S : Finset ℝ²) (A B D E F a b s : ℝ) (hAB : A ≠ 0 ∨ B ≠ 0)
    (hS : ∀ p ∈ S, rconic A B D E F p = 0 ∧ (p 0 - a) ^ 2 + (p 1 - b) ^ 2 = s) :
    S.card ≤ 4 := by
  set al : ℂ := ⟨A, -B⟩; set alb : ℂ := ⟨A, B⟩; set be : ℂ := ⟨D, -E⟩; set beb : ℂ := ⟨D, E⟩
  set c : ℂ := ⟨a, b⟩; set cb : ℂ := ⟨a, -b⟩
  have hal : al ≠ 0 := by
    intro h; have h0 := congrArg Complex.re h; have h1 := congrArg Complex.im h
    simp [al] at h0 h1; rcases hAB with h | h <;> simp_all
  set P : ℂ[X] := C al * X ^ 2 * (X - C c) ^ 2 + C alb * (C cb * (X - C c) + C (s : ℂ)) ^ 2
      + C be * X * (X - C c) ^ 2 + C beb * (C cb * (X - C c) + C (s : ℂ)) * (X - C c)
      + C (2 * (F : ℂ)) * (X - C c) ^ 2 with hPdef
  have hdeg : P.natDegree = 4 := by
    rw [hPdef]; compute_degree!
  have hP0 : P ≠ 0 := by intro h; rw [h] at hdeg; simp at hdeg
  rw [← hdeg]
  refine card_le_of_poly S P hP0 fun p hp => ?_
  obtain ⟨hQ, hK⟩ := hS p hp
  have hQ' := rconic_complex A B D E F p
  rw [hQ] at hQ'; simp only [mul_zero, Complex.ofReal_zero] at hQ'
  have hK' := circle_complex a b s p hK
  set z := toC p; set w := starRingEnd ℂ (toC p)
  simp only [hPdef, eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_sub]
  linear_combination (z - c) ^ 2 * hQ' - (alb * (cb * (z - c) + s + w * (z - c)) + beb * (z - c)) * hK'

/-- Line u x + v y + t = 0 in complex form: γ z + conj γ w + 2t with γ = u - iv. -/
lemma line_complex (u v t : ℝ) (p : ℝ²) :
    (⟨u, -v⟩ : ℂ) * toC p + (⟨u, v⟩ : ℂ) * starRingEnd ℂ (toC p) + 2 * (t : ℂ)
      = ((2 * (u * p 0 + v * p 1 + t) : ℝ) : ℂ) := by
  apply Complex.ext <;> simp [toC, Complex.conj_re, Complex.conj_im] <;> ring

/-- **(3)** A conic of the form A(x²-y²)+2Bxy+Dx+Ey+F (any A, B) and a line u x + v y + t = 0,
(u, v) ≠ (0, 0): either at most 2 common points, or the conic vanishes on the whole line. -/
theorem rconic_line_card_le_two (S : Finset ℝ²) (A B D E F u v t : ℝ) (huv : u ≠ 0 ∨ v ≠ 0)
    (hS : ∀ p ∈ S, rconic A B D E F p = 0 ∧ u * p 0 + v * p 1 + t = 0) :
    S.card ≤ 2 ∨ ∀ p : ℝ², u * p 0 + v * p 1 + t = 0 → rconic A B D E F p = 0 := by
  set al : ℂ := ⟨A, -B⟩; set alb : ℂ := ⟨A, B⟩; set be : ℂ := ⟨D, -E⟩; set beb : ℂ := ⟨D, E⟩
  set ga : ℂ := ⟨u, -v⟩; set gab : ℂ := ⟨u, v⟩
  have hgab : gab ≠ 0 := by
    intro h; have h0 := congrArg Complex.re h; have h1 := congrArg Complex.im h
    simp [gab] at h0 h1; rcases huv with h | h <;> simp_all
  set P : ℂ[X] := C (gab ^ 2) * (C al * X ^ 2 + C be * X + C (2 * (F : ℂ)))
      + C alb * (C ga * X + C (2 * (t : ℂ))) ^ 2 - C (beb * gab) * (C ga * X + C (2 * (t : ℂ)))
      with hPdef
  -- key identity, valid at every point of the line
  have key : ∀ p : ℝ², u * p 0 + v * p 1 + t = 0 →
      P.eval (toC p) = gab ^ 2 * ((2 * rconic A B D E F p : ℝ) : ℂ) := by
    intro p hp
    have hQ' := rconic_complex A B D E F p
    have hL' := line_complex u v t p
    rw [hp] at hL'; simp only [mul_zero, Complex.ofReal_zero] at hL'
    set z := toC p; set w := starRingEnd ℂ (toC p)
    simp only [hPdef, eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X]
    linear_combination gab ^ 2 * hQ' + (alb * (ga * z + 2 * t - gab * w) - beb * gab) * hL'
  by_cases hP0 : P = 0
  · right
    intro p hp
    have := key p hp
    rw [hP0, eval_zero] at this
    have h2 : ((2 * rconic A B D E F p : ℝ) : ℂ) = 0 :=
      (mul_eq_zero.mp this.symm).resolve_left (pow_ne_zero 2 hgab)
    have : 2 * rconic A B D E F p = 0 := by exact_mod_cast h2
    linarith
  · left
    have hdeg : P.natDegree ≤ 2 := by rw [hPdef]; compute_degree
    refine le_trans (card_le_of_poly S P hP0 fun p hp => ?_) hdeg
    obtain ⟨hQ, hL⟩ := hS p hp
    rw [key p hL, hQ]; simp

/-- **(2)** Two rectangular conics whose quadratic parts are not proportional
(A₁B₂ - A₂B₁ ≠ 0) meet in at most 4 points. -/
theorem rconic_rconic_card_le_four (S : Finset ℝ²) (A₁ B₁ D₁ E₁ F₁ A₂ B₂ D₂ E₂ F₂ : ℝ)
    (hdet : A₁ * B₂ - A₂ * B₁ ≠ 0)
    (hS : ∀ p ∈ S, rconic A₁ B₁ D₁ E₁ F₁ p = 0 ∧ rconic A₂ B₂ D₂ E₂ F₂ p = 0) :
    S.card ≤ 4 := by
  set al1 : ℂ := ⟨A₁, -B₁⟩; set alb1 : ℂ := ⟨A₁, B₁⟩; set be1 : ℂ := ⟨D₁, -E₁⟩
  set beb1 : ℂ := ⟨D₁, E₁⟩
  set al2 : ℂ := ⟨A₂, -B₂⟩; set alb2 : ℂ := ⟨A₂, B₂⟩; set be2 : ℂ := ⟨D₂, -E₂⟩
  set beb2 : ℂ := ⟨D₂, E₂⟩
  set a := alb2 * al1 - alb1 * al2; set b := alb2 * be1 - alb1 * be2
  set e := 2 * (alb2 * (F₁ : ℂ) - alb1 * (F₂ : ℂ)); set g := alb2 * beb1 - alb1 * beb2
  have ha : a ≠ 0 := by
    intro h; have h1 := congrArg Complex.im h
    simp [a, al1, alb1, al2, alb2] at h1; apply hdet; linarith
  have halb1 : alb1 ≠ 0 := by
    intro h; have h0 := congrArg Complex.re h; have h1 := congrArg Complex.im h
    simp [alb1] at h0 h1; apply hdet; rw [h0, h1]; ring
  set P : ℂ[X] := C (g ^ 2) * (C al1 * X ^ 2 + C be1 * X + C (2 * (F₁ : ℂ)))
      + C alb1 * (C a * X ^ 2 + C b * X + C e) ^ 2 - C (beb1 * g) * (C a * X ^ 2 + C b * X + C e)
      with hPdef
  have hdeg : P.natDegree = 4 := by
    rw [hPdef]; compute_degree!
  have hP0 : P ≠ 0 := by intro h; rw [h] at hdeg; simp at hdeg
  rw [← hdeg]
  refine card_le_of_poly S P hP0 fun p hp => ?_
  obtain ⟨hQ1, hQ2⟩ := hS p hp
  have h1 := rconic_complex A₁ B₁ D₁ E₁ F₁ p
  have h2 := rconic_complex A₂ B₂ D₂ E₂ F₂ p
  rw [hQ1] at h1; rw [hQ2] at h2
  simp only [mul_zero, Complex.ofReal_zero] at h1 h2
  set z := toC p; set w := starRingEnd ℂ (toC p)
  simp only [hPdef, eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X]
  linear_combination (g ^ 2 + (alb1 * (a * z ^ 2 + b * z + e - g * w) - beb1 * g) * alb2) * h1
    - (alb1 * (a * z ^ 2 + b * z + e - g * w) - beb1 * g) * alb1 * h2

/-- **(2, full)** Bézout for two rectangular conics: at most 4 common points, unless the two
conics are proportional or share a whole line. -/
theorem rconic_rconic_bezout (S : Finset ℝ²) (A₁ B₁ D₁ E₁ F₁ A₂ B₂ D₂ E₂ F₂ : ℝ)
    (hAB1 : A₁ ≠ 0 ∨ B₁ ≠ 0)
    (hS : ∀ p ∈ S, rconic A₁ B₁ D₁ E₁ F₁ p = 0 ∧ rconic A₂ B₂ D₂ E₂ F₂ p = 0) :
    S.card ≤ 4 ∨
      (∃ k : ℝ, A₂ = k * A₁ ∧ B₂ = k * B₁ ∧ D₂ = k * D₁ ∧ E₂ = k * E₁ ∧ F₂ = k * F₁) ∨
      (∃ u v t : ℝ, (u ≠ 0 ∨ v ≠ 0) ∧ ∀ p : ℝ², u * p 0 + v * p 1 + t = 0 →
        rconic A₁ B₁ D₁ E₁ F₁ p = 0 ∧ rconic A₂ B₂ D₂ E₂ F₂ p = 0) := by
  by_cases hdet : A₁ * B₂ - A₂ * B₁ ≠ 0
  · exact Or.inl (rconic_rconic_card_le_four S _ _ _ _ _ _ _ _ _ _ hdet hS)
  push Not at hdet
  obtain ⟨k, hA, hB⟩ : ∃ k : ℝ, A₂ = k * A₁ ∧ B₂ = k * B₁ := by
    rcases hAB1 with h | h
    · refine ⟨A₂ / A₁, by field_simp, ?_⟩
      field_simp; linear_combination hdet
    · refine ⟨B₂ / B₁, ?_, by field_simp⟩
      field_simp; linear_combination -hdet
  set u := D₂ - k * D₁; set v := E₂ - k * E₁; set t := F₂ - k * F₁
  have hdecomp : ∀ p : ℝ², rconic A₂ B₂ D₂ E₂ F₂ p
      = k * rconic A₁ B₁ D₁ E₁ F₁ p + (u * p 0 + v * p 1 + t) := by
    intro p; simp only [rconic, hA, hB, u, v, t]; ring
  have hline : ∀ p ∈ S, rconic A₁ B₁ D₁ E₁ F₁ p = 0 ∧ u * p 0 + v * p 1 + t = 0 := by
    intro p hp
    obtain ⟨h1, h2⟩ := hS p hp
    refine ⟨h1, ?_⟩
    have := hdecomp p; rw [h1, h2] at this; linarith
  by_cases huv : u ≠ 0 ∨ v ≠ 0
  · rcases rconic_line_card_le_two S A₁ B₁ D₁ E₁ F₁ u v t huv hline with h | h
    · exact Or.inl (by omega)
    · refine Or.inr (Or.inr ⟨u, v, t, huv, fun p hp => ⟨h p hp, ?_⟩⟩)
      rw [hdecomp p, h p hp, hp]; ring
  push Not at huv
  by_cases ht : t = 0
  · refine Or.inr (Or.inl ⟨k, hA, hB, ?_, ?_, ?_⟩)
    · linarith [huv.1]
    · linarith [huv.2]
    · linarith
  · left
    have : S = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro p hp
      have := (hline p hp).2
      rw [huv.1, huv.2] at this
      exact ht (by linarith)
    simp [this]

/-- **(4a)** Two distinct circles in the plane meet in at most 2 points (from Mathlib's
eq_of_mem_sphere_of_mem_sphere_of_finrank_eq_two). -/
theorem sphere_sphere_card_le_two (S : Finset ℝ²) {s₁ s₂ : Sphere ℝ²} (hs : s₁ ≠ s₂)
    (hS : ∀ p ∈ S, p ∈ s₁ ∧ p ∈ s₂) : S.card ≤ 2 := by
  by_contra h
  push Not at h
  obtain ⟨p₁, h₁, p₂, h₂, p, h₃, h12, h13, h23⟩ := Finset.two_lt_card.mp h
  rcases eq_of_mem_sphere_of_mem_sphere_of_finrank_eq_two (finrank_euclideanSpace_fin) hs h12
    (hS _ h₁).1 (hS _ h₂).1 (hS _ h₃).1 (hS _ h₁).2 (hS _ h₂).2 (hS _ h₃).2 with e | e
  · exact h13 e.symm
  · exact h23 e.symm

/-- Rectangular conic centred at m: A((x-m₀)²-(y-m₁)²) + 2B(x-m₀)(y-m₁) = G. -/
def cconic (A B G m0 m1 : ℝ) (p : ℝ²) : ℝ :=
  A * ((p 0 - m0) ^ 2 - (p 1 - m1) ^ 2) + 2 * B * (p 0 - m0) * (p 1 - m1) - G

lemma cconic_complex (A B G m0 m1 : ℝ) (p : ℝ²) :
    (⟨A, -B⟩ : ℂ) * (toC p - ⟨m0, m1⟩) ^ 2 + (⟨A, B⟩ : ℂ) * (starRingEnd ℂ (toC p) - ⟨m0, -m1⟩) ^ 2
      - 2 * (G : ℂ) = ((2 * cconic A B G m0 m1 p : ℝ) : ℂ) := by
  apply Complex.ext <;> simp [toC, cconic, pow_two, Complex.conj_re, Complex.conj_im] <;> ring

/-- **(pencil disjointness)** Two concentric rectangular conics (same centre m) whose quadratic
parts are not proportional meet in at most 2 points (a centre-symmetric pair). Hence, for a fixed
centre, the classes of the per-centre pencil are pairwise almost disjoint. -/
theorem cconic_cconic_card_le_two (S : Finset ℝ²) (A₁ B₁ G₁ A₂ B₂ G₂ m0 m1 : ℝ)
    (hdet : A₁ * B₂ - A₂ * B₁ ≠ 0)
    (hS : ∀ p ∈ S, cconic A₁ B₁ G₁ m0 m1 p = 0 ∧ cconic A₂ B₂ G₂ m0 m1 p = 0) :
    S.card ≤ 2 := by
  set al1 : ℂ := ⟨A₁, -B₁⟩; set alb1 : ℂ := ⟨A₁, B₁⟩
  set al2 : ℂ := ⟨A₂, -B₂⟩; set alb2 : ℂ := ⟨A₂, B₂⟩
  set c : ℂ := ⟨m0, m1⟩
  set a := alb2 * al1 - alb1 * al2
  set k := 2 * (alb2 * (G₁ : ℂ) - alb1 * (G₂ : ℂ))
  have ha : a ≠ 0 := by
    intro h; have h1 := congrArg Complex.im h
    simp [a, al1, alb1, al2, alb2] at h1; apply hdet; linarith
  set P : ℂ[X] := C a * (X - C c) ^ 2 - C k with hPdef
  have hdeg : P.natDegree = 2 := by rw [hPdef]; compute_degree!
  have hP0 : P ≠ 0 := by intro h; rw [h] at hdeg; simp at hdeg
  refine le_trans (card_le_of_poly S P hP0 fun p hp => ?_) hdeg.le
  obtain ⟨hQ1, hQ2⟩ := hS p hp
  have h1 := cconic_complex A₁ B₁ G₁ m0 m1 p
  have h2 := cconic_complex A₂ B₂ G₂ m0 m1 p
  rw [hQ1] at h1; rw [hQ2] at h2
  simp only [mul_zero, Complex.ofReal_zero] at h1 h2
  simp only [hPdef, eval_sub, eval_mul, eval_pow, eval_C, eval_X]
  linear_combination alb2 * h1 - alb1 * h2

/-- Determinant certificate: if four complex points satisfy a z² + b z + g w + e = 0, then
a · (U·(2o₁) - V·(2o₃)) = 0 where U = (z₁-z₄)(z₂-z₃), V = (z₁-z₂)(z₃-z₄) and
2o₁ = (z₁-z₂)(w₃-w₄)+(w₁-w₂)(z₃-z₄), 2o₃ = (z₁-z₄)(w₂-w₃)+(w₁-w₄)(z₂-z₃)
(the 4×4 determinant det[z_k², z_k, w_k, 1] equals this expression; cofactor expansion). -/
lemma four_point_det {R : Type*} [CommRing R] (a b g e z1 z2 z3 z4 w1 w2 w3 w4 : R)
    (k1 : a * z1 ^ 2 + b * z1 + g * w1 + e = 0) (k2 : a * z2 ^ 2 + b * z2 + g * w2 + e = 0)
    (k3 : a * z3 ^ 2 + b * z3 + g * w3 + e = 0) (k4 : a * z4 ^ 2 + b * z4 + g * w4 + e = 0) :
    a * ((z1 - z4) * (z2 - z3) * ((z1 - z2) * (w3 - w4) + (w1 - w2) * (z3 - z4))
      - (z1 - z2) * (z3 - z4) * ((z1 - z4) * (w2 - w3) + (w1 - w4) * (z2 - z3))) = 0 := by
  linear_combination
    (-w2*z3 + w2*z4 + w3*z2 - w3*z4 - w4*z2 + w4*z3) * k1
    + (w1*z3 - w1*z4 - w3*z1 + w3*z4 + w4*z1 - w4*z3) * k2
    + (-w1*z2 + w1*z4 + w2*z1 - w2*z4 - w4*z1 + w4*z2) * k3
    + (w1*z2 - w1*z3 - w2*z1 + w2*z3 + w3*z1 - w3*z2) * k4

lemma two_dot_complex (p q r s : ℝ²) :
    (toC p - toC q) * (starRingEnd ℂ (toC r) - starRingEnd ℂ (toC s))
      + (starRingEnd ℂ (toC p) - starRingEnd ℂ (toC q)) * (toC r - toC s)
      = ((2 * ((p 0 - q 0) * (r 0 - s 0) + (p 1 - q 1) * (r 1 - s 1)) : ℝ) : ℂ) := by
  apply Complex.ext <;> simp [toC, Complex.conj_re, Complex.conj_im] <;> ring

/-- **(2, orthocentric refinement, partial)** If four points lie on two rectangular conics with
non-proportional quadratic parts, then with z_k = toC p_k, U = (z₁-z₄)(z₂-z₃),
V = (z₁-z₂)(z₃-z₄), o₁ = (p₁-p₂)·(p₃-p₄), o₃ = (p₁-p₄)·(p₂-p₃):  U·o₁ = V·o₃. -/
theorem two_rconics_four_points (p1 p2 p3 p4 : ℝ²) (A₁ B₁ D₁ E₁ F₁ A₂ B₂ D₂ E₂ F₂ : ℝ)
    (hdet : A₁ * B₂ - A₂ * B₁ ≠ 0)
    (hS : ∀ p ∈ ({p1, p2, p3, p4} : Set ℝ²),
      rconic A₁ B₁ D₁ E₁ F₁ p = 0 ∧ rconic A₂ B₂ D₂ E₂ F₂ p = 0) :
    (toC p1 - toC p4) * (toC p2 - toC p3)
        * (((p1 0 - p2 0) * (p3 0 - p4 0) + (p1 1 - p2 1) * (p3 1 - p4 1) : ℝ) : ℂ)
      = (toC p1 - toC p2) * (toC p3 - toC p4)
        * (((p1 0 - p4 0) * (p2 0 - p3 0) + (p1 1 - p4 1) * (p2 1 - p3 1) : ℝ) : ℂ) := by
  set al1 : ℂ := ⟨A₁, -B₁⟩; set alb1 : ℂ := ⟨A₁, B₁⟩; set be1 : ℂ := ⟨D₁, -E₁⟩
  set beb1 : ℂ := ⟨D₁, E₁⟩
  set al2 : ℂ := ⟨A₂, -B₂⟩; set alb2 : ℂ := ⟨A₂, B₂⟩; set be2 : ℂ := ⟨D₂, -E₂⟩
  set beb2 : ℂ := ⟨D₂, E₂⟩
  set a := alb2 * al1 - alb1 * al2; set b := alb2 * be1 - alb1 * be2
  set e := 2 * (alb2 * (F₁ : ℂ) - alb1 * (F₂ : ℂ)); set g := alb2 * beb1 - alb1 * beb2
  have ha : a ≠ 0 := by
    intro h; have h1 := congrArg Complex.im h
    simp [a, al1, alb1, al2, alb2] at h1; apply hdet; linarith
  have hK : ∀ p ∈ ({p1, p2, p3, p4} : Set ℝ²),
      a * toC p ^ 2 + b * toC p + g * starRingEnd ℂ (toC p) + e = 0 := by
    intro p hp
    obtain ⟨hQ1, hQ2⟩ := hS p hp
    have h1 := rconic_complex A₁ B₁ D₁ E₁ F₁ p
    have h2 := rconic_complex A₂ B₂ D₂ E₂ F₂ p
    rw [hQ1] at h1; rw [hQ2] at h2
    simp only [mul_zero, Complex.ofReal_zero] at h1 h2
    linear_combination alb2 * h1 - alb1 * h2
  have hd := four_point_det a b g e _ _ _ _ _ _ _ _ (hK p1 (by simp)) (hK p2 (by simp))
    (hK p3 (by simp)) (hK p4 (by simp))
  have hT := (mul_eq_zero.mp hd).resolve_left ha
  rw [two_dot_complex p1 p2 p3 p4, two_dot_complex p1 p4 p2 p3] at hT
  push_cast at hT ⊢
  linear_combination hT / 2

/-- Corollary: unless o₁ = o₃ = 0 (orthocentric: p₁p₂ ⊥ p₃p₄ and p₁p₄ ⊥ p₂p₃), the complex
"cross ratio" U · conj V is real, i.e. the four points are concyclic or collinear. -/
theorem two_rconics_orthocentric_or_concyclic (p1 p2 p3 p4 : ℝ²)
    (A₁ B₁ D₁ E₁ F₁ A₂ B₂ D₂ E₂ F₂ : ℝ) (hdet : A₁ * B₂ - A₂ * B₁ ≠ 0)
    (hS : ∀ p ∈ ({p1, p2, p3, p4} : Set ℝ²),
      rconic A₁ B₁ D₁ E₁ F₁ p = 0 ∧ rconic A₂ B₂ D₂ E₂ F₂ p = 0) :
    ((p1 0 - p2 0) * (p3 0 - p4 0) + (p1 1 - p2 1) * (p3 1 - p4 1) = 0 ∧
      (p1 0 - p4 0) * (p2 0 - p3 0) + (p1 1 - p4 1) * (p2 1 - p3 1) = 0) ∨
    ((toC p1 - toC p4) * (toC p2 - toC p3)
      * starRingEnd ℂ ((toC p1 - toC p2) * (toC p3 - toC p4))).im = 0 := by
  have h := two_rconics_four_points p1 p2 p3 p4 _ _ _ _ _ _ _ _ _ _ hdet hS
  set U := (toC p1 - toC p4) * (toC p2 - toC p3)
  set V := (toC p1 - toC p2) * (toC p3 - toC p4)
  set o1 := (p1 0 - p2 0) * (p3 0 - p4 0) + (p1 1 - p2 1) * (p3 1 - p4 1)
  set o3 := (p1 0 - p4 0) * (p2 0 - p3 0) + (p1 1 - p4 1) * (p2 1 - p3 1)
  by_cases h1 : o1 = 0
  · by_cases h3 : o3 = 0
    · exact Or.inl ⟨h1, h3⟩
    · right
      rw [h1] at h
      have hV : V = 0 := by
        have : V * (o3 : ℂ) = 0 := by rw [← h]; simp
        exact (mul_eq_zero.mp this).resolve_right (by exact_mod_cast h3)
      simp [hV]
  · right
    have e1 : U * starRingEnd ℂ V * (o1 : ℂ) = (Complex.normSq V : ℂ) * (o3 : ℂ) := by
      rw [← Complex.mul_conj V]; linear_combination starRingEnd ℂ V * h
    have e2 := congrArg Complex.im e1
    rw [Complex.im_mul_ofReal, ← Complex.ofReal_mul, Complex.ofReal_im] at e2
    exact (mul_eq_zero.mp e2).resolve_right h1

end OMA.Erdos827Bezout



/- # Prover 22: the per-4-set fibre of RectPairs (R1.H2 of the poor-case leaf)

The R1.H2 piece is Def' ≥ 13321; by prover 11 (sord_le_two_rectPairs, M_le_of_rectPairs) it
follows from #RectPairs X ≤ 4661, where RectPairs X is the set of pairs (Q, Z), Q a 4-subset,
Z ⊆ Q a 2-subset that is centre-symmetric on a rectangular conic through Q (RectSym, copied
verbatim below from prover 11's bridge).

Here: two such pairs Z₁ = {x, y}, Z₂ = {x, b} in the same Q that SHARE a point force Q to be
orthocentric, or concyclic/collinear (Im of the cross ratio vanishes), or on a line. Hence in a
non-degenerate 4-set the admissible Z are pairwise disjoint, so there are at most 2 of them. -/

namespace OMA.Erdos827P22
open Finset OMA.Erdos827Bezout EuclideanGeometry

/-- Prover 11's RectSym (verbatim). -/
def RectSym (Q Z : Finset ℝ²) : Prop := ∃ A B D E F : ℝ, (A ≠ 0 ∨ B ≠ 0) ∧
  (∀ p ∈ Q, A * (p 0 ^ 2 - p 1 ^ 2) + 2 * B * (p 0 * p 1) + D * p 0 + E * p 1 + F = 0) ∧
  (∀ p ∈ Z, ∀ q ∈ Z, p ≠ q → (A ^ 2 + B ^ 2) * (p 0 + q 0) + (A * D + B * E) = 0 ∧
      (A ^ 2 + B ^ 2) * (p 1 + q 1) - (A * E - B * D) = 0)

lemma sq_sum_pos {A B : ℝ} (h : A ≠ 0 ∨ B ≠ 0) : 0 < A ^ 2 + B ^ 2 := by
  rcases h with h | h
  · have := pow_pos (abs_pos.mpr h) 2; rw [sq_abs] at this; nlinarith [sq_nonneg B]
  · have := pow_pos (abs_pos.mpr h) 2; rw [sq_abs] at this; nlinarith [sq_nonneg A]

/-- **Core.** Two rectangular conics through x, y, b, c, the first with x, y symmetric about its
centre, the second with x, b symmetric about its centre (y ≠ b). Then the four points are
orthocentric, or Im[(x-c)(y-b)·conj((x-y)(b-c))] = 0 (concyclic or collinear), or on one line. -/
theorem shared_point_degenerate (x y b c : ℝ²) (hyb : y ≠ b)
    (A₁ B₁ D₁ E₁ F₁ A₂ B₂ D₂ E₂ F₂ : ℝ) (h1 : A₁ ≠ 0 ∨ B₁ ≠ 0) (h2 : A₂ ≠ 0 ∨ B₂ ≠ 0)
    (hS : ∀ p ∈ ({x, y, b, c} : Set ℝ²),
      rconic A₁ B₁ D₁ E₁ F₁ p = 0 ∧ rconic A₂ B₂ D₂ E₂ F₂ p = 0)
    (s10 : (A₁ ^ 2 + B₁ ^ 2) * (x 0 + y 0) + (A₁ * D₁ + B₁ * E₁) = 0)
    (s11 : (A₁ ^ 2 + B₁ ^ 2) * (x 1 + y 1) - (A₁ * E₁ - B₁ * D₁) = 0)
    (s20 : (A₂ ^ 2 + B₂ ^ 2) * (x 0 + b 0) + (A₂ * D₂ + B₂ * E₂) = 0)
    (s21 : (A₂ ^ 2 + B₂ ^ 2) * (x 1 + b 1) - (A₂ * E₂ - B₂ * D₂) = 0) :
    ((x 0 - y 0) * (b 0 - c 0) + (x 1 - y 1) * (b 1 - c 1) = 0 ∧
      (x 0 - c 0) * (y 0 - b 0) + (x 1 - c 1) * (y 1 - b 1) = 0) ∨
    ((toC x - toC c) * (toC y - toC b)
      * starRingEnd ℂ ((toC x - toC y) * (toC b - toC c))).im = 0 ∨
    (∃ u v t : ℝ, (u ≠ 0 ∨ v ≠ 0) ∧ ∀ p ∈ ({x, y, b, c} : Set ℝ²), u * p 0 + v * p 1 + t = 0) := by
  by_cases hdet : A₁ * B₂ - A₂ * B₁ ≠ 0
  · rcases two_rconics_orthocentric_or_concyclic x y b c _ _ _ _ _ _ _ _ _ _ hdet hS with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  push_neg at hdet
  right; right
  set K := A₁ ^ 2 + B₁ ^ 2 with hK
  set s := A₁ * A₂ + B₁ * B₂ with hs
  have hKpos : 0 < K := sq_sum_pos h1
  have hK2pos : 0 < A₂ ^ 2 + B₂ ^ 2 := sq_sum_pos h2
  have hA : K * A₂ = s * A₁ := by linear_combination -B₁ * hdet
  have hB : K * B₂ = s * B₁ := by linear_combination A₁ * hdet
  have hs0 : s ≠ 0 := by
    intro h0
    have : K * (A₂ ^ 2 + B₂ ^ 2) = s ^ 2 + (A₁ * B₂ - A₂ * B₁) ^ 2 := by ring
    rw [h0, hdet] at this; nlinarith
  by_contra hno
  have hline : ∀ p ∈ ({x, y, b, c} : Set ℝ²),
      (s * D₁ - K * D₂) * p 0 + (s * E₁ - K * E₂) * p 1 + (s * F₁ - K * F₂) = 0 := by
    intro p hp
    obtain ⟨e1, e2⟩ := hS p hp
    unfold rconic at e1 e2
    linear_combination s * e1 - K * e2 + (p 0 ^ 2 - p 1 ^ 2) * hA + 2 * p 0 * p 1 * hB
  have hu : s * D₁ - K * D₂ = 0 := by
    by_contra hu; exact hno ⟨_, _, _, Or.inl hu, hline⟩
  have hv : s * E₁ - K * E₂ = 0 := by
    by_contra hv; exact hno ⟨_, _, _, Or.inr hv, hline⟩
  have c0 : K * (x 0 + b 0) + (A₁ * D₁ + B₁ * E₁) = 0 := by
    have e : s ^ 2 * (K * (x 0 + b 0) + (A₁ * D₁ + B₁ * E₁)) = 0 := by
      linear_combination K ^ 2 * s20 - (x 0 + b 0) * (K * A₂ + s * A₁) * hA
        - (x 0 + b 0) * (K * B₂ + s * B₁) * hB + K * A₂ * hu - s * D₁ * hA
        + K * B₂ * hv - s * E₁ * hB
    rcases mul_eq_zero.mp e with h | h
    · exact absurd (pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h) hs0
    · exact h
  have c1 : K * (x 1 + b 1) - (A₁ * E₁ - B₁ * D₁) = 0 := by
    have e : s ^ 2 * (K * (x 1 + b 1) - (A₁ * E₁ - B₁ * D₁)) = 0 := by
      linear_combination K ^ 2 * s21 - (x 1 + b 1) * (K * A₂ + s * A₁) * hA
        - (x 1 + b 1) * (K * B₂ + s * B₁) * hB - K * A₂ * hv + s * E₁ * hA
        + K * B₂ * hu - s * D₁ * hB
    rcases mul_eq_zero.mp e with h | h
    · exact absurd (pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h) hs0
    · exact h
  apply hyb
  have y0 : y 0 = b 0 := by
    have : K * (y 0 - b 0) = 0 := by linear_combination s10 - c0
    have := (mul_eq_zero.mp this).resolve_left hKpos.ne'; linarith
  have y1 : y 1 = b 1 := by
    have : K * (y 1 - b 1) = 0 := by linear_combination s11 - c1
    have := (mul_eq_zero.mp this).resolve_left hKpos.ne'; linarith
  ext i; fin_cases i
  · exact y0
  · exact y1

end OMA.Erdos827P22

#print axioms OMA.Erdos827P22.shared_point_degenerate


namespace OMA.Erdos827P22
open Finset OMA.Erdos827Bezout EuclideanGeometry

/-- Non-degenerate 4-set: no labelling is orthocentric, no labelling has a real cross ratio
(i.e. not concyclic, not collinear), and Q is not on a line. In general position only the
orthocentric clause is a real restriction. -/
def NonDeg (Q : Finset ℝ²) : Prop :=
  (∀ x ∈ Q, ∀ y ∈ Q, ∀ b ∈ Q, ∀ c ∈ Q, x ≠ y → x ≠ b → x ≠ c → y ≠ b → y ≠ c → b ≠ c →
    ¬ ((x 0 - y 0) * (b 0 - c 0) + (x 1 - y 1) * (b 1 - c 1) = 0 ∧
      (x 0 - c 0) * (y 0 - b 0) + (x 1 - c 1) * (y 1 - b 1) = 0) ∧
    ((toC x - toC c) * (toC y - toC b)
      * starRingEnd ℂ ((toC x - toC y) * (toC b - toC c))).im ≠ 0) ∧
  ¬ ∃ u v t : ℝ, (u ≠ 0 ∨ v ≠ 0) ∧ ∀ p ∈ Q, u * p 0 + v * p 1 + t = 0

lemma two_of_mem {Z : Finset ℝ²} (hZ : Z.card = 2) {p : ℝ²} (hp : p ∈ Z) :
    ∃ y, y ≠ p ∧ Z = {p, y} := by
  obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp hZ
  simp only [mem_insert, mem_singleton] at hp
  rcases hp with rfl | rfl
  · exact ⟨b, hab.symm, rfl⟩
  · exact ⟨a, hab, pair_comm _ _⟩

/-- In a non-degenerate 4-set, two distinct admissible pairs are disjoint. -/
theorem rectSym_disjoint {Q Z₁ Z₂ : Finset ℝ²} (hQ : Q.card = 4) (hnd : NonDeg Q)
    (hZ₁ : Z₁ ⊆ Q) (hZ₁c : Z₁.card = 2) (hZ₂ : Z₂ ⊆ Q) (hZ₂c : Z₂.card = 2)
    (h₁ : RectSym Q Z₁) (h₂ : RectSym Q Z₂) (hne : Z₁ ≠ Z₂) : Disjoint Z₁ Z₂ := by
  by_contra hd
  rw [Finset.not_disjoint_iff] at hd
  obtain ⟨x, hx1, hx2⟩ := hd
  obtain ⟨y, hyx, rfl⟩ := two_of_mem hZ₁c hx1
  obtain ⟨b, hbx, rfl⟩ := two_of_mem hZ₂c hx2
  have hyb : y ≠ b := by rintro rfl; exact hne rfl
  have hxQ : x ∈ Q := hZ₁ (by simp)
  have hyQ : y ∈ Q := hZ₁ (by simp)
  have hbQ : b ∈ Q := hZ₂ (by simp)
  have h3 : ({x, y, b} : Finset ℝ²).card = 3 := by
    rw [card_insert_of_notMem, card_pair hyb]
    simp only [mem_insert, mem_singleton, not_or]; exact ⟨hyx.symm, hbx.symm⟩
  have hsub : ({x, y, b} : Finset ℝ²) ⊆ Q := by
    intro z hz; simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl | rfl <;> assumption
  have h1c : (Q \ {x, y, b}).card = 1 := by rw [card_sdiff_of_subset hsub, hQ, h3]
  obtain ⟨c, hc⟩ := card_eq_one.mp h1c
  have hcQ : c ∈ Q \ {x, y, b} := by rw [hc]; simp
  simp only [mem_sdiff, mem_insert, mem_singleton, not_or] at hcQ
  obtain ⟨hcQ', hcx, hcy, hcb⟩ := hcQ
  have hQeq : ∀ p ∈ Q, p = x ∨ p = y ∨ p = b ∨ p = c := by
    intro p hp
    by_cases h : p ∈ ({x, y, b} : Finset ℝ²)
    · simp only [mem_insert, mem_singleton] at h; tauto
    · have : p ∈ Q \ {x, y, b} := mem_sdiff.mpr ⟨hp, h⟩
      rw [hc, mem_singleton] at this; tauto
  obtain ⟨A₁, B₁, D₁, E₁, F₁, hAB₁, hc₁, hs₁⟩ := h₁
  obtain ⟨A₂, B₂, D₂, E₂, F₂, hAB₂, hc₂, hs₂⟩ := h₂
  have hS : ∀ p ∈ ({x, y, b, c} : Set ℝ²),
      rconic A₁ B₁ D₁ E₁ F₁ p = 0 ∧ rconic A₂ B₂ D₂ E₂ F₂ p = 0 := by
    intro p hp
    have hpQ : p ∈ Q := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      rcases hp with rfl | rfl | rfl | rfl <;> assumption
    unfold rconic
    exact ⟨by linear_combination hc₁ p hpQ, by linear_combination hc₂ p hpQ⟩
  obtain ⟨s10, s11⟩ := hs₁ x (by simp) y (by simp) hyx.symm
  obtain ⟨s20, s21⟩ := hs₂ x (by simp) b (by simp) hbx.symm
  rcases shared_point_degenerate x y b c hyb _ _ _ _ _ _ _ _ _ _ hAB₁ hAB₂ hS s10 s11 s20 s21
    with h | h | ⟨u, v, t, huv, hl⟩
  · exact (hnd.1 x hxQ y hyQ b hbQ c hcQ' hyx.symm hbx.symm (Ne.symm hcx) hyb (Ne.symm hcy)
      (Ne.symm hcb)).1 h
  · exact (hnd.1 x hxQ y hyQ b hbQ c hcQ' hyx.symm hbx.symm (Ne.symm hcx) hyb (Ne.symm hcy)
      (Ne.symm hcb)).2 h
  · apply hnd.2
    refine ⟨u, v, t, huv, fun p hp => hl p ?_⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    exact hQeq p hp

open scoped Classical in
/-- **Fibre bound.** A non-degenerate 4-set carries at most 2 centre-symmetric pairs, i.e.
its fibre in RectPairs has at most 2 elements. -/
theorem rectSym_fibre_le_two {Q : Finset ℝ²} (hQ : Q.card = 4) (hnd : NonDeg Q) :
    ((Q.powersetCard 2).filter (fun Z => RectSym Q Z)).card ≤ 2 := by
  classical
  set Zs := (Q.powersetCard 2).filter (fun Z => RectSym Q Z) with hZs
  have hmem : ∀ Z ∈ Zs, Z ⊆ Q ∧ Z.card = 2 ∧ RectSym Q Z := by
    intro Z hZ; rw [hZs, mem_filter, mem_powersetCard] at hZ; exact ⟨hZ.1.1, hZ.1.2, hZ.2⟩
  have hdisj : (Zs : Set (Finset ℝ²)).PairwiseDisjoint id := by
    intro Z₁ h1 Z₂ h2 hne
    obtain ⟨a1, b1, c1⟩ := hmem Z₁ h1
    obtain ⟨a2, b2, c2⟩ := hmem Z₂ h2
    exact rectSym_disjoint hQ hnd a1 b1 a2 b2 c1 c2 hne
  have hcard := card_biUnion hdisj
  have hsub : Zs.biUnion id ⊆ Q := by
    intro p hp; obtain ⟨Z, hZ, hpZ⟩ := mem_biUnion.mp hp; exact (hmem Z hZ).1 hpZ
  have hsum : ∑ u ∈ Zs, (id u).card = 2 * Zs.card := by
    rw [sum_congr rfl (fun u hu => show (id u).card = 2 from (hmem u hu).2.1), sum_const, smul_eq_mul, mul_comm]
  have := card_le_card hsub
  omega

end OMA.Erdos827P22

#print axioms OMA.Erdos827P22.rectSym_disjoint
#print axioms OMA.Erdos827P22.rectSym_fibre_le_two
