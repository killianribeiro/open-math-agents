import FormalConjectures.ErdosProblems.«827»
import Mathlib

/-! # Prover 31 (Erdős 827 n_five_le, leaf H3 at a vertex, poor case).
Infrastructure (dist_sq_coord … same_radius_iff) is a verbatim copy of prover 28's section Kap,
namespace renamed.  New: refl_core, refl_cross, kap_reflect, same_radius_reflect, kap_four_cycle.
See research/p31/NOTES.md. -/

open Erdos827 EuclideanGeometry Finset

namespace OMA.Erdos827P31
namespace Kap
lemma dist_sq_coord (p q : ℝ²) : dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two, Real.dist_eq, Real.dist_eq,
    sq_abs, sq_abs]

lemma dist_eq_sqrt_coord (p q : ℝ²) : dist p q = Real.sqrt ((p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2) := by
  rw [← dist_sq_coord, Real.sqrt_sq dist_nonneg]

/-- Orientation determinant (same convention as prover 11): (c - b) × (x - b). -/
def cr (b0 b1 c0 c1 x0 x1 : ℝ) : ℝ := (c0 - b0) * (x1 - b1) - (c1 - b1) * (x0 - b0)

/-- abc = 4R·area as a polynomial identity on the circle equations (centre w, origin a = 0). -/
theorem radius_key (u0 u1 v0 v1 w0 w1 r : ℝ) (h0 : w0 ^ 2 + w1 ^ 2 = r ^ 2)
    (h1 : (u0 - w0) ^ 2 + (u1 - w1) ^ 2 = r ^ 2) (h2 : (v0 - w0) ^ 2 + (v1 - w1) ^ 2 = r ^ 2) :
    4 * r ^ 2 * (u0 * v1 - u1 * v0) ^ 2 =
      (u0 ^ 2 + u1 ^ 2) * (v0 ^ 2 + v1 ^ 2) * ((u0 - v0) ^ 2 + (u1 - v1) ^ 2) := by
  have hA := h1; have hB := h2
  linear_combination (-4 * (u0 * v1 - u1 * v0) ^ 2) * h0 +
    (-v1 * ((2 * (u0 * w0 + u1 * w1)) * v1 - (2 * (v0 * w0 + v1 * w1)) * u1 +
        ((u0 ^ 2 + u1 ^ 2) * v1 - (v0 ^ 2 + v1 ^ 2) * u1)) +
      v0 * ((2 * (v0 * w0 + v1 * w1)) * u0 - (2 * (u0 * w0 + u1 * w1)) * v0 +
        ((v0 ^ 2 + v1 ^ 2) * u0 - (u0 ^ 2 + u1 ^ 2) * v0))) * (h1 - h0) +
    (u1 * ((2 * (u0 * w0 + u1 * w1)) * v1 - (2 * (v0 * w0 + v1 * w1)) * u1 +
        ((u0 ^ 2 + u1 ^ 2) * v1 - (v0 ^ 2 + v1 ^ 2) * u1)) -
      u0 * ((2 * (v0 * w0 + v1 * w1)) * u0 - (2 * (u0 * w0 + u1 * w1)) * v0 +
        ((v0 ^ 2 + v1 ^ 2) * u0 - (u0 ^ 2 + u1 ^ 2) * v0))) * (h2 - h0)

/-- The product of squared side lengths of triangle a x y (prover 11's right-hand side). -/
noncomputable def Nprod (a x y : ℝ²) : ℝ :=
  ((a 0 - y 0) ^ 2 + (a 1 - y 1) ^ 2) * ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2) *
    ((a 0 - x 0) ^ 2 + (a 1 - x 1) ^ 2)

/-- Any circle of radius r through a, x, y satisfies r² · 4 cr² = N (no existence assumption). -/
theorem radius_identity {a x y : ℝ²} {r : ℝ} (h : OnCircleOfRadius {a, x, y} r) :
    r ^ 2 * (4 * cr (a 0) (a 1) (x 0) (x 1) (y 0) (y 1) ^ 2) = Nprod a x y := by
  obtain ⟨o, ho⟩ := h
  have ha := ho a (by simp); have hx := ho x (by simp); have hy := ho y (by simp)
  have ea := dist_sq_coord a o; have ex := dist_sq_coord x o; have ey := dist_sq_coord y o
  rw [ha] at ea; rw [hx] at ex; rw [hy] at ey
  have K := radius_key (x 0 - a 0) (x 1 - a 1) (y 0 - a 0) (y 1 - a 1) (o 0 - a 0) (o 1 - a 1) r
    (by linear_combination -ea) (by linear_combination -ex) (by linear_combination -ey)
  unfold cr Nprod
  linear_combination K

/-- Circumcircle of a non-degenerate triangle (copied from prover 11's circum_exists). -/
theorem circum_exists (b c x : ℝ²) (hk : cr (b 0) (b 1) (c 0) (c 1) (x 0) (x 1) ≠ 0) :
    ∃ r : ℝ, 0 ≤ r ∧ OnCircleOfRadius {b, c, x} r := by
  set k := cr (b 0) (b 1) (c 0) (c 1) (x 0) (x 1) with hkdef
  set u0 := c 0 - b 0; set u1 := c 1 - b 1; set v0 := x 0 - b 0; set v1 := x 1 - b 1
  set o0 := b 0 + ((u0 ^ 2 + u1 ^ 2) * v1 - (v0 ^ 2 + v1 ^ 2) * u1) / (2 * k) with ho0
  set o1 := b 1 + ((v0 ^ 2 + v1 ^ 2) * u0 - (u0 ^ 2 + u1 ^ 2) * v0) / (2 * k) with ho1
  have hk' : k = u0 * v1 - u1 * v0 := by rw [hkdef]; unfold cr; ring
  let o : ℝ² := !₂[o0, o1]
  have e0 : o 0 = o0 := rfl
  have e1 : o 1 = o1 := rfl
  set S := (b 0 - o0) ^ 2 + (b 1 - o1) ^ 2 with hS
  refine ⟨Real.sqrt S, Real.sqrt_nonneg _, ⟨o, ?_⟩⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rw [dist_eq_sqrt_coord, e0, e1]
  congr 1
  rcases hp with rfl | rfl | rfl
  · rfl
  · rw [hS, ho0, ho1]; field_simp; rw [hk']; ring
  · rw [hS, ho0, ho1]; field_simp; rw [hk']; ring

lemma sumsq_pos {p q : ℝ} (h : p ≠ 0 ∨ q ≠ 0) : 0 < p ^ 2 + q ^ 2 := by
  rcases h with h | h
  · have := pow_pos (abs_pos.mpr h) 2; rw [sq_abs] at this; nlinarith [sq_nonneg q]
  · have := pow_pos (abs_pos.mpr h) 2; rw [sq_abs] at this; nlinarith [sq_nonneg p]

/-- A non-degenerate triangle has N > 0. -/
theorem Nprod_pos {a x y : ℝ²} (hk : cr (a 0) (a 1) (x 0) (x 1) (y 0) (y 1) ≠ 0) :
    0 < Nprod a x y := by
  unfold Nprod
  have h1 : a 0 - y 0 ≠ 0 ∨ a 1 - y 1 ≠ 0 := by
    by_contra h; push Not at h; apply hk; unfold cr
    have e0 : y 0 = a 0 := by linarith [h.1]
    have e1 : y 1 = a 1 := by linarith [h.2]
    rw [e0, e1]; ring
  have h2 : x 0 - y 0 ≠ 0 ∨ x 1 - y 1 ≠ 0 := by
    by_contra h; push Not at h; apply hk; unfold cr
    have e0 : y 0 = x 0 := by linarith [h.1]
    have e1 : y 1 = x 1 := by linarith [h.2]
    rw [e0, e1]; ring
  have h3 : a 0 - x 0 ≠ 0 ∨ a 1 - x 1 ≠ 0 := by
    by_contra h; push Not at h; apply hk; unfold cr
    have e0 : x 0 = a 0 := by linarith [h.1]
    have e1 : x 1 = a 1 := by linarith [h.2]
    rw [e0, e1]; ring
  have := sumsq_pos h1; have := sumsq_pos h2; have := sumsq_pos h3
  positivity

/-- The centre-free class invariant: kap a x y = 1 / (4 R(a,x,y)²). -/
noncomputable def kap (a x y : ℝ²) : ℝ := cr (a 0) (a 1) (x 0) (x 1) (y 0) (y 1) ^ 2 / Nprod a x y

/-- Radius classes at a are exactly the level sets of kap (non-degenerate triangles). -/
theorem same_radius_iff {a x y x' y' : ℝ²} (hk : cr (a 0) (a 1) (x 0) (x 1) (y 0) (y 1) ≠ 0)
    (hk' : cr (a 0) (a 1) (x' 0) (x' 1) (y' 0) (y' 1) ≠ 0) :
    (∃ r, OnCircleOfRadius {a, x, y} r ∧ OnCircleOfRadius {a, x', y'} r) ↔ kap a x y = kap a x' y' := by
  have hN := Nprod_pos hk; have hN' := Nprod_pos hk'
  unfold kap
  rw [div_eq_div_iff hN.ne' hN'.ne']
  constructor
  · rintro ⟨r, h1, h2⟩
    have K1 := radius_identity h1; have K2 := radius_identity h2
    linear_combination (cr (a 0) (a 1) (x' 0) (x' 1) (y' 0) (y' 1) ^ 2) * K1 -
      (cr (a 0) (a 1) (x 0) (x 1) (y 0) (y 1) ^ 2) * K2
  · intro heq
    obtain ⟨r1, hr1, h1⟩ := circum_exists a x y hk
    obtain ⟨r2, hr2, h2⟩ := circum_exists a x' y' hk'
    have K1 := radius_identity h1; have K2 := radius_identity h2
    set c := cr (a 0) (a 1) (x 0) (x 1) (y 0) (y 1)
    set c' := cr (a 0) (a 1) (x' 0) (x' 1) (y' 0) (y' 1)
    have hc : 0 < 4 * c ^ 2 * c' ^ 2 := by
      have := pow_pos (abs_pos.mpr hk) 2; have := pow_pos (abs_pos.mpr hk') 2
      rw [sq_abs] at *; positivity
    have hsq : r1 ^ 2 = r2 ^ 2 := by
      apply mul_right_cancel₀ hc.ne'
      linear_combination c' ^ 2 * K1 - c ^ 2 * K2 - heq
    have hm : (r1 - r2) * (r1 + r2) = 0 := by linear_combination hsq
    have hr : r1 = r2 := by
      rcases mul_eq_zero.mp hm with h | h
      · linarith
      · linarith
    exact ⟨r1, h1, hr ▸ h2⟩


/- ## Prover 31: the reflection identity (converse direction of prover 11's mirror_rect_conic)

If a, p, q lie on one rectangular conic A(x²-y²)+2Bxy+Dx+Ey+F = 0 (A ≠ 0 ∨ B ≠ 0) and p' is the
mirror image of p in the conic's centre (written exactly as in the poor-case hypothesis), then the
triangles a p q and a p' q have the same circumradius.  Consequently every symmetric pair {p,p'} of
a rectangular conic H through a, together with any third point q of X on H, produces a vertex q of
degree 2 in one radius class at a, and two symmetric pairs give a 4-cycle class (parallelogram cycle).
This is the mechanism behind all known poor-case configurations with D_a ≥ 250. -/

/-- Core polynomial identity, centre at the origin, s = -p. -/
theorem refl_core (a0 a1 p0 p1 q0 q1 s0 s1 A B : ℝ) (hAB : A ≠ 0 ∨ B ≠ 0)
    (hs0 : s0 = -p0) (hs1 : s1 = -p1)
    (h1 : A * ((a0 ^ 2 - a1 ^ 2) - (p0 ^ 2 - p1 ^ 2)) + B * (2 * a0 * a1 - 2 * p0 * p1) = 0)
    (h2 : A * ((q0 ^ 2 - q1 ^ 2) - (p0 ^ 2 - p1 ^ 2)) + B * (2 * q0 * q1 - 2 * p0 * p1) = 0) :
    cr a0 a1 p0 p1 q0 q1 ^ 2 *
        (((a0 - q0) ^ 2 + (a1 - q1) ^ 2) * ((s0 - q0) ^ 2 + (s1 - q1) ^ 2) * ((a0 - s0) ^ 2 + (a1 - s1) ^ 2)) =
      cr a0 a1 s0 s1 q0 q1 ^ 2 *
        (((a0 - q0) ^ 2 + (a1 - q1) ^ 2) * ((p0 - q0) ^ 2 + (p1 - q1) ^ 2) * ((a0 - p0) ^ 2 + (a1 - p1) ^ 2)) := by
  subst hs0 hs1
  set Δ := ((a0 ^ 2 - a1 ^ 2) - (p0 ^ 2 - p1 ^ 2)) * (2 * q0 * q1 - 2 * p0 * p1) -
    ((q0 ^ 2 - q1 ^ 2) - (p0 ^ 2 - p1 ^ 2)) * (2 * a0 * a1 - 2 * p0 * p1) with hΔ
  have hA : A * Δ = 0 := by
    rw [hΔ]; linear_combination (2 * q0 * q1 - 2 * p0 * p1) * h1 - (2 * a0 * a1 - 2 * p0 * p1) * h2
  have hB : B * Δ = 0 := by
    rw [hΔ]; linear_combination ((a0 ^ 2 - a1 ^ 2) - (p0 ^ 2 - p1 ^ 2)) * h2 -
      ((q0 ^ 2 - q1 ^ 2) - (p0 ^ 2 - p1 ^ 2)) * h1
  have h0 : Δ = 0 := by
    rcases hAB with h | h
    · exact (mul_eq_zero.mp hA).resolve_left h
    · exact (mul_eq_zero.mp hB).resolve_left h
  unfold cr
  linear_combination (-2 * (a0 ^ 2 - 2 * a0 * q0 + a1 ^ 2 - 2 * a1 * q1 + q0 ^ 2 + q1 ^ 2) *
    (-a0 ^ 2 * p0 * q1 + a0 ^ 2 * p1 * q0 + a0 * p0 ^ 2 * p1 + a0 * p1 ^ 3 - a0 * p1 * q0 ^ 2 -
      a0 * p1 * q1 ^ 2 - a1 ^ 2 * p0 * q1 + a1 ^ 2 * p1 * q0 - a1 * p0 ^ 3 - a1 * p0 * p1 ^ 2 +
      a1 * p0 * q0 ^ 2 + a1 * p0 * q1 ^ 2 + p0 ^ 3 * q1 - p0 ^ 2 * p1 * q0 + p0 * p1 ^ 2 * q1 -
      p1 ^ 3 * q0)) * h0

/-- Cross-multiplied reflection identity in the poor-case conic format. -/
theorem refl_cross {a p q p' : ℝ²} {A B D E F : ℝ} (hAB : A ≠ 0 ∨ B ≠ 0)
    (ha : A * (a 0 ^ 2 - a 1 ^ 2) + 2 * B * (a 0 * a 1) + D * a 0 + E * a 1 + F = 0)
    (hp : A * (p 0 ^ 2 - p 1 ^ 2) + 2 * B * (p 0 * p 1) + D * p 0 + E * p 1 + F = 0)
    (hq : A * (q 0 ^ 2 - q 1 ^ 2) + 2 * B * (q 0 * q 1) + D * q 0 + E * q 1 + F = 0)
    (hs0 : (A ^ 2 + B ^ 2) * (p 0 + p' 0) + (A * D + B * E) = 0)
    (hs1 : (A ^ 2 + B ^ 2) * (p 1 + p' 1) - (A * E - B * D) = 0) :
    cr (a 0) (a 1) (p 0) (p 1) (q 0) (q 1) ^ 2 * Nprod a p' q =
      cr (a 0) (a 1) (p' 0) (p' 1) (q 0) (q 1) ^ 2 * Nprod a p q := by
  have Kpos : 0 < A ^ 2 + B ^ 2 := sumsq_pos hAB
  have Kne : A ^ 2 + B ^ 2 ≠ 0 := Kpos.ne'
  obtain ⟨h0, hh0⟩ : ∃ h0 : ℝ, h0 = -(A * D + B * E) / (2 * (A ^ 2 + B ^ 2)) := ⟨_, rfl⟩
  obtain ⟨h1, hh1⟩ : ∃ h1 : ℝ, h1 = (A * E - B * D) / (2 * (A ^ 2 + B ^ 2)) := ⟨_, rfl⟩
  have hD : D = -2 * (A * h0 + B * h1) := by rw [hh0, hh1]; field_simp; ring
  have hE : E = 2 * (A * h1 - B * h0) := by rw [hh0, hh1]; field_simp; ring
  have s0 : p' 0 - h0 = -(p 0 - h0) := by
    rw [hh0]; field_simp; linear_combination 2 * hs0
  have s1 : p' 1 - h1 = -(p 1 - h1) := by
    rw [hh1]; field_simp; linear_combination 2 * hs1
  have core := refl_core (a 0 - h0) (a 1 - h1) (p 0 - h0) (p 1 - h1) (q 0 - h0) (q 1 - h1)
    (p' 0 - h0) (p' 1 - h1) A B hAB s0 s1
    (by linear_combination (ha - hp) - (a 0 - p 0) * hD - (a 1 - p 1) * hE)
    (by linear_combination (hq - hp) - (q 0 - p 0) * hD - (q 1 - p 1) * hE)
  have t0 : ∀ x y : ℝ, (x - h0) - (y - h0) = x - y := fun x y => by ring
  have t1 : ∀ x y : ℝ, (x - h1) - (y - h1) = x - y := fun x y => by ring
  unfold cr at core
  simp only [t0, t1] at core
  unfold cr Nprod
  linear_combination core

/-- **Reflection identity (kap form).** -/
theorem kap_reflect {a p q p' : ℝ²} {A B D E F : ℝ} (hAB : A ≠ 0 ∨ B ≠ 0)
    (ha : A * (a 0 ^ 2 - a 1 ^ 2) + 2 * B * (a 0 * a 1) + D * a 0 + E * a 1 + F = 0)
    (hp : A * (p 0 ^ 2 - p 1 ^ 2) + 2 * B * (p 0 * p 1) + D * p 0 + E * p 1 + F = 0)
    (hq : A * (q 0 ^ 2 - q 1 ^ 2) + 2 * B * (q 0 * q 1) + D * q 0 + E * q 1 + F = 0)
    (hs0 : (A ^ 2 + B ^ 2) * (p 0 + p' 0) + (A * D + B * E) = 0)
    (hs1 : (A ^ 2 + B ^ 2) * (p 1 + p' 1) - (A * E - B * D) = 0)
    (hk : cr (a 0) (a 1) (p 0) (p 1) (q 0) (q 1) ≠ 0)
    (hk' : cr (a 0) (a 1) (p' 0) (p' 1) (q 0) (q 1) ≠ 0) :
    kap a p q = kap a p' q := by
  unfold kap
  rw [div_eq_div_iff (Nprod_pos hk).ne' (Nprod_pos hk').ne']
  exact refl_cross hAB ha hp hq hs0 hs1

/-- **Reflection identity (circle form).** Under the same hypotheses, a p q and a p' q lie on
circles of one common radius. -/
theorem same_radius_reflect {a p q p' : ℝ²} {A B D E F : ℝ} (hAB : A ≠ 0 ∨ B ≠ 0)
    (ha : A * (a 0 ^ 2 - a 1 ^ 2) + 2 * B * (a 0 * a 1) + D * a 0 + E * a 1 + F = 0)
    (hp : A * (p 0 ^ 2 - p 1 ^ 2) + 2 * B * (p 0 * p 1) + D * p 0 + E * p 1 + F = 0)
    (hq : A * (q 0 ^ 2 - q 1 ^ 2) + 2 * B * (q 0 * q 1) + D * q 0 + E * q 1 + F = 0)
    (hs0 : (A ^ 2 + B ^ 2) * (p 0 + p' 0) + (A * D + B * E) = 0)
    (hs1 : (A ^ 2 + B ^ 2) * (p 1 + p' 1) - (A * E - B * D) = 0)
    (hk : cr (a 0) (a 1) (p 0) (p 1) (q 0) (q 1) ≠ 0)
    (hk' : cr (a 0) (a 1) (p' 0) (p' 1) (q 0) (q 1) ≠ 0) :
    ∃ r, OnCircleOfRadius {a, p, q} r ∧ OnCircleOfRadius {a, p', q} r :=
  (same_radius_iff hk hk').mpr (kap_reflect hAB ha hp hq hs0 hs1 hk hk')

/-- **Parallelogram 4-cycle.** Two symmetric pairs {p,p'}, {q,q'} of one rectangular conic through a:
the four triangles a p q, a p' q, a p q', a p' q' all have kap equal (one radius class at a). -/
theorem kap_four_cycle {a p q p' q' : ℝ²} {A B D E F : ℝ} (hAB : A ≠ 0 ∨ B ≠ 0)
    (ha : A * (a 0 ^ 2 - a 1 ^ 2) + 2 * B * (a 0 * a 1) + D * a 0 + E * a 1 + F = 0)
    (hp : A * (p 0 ^ 2 - p 1 ^ 2) + 2 * B * (p 0 * p 1) + D * p 0 + E * p 1 + F = 0)
    (hq : A * (q 0 ^ 2 - q 1 ^ 2) + 2 * B * (q 0 * q 1) + D * q 0 + E * q 1 + F = 0)
    (hp' : A * (p' 0 ^ 2 - p' 1 ^ 2) + 2 * B * (p' 0 * p' 1) + D * p' 0 + E * p' 1 + F = 0)
    (hps0 : (A ^ 2 + B ^ 2) * (p 0 + p' 0) + (A * D + B * E) = 0)
    (hps1 : (A ^ 2 + B ^ 2) * (p 1 + p' 1) - (A * E - B * D) = 0)
    (hqs0 : (A ^ 2 + B ^ 2) * (q 0 + q' 0) + (A * D + B * E) = 0)
    (hqs1 : (A ^ 2 + B ^ 2) * (q 1 + q' 1) - (A * E - B * D) = 0)
    (k1 : cr (a 0) (a 1) (p 0) (p 1) (q 0) (q 1) ≠ 0)
    (k2 : cr (a 0) (a 1) (p' 0) (p' 1) (q 0) (q 1) ≠ 0)
    (k3 : cr (a 0) (a 1) (q' 0) (q' 1) (p 0) (p 1) ≠ 0)
    (k4 : cr (a 0) (a 1) (q' 0) (q' 1) (p' 0) (p' 1) ≠ 0)
    (k1' : cr (a 0) (a 1) (q 0) (q 1) (p 0) (p 1) ≠ 0)
    (k2' : cr (a 0) (a 1) (q 0) (q 1) (p' 0) (p' 1) ≠ 0) :
    kap a p q = kap a p' q ∧ kap a p q = kap a q' p ∧ kap a p q = kap a q' p' := by
  have e1 := kap_reflect hAB ha hp hq hps0 hps1 k1 k2
  have e2 := kap_reflect hAB ha hq hp hqs0 hqs1 k1' k3
  have e3 := kap_reflect hAB ha hq hp' hqs0 hqs1 k2' k4
  have sym : ∀ x y : ℝ², kap a x y = kap a y x := by
    intro x y; unfold kap Nprod cr; congr 1 <;> ring
  refine ⟨e1, ?_, ?_⟩
  · rw [sym p q, e2]
  · rw [e1, sym p' q, e3]

end Kap
end OMA.Erdos827P31

#print axioms OMA.Erdos827P31.Kap.refl_core
#print axioms OMA.Erdos827P31.Kap.refl_cross
#print axioms OMA.Erdos827P31.Kap.kap_reflect
#print axioms OMA.Erdos827P31.Kap.same_radius_reflect
#print axioms OMA.Erdos827P31.Kap.kap_four_cycle
