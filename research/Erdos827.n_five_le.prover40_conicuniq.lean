import Mathlib

/-! # Prover 40b: uniqueness of the rectangular conic through a with a given centre (P37 format).

A rectangular conic  A(p0²−p1²) + 2B p0p1 + D p0 + E p1 + F = 0  (A ≠ 0 ∨ B ≠ 0) whose centre is s/2 satisfies
(P37 cyc4_parallelogram_conic format, with s = x + x'):
  (A²+B²) s0 + (AD + BE) = 0,   (A²+B²) s1 − (AE − BD) = 0.
Main theorem rect_conic_unique: two such conics with the same centre s/2, both through a and x, where
x ≠ a and x ≠ s − a (i.e. a is not the centre-mirror of x), are proportional. So for every midpoint c there is at
most ONE rectangular conic K_c through a centred at c containing a given point x ≠ a, 2c − a. -/

namespace OMA.Erdos827P40b

lemma sq_eq_cases {u0 u1 v0 v1 : ℝ} (hP : u0 ^ 2 - u1 ^ 2 = v0 ^ 2 - v1 ^ 2)
    (hQ : 2 * u0 * u1 = 2 * v0 * v1) : (u0 = v0 ∧ u1 = v1) ∨ (u0 = -v0 ∧ u1 = -v1) := by
  have e0 : (u0 - v0) * ((u0 + v0) ^ 2 + (u1 + v1) ^ 2) = 0 := by
    linear_combination (u0 + v0) * hP + (u1 + v1) * hQ
  have e1 : (u1 - v1) * ((u0 + v0) ^ 2 + (u1 + v1) ^ 2) = 0 := by
    linear_combination (u0 + v0) * hQ - (u1 + v1) * hP
  by_cases hs : (u0 + v0) ^ 2 + (u1 + v1) ^ 2 = 0
  · right
    have a0 : u0 + v0 = 0 := by nlinarith [sq_nonneg (u0 + v0), sq_nonneg (u1 + v1)]
    have a1 : u1 + v1 = 0 := by nlinarith [sq_nonneg (u0 + v0), sq_nonneg (u1 + v1)]
    constructor <;> linarith
  · left
    have a0 := (mul_eq_zero.mp e0).resolve_right hs
    have a1 := (mul_eq_zero.mp e1).resolve_right hs
    constructor <;> linarith

/-- The centre equations determine the linear part: D = −(A s0 + B s1), E = A s1 − B s0. -/
theorem centre_linear_part {A B D E s0 s1 : ℝ} (hAB : A ≠ 0 ∨ B ≠ 0)
    (h0 : (A ^ 2 + B ^ 2) * s0 + (A * D + B * E) = 0)
    (h1 : (A ^ 2 + B ^ 2) * s1 - (A * E - B * D) = 0) :
    D = -(A * s0 + B * s1) ∧ E = A * s1 - B * s0 := by
  have hpos : A ^ 2 + B ^ 2 ≠ 0 := by
    rcases hAB with h | h
    · have := pow_pos (abs_pos.mpr h) 2; rw [sq_abs] at this; nlinarith [sq_nonneg B]
    · have := pow_pos (abs_pos.mpr h) 2; rw [sq_abs] at this; nlinarith [sq_nonneg A]
  constructor
  · have : (A ^ 2 + B ^ 2) * (D + (A * s0 + B * s1)) = 0 := by linear_combination A * h0 + B * h1
    have := (mul_eq_zero.mp this).resolve_left hpos; linarith
  · have : (A ^ 2 + B ^ 2) * (E - (A * s1 - B * s0)) = 0 := by linear_combination B * h0 - A * h1
    have := (mul_eq_zero.mp this).resolve_left hpos; linarith

/-- **Uniqueness of K_c.** Two rectangular conics with the same centre s/2 through a and x (x ≠ a, x ≠ s − a)
are proportional. -/
theorem rect_conic_unique {a0 a1 x0 x1 s0 s1 A B D E F A' B' D' E' F' : ℝ}
    (hax : ¬ (a0 = x0 ∧ a1 = x1)) (hax' : ¬ (a0 + x0 = s0 ∧ a1 + x1 = s1))
    (hAB : A ≠ 0 ∨ B ≠ 0) (hAB' : A' ≠ 0 ∨ B' ≠ 0)
    (c0 : (A ^ 2 + B ^ 2) * s0 + (A * D + B * E) = 0)
    (c1 : (A ^ 2 + B ^ 2) * s1 - (A * E - B * D) = 0)
    (c0' : (A' ^ 2 + B' ^ 2) * s0 + (A' * D' + B' * E') = 0)
    (c1' : (A' ^ 2 + B' ^ 2) * s1 - (A' * E' - B' * D') = 0)
    (ha : A * (a0 ^ 2 - a1 ^ 2) + 2 * B * (a0 * a1) + D * a0 + E * a1 + F = 0)
    (hx : A * (x0 ^ 2 - x1 ^ 2) + 2 * B * (x0 * x1) + D * x0 + E * x1 + F = 0)
    (ha' : A' * (a0 ^ 2 - a1 ^ 2) + 2 * B' * (a0 * a1) + D' * a0 + E' * a1 + F' = 0)
    (hx' : A' * (x0 ^ 2 - x1 ^ 2) + 2 * B' * (x0 * x1) + D' * x0 + E' * x1 + F' = 0) :
    ∃ t : ℝ, A' = t * A ∧ B' = t * B ∧ D' = t * D ∧ E' = t * E ∧ F' = t * F := by
  obtain ⟨hD, hE⟩ := centre_linear_part hAB c0 c1
  obtain ⟨hD', hE'⟩ := centre_linear_part hAB' c0' c1'
  subst hD hE hD' hE'
  have k : A * ((a0 ^ 2 - a1 ^ 2 - s0 * a0 + s1 * a1) - (x0 ^ 2 - x1 ^ 2 - s0 * x0 + s1 * x1)) +
      B * ((2 * a0 * a1 - s1 * a0 - s0 * a1) - (2 * x0 * x1 - s1 * x0 - s0 * x1)) = 0 := by
    linear_combination ha - hx
  have k' : A' * ((a0 ^ 2 - a1 ^ 2 - s0 * a0 + s1 * a1) - (x0 ^ 2 - x1 ^ 2 - s0 * x0 + s1 * x1)) +
      B' * ((2 * a0 * a1 - s1 * a0 - s0 * a1) - (2 * x0 * x1 - s1 * x0 - s0 * x1)) = 0 := by
    linear_combination ha' - hx'
  set d1 := (a0 ^ 2 - a1 ^ 2 - s0 * a0 + s1 * a1) - (x0 ^ 2 - x1 ^ 2 - s0 * x0 + s1 * x1) with hd1
  set d2 := (2 * a0 * a1 - s1 * a0 - s0 * a1) - (2 * x0 * x1 - s1 * x0 - s0 * x1) with hd2
  have hd : d1 ≠ 0 ∨ d2 ≠ 0 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨z1, z2⟩ := hcon
    have hP0 : (a0 - s0 / 2) ^ 2 - (a1 - s1 / 2) ^ 2 = (x0 - s0 / 2) ^ 2 - (x1 - s1 / 2) ^ 2 := by
      rw [hd1] at z1; linear_combination z1
    have hQ0 : 2 * (a0 - s0 / 2) * (a1 - s1 / 2) = 2 * (x0 - s0 / 2) * (x1 - s1 / 2) := by
      rw [hd2] at z2; linear_combination z2
    rcases sq_eq_cases hP0 hQ0 with ⟨e0, e1⟩ | ⟨e0, e1⟩
    · exact hax ⟨by linarith, by linarith⟩
    · exact hax' ⟨by linarith, by linarith⟩
  have hcross : A * B' = A' * B := by
    have m1 : (A * B' - A' * B) * d1 = 0 := by linear_combination B' * k - B * k'
    have m2 : (A * B' - A' * B) * d2 = 0 := by linear_combination A * k' - A' * k
    rcases hd with h | h
    · have := (mul_eq_zero.mp m1).resolve_right h; linarith
    · have := (mul_eq_zero.mp m2).resolve_right h; linarith
  have hF : F = -(A * (a0 ^ 2 - a1 ^ 2 - s0 * a0 + s1 * a1) + B * (2 * a0 * a1 - s1 * a0 - s0 * a1)) := by
    linear_combination ha
  have hF' : F' = -(A' * (a0 ^ 2 - a1 ^ 2 - s0 * a0 + s1 * a1) +
      B' * (2 * a0 * a1 - s1 * a0 - s0 * a1)) := by
    linear_combination ha'
  by_cases hA : A ≠ 0
  · refine ⟨A' / A, by field_simp, ?_, ?_, ?_, ?_⟩
    · field_simp; linear_combination hcross
    · field_simp; linear_combination (-s1) * hcross
    · field_simp; linear_combination (-s0) * hcross
    · rw [hF, hF']; field_simp; linear_combination (-(2 * a0 * a1 - s1 * a0 - s0 * a1)) * hcross
  · push Not at hA
    have hB : B ≠ 0 := hAB.resolve_left (by simpa using hA)
    subst hA
    have hA' : A' = 0 := by
      have : A' * B = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_right hB
    subst hA'
    refine ⟨B' / B, by ring, by field_simp, ?_, ?_, ?_⟩
    · field_simp; ring
    · field_simp; ring
    · rw [hF, hF']; field_simp; ring

end OMA.Erdos827P40b

#print axioms OMA.Erdos827P40b.centre_linear_part
#print axioms OMA.Erdos827P40b.rect_conic_unique
