import Mathlib

/-! # Prover 39: circumradii on a rectangular hyperbola (normal form uv = 1) and the merge equation.
Erdős 827 n_five_le, leaf H3, poor case. See research/p39/NOTES.md.
Points of the hyperbola are P(t) = (t, t⁻¹). Every rectangular conic is similar to uv = 1, and every 4-cycle of a
radius class at a lies on a rectangular conic through a (P37 cyc4_parallelogram_conic), so these identities describe
all 4-cycles: with a = P(t₀), the cycle on the symmetric pairs {±t}, {±s} has radius ρ with
  4ρ(t₀ t s)² = (1+t₀²t²)(1+t₀²s²)(1+t²s²). -/

namespace OMA.Erdos827P39

/-- Squared circumradius polynomial of P(t₁), P(t₂), P(t₃). -/
def hypR (t₁ t₂ t₃ : ℝ) : ℝ := (1 + t₁^2*t₂^2) * (1 + t₁^2*t₃^2) * (1 + t₂^2*t₃^2)

/-- The circumcentre of P(t₁), P(t₂), P(t₃) on uv = 1 is ((Σt + 1/(t₁t₂t₃))/2, (Σ1/t + t₁t₂t₃)/2) and its
squared distance to each P(tᵢ) is hypR / (4 (t₁t₂t₃)²). -/
theorem hyp_centre_dist (t₁ t₂ t₃ : ℝ) (h₁ : t₁ ≠ 0) (h₂ : t₂ ≠ 0) (h₃ : t₃ ≠ 0) :
    let ox := (t₁ + t₂ + t₃ + (t₁*t₂*t₃)⁻¹) / 2
    let oy := (t₁⁻¹ + t₂⁻¹ + t₃⁻¹ + t₁*t₂*t₃) / 2
    4 * ((t₁ - ox)^2 + (t₁⁻¹ - oy)^2) * (t₁*t₂*t₃)^2 = hypR t₁ t₂ t₃ ∧
    4 * ((t₂ - ox)^2 + (t₂⁻¹ - oy)^2) * (t₁*t₂*t₃)^2 = hypR t₁ t₂ t₃ ∧
    4 * ((t₃ - ox)^2 + (t₃⁻¹ - oy)^2) * (t₁*t₂*t₃)^2 = hypR t₁ t₂ t₃ := by
  intro ox oy
  simp only [ox, oy, hypR]
  refine ⟨?_, ?_, ?_⟩ <;> (field_simp; ring)

/-- The same centre is at the same distance from the fourth point P(1/(t₁t₂t₃)): the circle through three points of
uv = 1 meets it again there (classical; this is the "4th concyclic point"). -/
theorem hyp_fourth_point (t₁ t₂ t₃ : ℝ) (h₁ : t₁ ≠ 0) (h₂ : t₂ ≠ 0) (h₃ : t₃ ≠ 0) :
    let ox := (t₁ + t₂ + t₃ + (t₁*t₂*t₃)⁻¹) / 2
    let oy := (t₁⁻¹ + t₂⁻¹ + t₃⁻¹ + t₁*t₂*t₃) / 2
    ((t₁*t₂*t₃)⁻¹ - ox)^2 + ((t₁*t₂*t₃)⁻¹⁻¹ - oy)^2 = (t₁ - ox)^2 + (t₁⁻¹ - oy)^2 := by
  intro ox oy
  simp only [ox, oy]
  field_simp; ring

/-- Uniqueness: ANY point (ox, oy) at common squared distance ρ from three distinct points of uv = 1 satisfies
4ρ(t₁t₂t₃)² = hypR. So the radius of a triangle on the hyperbola is given by the closed formula. -/
theorem hyp_circumradius (t₁ t₂ t₃ ox oy ρ : ℝ) (h₁ : t₁ ≠ 0) (h₂ : t₂ ≠ 0) (h₃ : t₃ ≠ 0)
    (h12 : t₁ ≠ t₂) (h13 : t₁ ≠ t₃) (h23 : t₂ ≠ t₃)
    (e₁ : (t₁ - ox)^2 + (t₁⁻¹ - oy)^2 = ρ) (e₂ : (t₂ - ox)^2 + (t₂⁻¹ - oy)^2 = ρ)
    (e₃ : (t₃ - ox)^2 + (t₃⁻¹ - oy)^2 = ρ) :
    4 * ρ * (t₁*t₂*t₃)^2 = hypR t₁ t₂ t₃ := by
  -- L_ij : t_i t_j (t_i + t_j) - 2 ox t_i t_j - (1/t_i + 1/t_j) + 2 oy = 0
  have L : ∀ a b : ℝ, a ≠ 0 → b ≠ 0 → a ≠ b →
      (a - ox)^2 + (a⁻¹ - oy)^2 = (b - ox)^2 + (b⁻¹ - oy)^2 →
      a*b*(a+b) - 2*ox*a*b - (a⁻¹ + b⁻¹) + 2*oy = 0 := by
    intro a b ha hb hab h
    have hs : a - b ≠ 0 := sub_ne_zero.mpr hab
    have : (a - b) * (a*b*(a+b) - 2*ox*a*b - (a⁻¹ + b⁻¹) + 2*oy) = 0 := by
      have h' : (a - ox)^2 + (a⁻¹ - oy)^2 - ((b - ox)^2 + (b⁻¹ - oy)^2) = 0 := by linarith
      have key : (a - b) * (a*b*(a+b) - 2*ox*a*b - (a⁻¹ + b⁻¹) + 2*oy)
          = a*b*((a - ox)^2 + (a⁻¹ - oy)^2 - ((b - ox)^2 + (b⁻¹ - oy)^2)) := by
        field_simp; ring
      rw [key, h', mul_zero]
    rcases mul_eq_zero.mp this with h0 | h0
    · exact absurd h0 hs
    · exact h0
  have L12 := L t₁ t₂ h₁ h₂ h12 (by rw [e₁, e₂])
  have L13 := L t₁ t₃ h₁ h₃ h13 (by rw [e₁, e₃])
  have hox : 2 * ox = t₁ + t₂ + t₃ + (t₁*t₂*t₃)⁻¹ := by
    have hs : t₁ * (t₂ - t₃) ≠ 0 := mul_ne_zero h₁ (sub_ne_zero.mpr h23)
    apply mul_left_cancel₀ hs
    have : t₁ * (t₂ - t₃) * (2 * ox) - t₁ * (t₂ - t₃) * (t₁ + t₂ + t₃ + (t₁*t₂*t₃)⁻¹) = 0 := by
      have k : t₁ * (t₂ - t₃) * (2 * ox) - t₁ * (t₂ - t₃) * (t₁ + t₂ + t₃ + (t₁*t₂*t₃)⁻¹)
          = -((t₁*t₂*(t₁+t₂) - 2*ox*t₁*t₂ - (t₁⁻¹ + t₂⁻¹) + 2*oy)
             - (t₁*t₃*(t₁+t₃) - 2*ox*t₁*t₃ - (t₁⁻¹ + t₃⁻¹) + 2*oy)) := by
        field_simp; ring
      rw [k, L12, L13]; ring
    linarith
  have hoy : 2 * oy = t₁⁻¹ + t₂⁻¹ + t₃⁻¹ + t₁*t₂*t₃ := by
    have : 2 * oy = (t₁⁻¹ + t₂⁻¹) - t₁*t₂*(t₁+t₂) + t₁*t₂*(2*ox) := by linarith
    rw [this, hox]; field_simp; ring
  have hx : ox = (t₁ + t₂ + t₃ + (t₁*t₂*t₃)⁻¹) / 2 := by linarith
  have hy : oy = (t₁⁻¹ + t₂⁻¹ + t₃⁻¹ + t₁*t₂*t₃) / 2 := by linarith
  rw [← e₁, hx, hy]
  exact (hyp_centre_dist t₁ t₂ t₃ h₁ h₂ h₃).1

/-- Merge function: with A = t₀², T = t², S = s², the cycle radius ρ satisfies 4Aρ = mergeG A T S. -/
noncomputable def mergeG (A T S : ℝ) : ℝ := (1 + A*T) * (1 + A*S) * (1 + T*S) / (T*S)

theorem hypR_eq_mergeG (t₀ t s : ℝ) (h₀ : t₀ ≠ 0) (ht : t ≠ 0) (hs : s ≠ 0) :
    t₀^2 * (hypR t₀ t s / (t₀*t*s)^2) = mergeG (t₀^2) (t^2) (s^2) := by
  unfold hypR mergeG; field_simp

/-- Partner law (Vieta): for fixed A, T > 0, the equation mergeG A T S = λ has at most two roots S, and two distinct
roots satisfy A·T·S·S' = 1. -/
theorem partner_product (A T S S' : ℝ) (hA : 0 ≤ A) (hT : 0 < T) (hS : S ≠ 0) (hS' : S' ≠ 0) (hne : S ≠ S')
    (h : mergeG A T S = mergeG A T S') : A * T * S * S' = 1 := by
  unfold mergeG at h
  have hT0 : T ≠ 0 := hT.ne'
  have h1 : 0 < 1 + A*T := by nlinarith
  rw [div_eq_div_iff (mul_ne_zero hT0 hS) (mul_ne_zero hT0 hS')] at h
  have key : (1 + A*T) * (S' - S) * (1 - A*T*S*S') * T = 0 := by linear_combination h
  have hT1 : (1 + A*T) * (S' - S) ≠ 0 := mul_ne_zero h1.ne' (sub_ne_zero.mpr (Ne.symm hne))
  rcases mul_eq_zero.mp key with h2 | h2
  · rcases mul_eq_zero.mp h2 with h3 | h3
    · exact absurd h3 hT1
    · linarith
  · exact absurd h2 hT0

/-- Geometric form: a = P(t₀), x = P(t), y = P(s), y' = P(s') on uv = 1, with triangles {a,x,y}, {a,x,y'} of the same
circumradius (same ρ in hyp_circumradius form) and s² ≠ s'² (y' is neither y nor its centre-mirror −… ). Then
(t₀ t s s')² = 1, i.e. s' = ±1/(t₀ t s): y' is the fourth point of the circle (a,x,y) (forbidden by no-4-concyclic) or
the centre-mirror of that fourth point. So for fixed x and a radius, the partners of x on one rectangular conic
through a form at most two centre-symmetric pairs. -/
theorem same_radius_partner (t₀ t s s' ρ : ℝ) (h₀ : t₀ ≠ 0) (ht : t ≠ 0) (hs : s ≠ 0) (hs' : s' ≠ 0)
    (hne : s^2 ≠ s'^2)
    (e : 4 * ρ * (t₀*t*s)^2 = hypR t₀ t s) (e' : 4 * ρ * (t₀*t*s')^2 = hypR t₀ t s') :
    (t₀ * t * s * s')^2 = 1 := by
  have g1 : mergeG (t₀^2) (t^2) (s^2) = t₀^2 * (4 * ρ) := by
    rw [← hypR_eq_mergeG t₀ t s h₀ ht hs, ← e]; field_simp
  have g2 : mergeG (t₀^2) (t^2) (s'^2) = t₀^2 * (4 * ρ) := by
    rw [← hypR_eq_mergeG t₀ t s' h₀ ht hs', ← e']; field_simp
  have hg : mergeG (t₀^2) (t^2) (s^2) = mergeG (t₀^2) (t^2) (s'^2) := by rw [g1, g2]
  have := partner_product (t₀^2) (t^2) (s^2) (s'^2) (sq_nonneg _) (by positivity)
    (pow_ne_zero 2 hs) (pow_ne_zero 2 hs') hne hg
  nlinarith [this]

/-- Free merges at a hyperbola vertex: if a is a vertex of K (t₀² = 1, i.e. K is symmetric in the axis through a),
the cycles (T,S) and (1/T,1/S) always have the same radius. So merges are NOT always independent equations. -/
theorem mergeG_vertex_symm (T S : ℝ) (hT : T ≠ 0) (hS : S ≠ 0) :
    mergeG 1 T⁻¹ S⁻¹ = mergeG 1 T S := by
  unfold mergeG; field_simp; ring

end OMA.Erdos827P39

#print axioms OMA.Erdos827P39.hyp_centre_dist
#print axioms OMA.Erdos827P39.hyp_fourth_point
#print axioms OMA.Erdos827P39.hyp_circumradius
#print axioms OMA.Erdos827P39.hypR_eq_mergeG
#print axioms OMA.Erdos827P39.partner_product
#print axioms OMA.Erdos827P39.same_radius_partner
#print axioms OMA.Erdos827P39.mergeG_vertex_symm
