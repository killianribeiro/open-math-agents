import FormalConjectures.ErdosProblems.«827»
import Mathlib

/-! Inversion about a vertex turns a radius-r fan into tangents of one circle. -/

namespace OMA.Erdos827Inversion
open Erdos827 EuclideanGeometry

/-- Inversion form of "p lies on the circle of centre o through a": with u = p - a and
v = o - a (so ‖v‖ = r), dist p o = r iff the inverted point u/‖u‖² lies on the line
⟪x, v⟫ = 1/2, which is tangent to the circle of radius 1/(2r) about a. -/
theorem dist_eq_iff_inner_inv {a p o : ℝ²} {r : ℝ} (hp : p ≠ a) (ho : dist a o = r) :
    dist p o = r ↔ inner ℝ ((‖p - a‖ ^ 2)⁻¹ • (p - a)) (o - a) = 1 / 2 := by
  have hr : 0 ≤ r := ho ▸ dist_nonneg
  have hu : ‖p - a‖ ≠ 0 := by simpa [sub_eq_zero] using hp
  have hv : ‖o - a‖ = r := by rw [← dist_eq_norm, dist_comm]; exact ho
  have key : dist p o ^ 2 = ‖p - a‖ ^ 2 - 2 * inner ℝ (p - a) (o - a) + r ^ 2 := by
    rw [dist_eq_norm, show p - o = (p - a) - (o - a) by abel, norm_sub_sq_real, hv]
  rw [real_inner_smul_left]
  constructor
  · intro h
    have h2 : ‖p - a‖ ^ 2 = 2 * inner ℝ (p - a) (o - a) := by
      have := key; rw [h] at this; linarith
    have hne : inner ℝ (p - a) (o - a) ≠ 0 := by
      intro h0; apply hu; rw [h0, mul_zero] at h2; exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h2
    rw [h2]; field_simp
  · intro h
    have hpos : 0 < ‖p - a‖ ^ 2 := by positivity
    have h2 : ‖p - a‖ ^ 2 = 2 * inner ℝ (p - a) (o - a) := by
      field_simp at h; linarith
    have : dist p o ^ 2 = r ^ 2 := by rw [key, h2]; ring
    exact (sq_eq_sq₀ dist_nonneg hr).mp this

/-- A triangle a b c has a circumscribed circle of radius r exactly when some centre o at
distance r from a has both inverted points (b - a)/‖b - a‖², (c - a)/‖c - a‖² on the line
⟪x, o - a⟫ = 1/2. After inversion about a, the chords of a radius-r fan at a are therefore
segments of lines tangent to the circle of radius 1/(2r) about a. -/
theorem onCircleOfRadius_iff_tangent {a b c : ℝ²} {r : ℝ} (hb : b ≠ a) (hc : c ≠ a) :
    OnCircleOfRadius {a, b, c} r ↔
      ∃ o : ℝ², dist a o = r ∧
        inner ℝ ((‖b - a‖ ^ 2)⁻¹ • (b - a)) (o - a) = 1 / 2 ∧
        inner ℝ ((‖c - a‖ ^ 2)⁻¹ • (c - a)) (o - a) = 1 / 2 := by
  constructor
  · rintro ⟨o, ho⟩
    have ha : dist a o = r := ho a (by simp)
    exact ⟨o, ha, (dist_eq_iff_inner_inv hb ha).mp (ho b (by simp)),
      (dist_eq_iff_inner_inv hc ha).mp (ho c (by simp))⟩
  · rintro ⟨o, ha, hbo, hco⟩
    refine ⟨o, fun p hp => ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact ha
    · exact (dist_eq_iff_inner_inv hb ha).mpr hbo
    · exact (dist_eq_iff_inner_inv hc ha).mpr hco

/-- Arithmetic core for the many-dense-vertices case (n_five_le.R1.H3.R3.H2): if at most 37
vertices carry radius classes of size at most 36 and the dense excess, the sum of e (e - 12),
reaches 23310, then at least 22 vertices have a radius class of size at least 25 (so their
radius-r fan is a max-degree-2 graph with at least 25 chords, i.e. after inversion at least 25
tangent segments of one circle). -/
theorem many_rich {β : Type*} (V : Finset β) (hV : V.card ≤ 37) (e : β → ℕ)
    (h36 : ∀ a ∈ V, e a ≤ 36) (hsum : 23310 ≤ ∑ a ∈ V, e a * (e a - 12)) :
    22 ≤ (V.filter (fun a => 25 ≤ e a)).card := by
  classical
  rw [← Finset.sum_filter_add_sum_filter_not V (fun a => 25 ≤ e a)] at hsum
  have hi : ∑ a ∈ V.filter (fun a => 25 ≤ e a), e a * (e a - 12) ≤
      (V.filter (fun a => 25 ≤ e a)).card * 864 := by
    rw [← smul_eq_mul]
    apply Finset.sum_le_card_nsmul
    intro a ha
    have h := h36 a (Finset.mem_filter.mp ha).1
    calc e a * (e a - 12) ≤ 36 * (36 - 12) := Nat.mul_le_mul h (Nat.sub_le_sub_right h 12)
      _ = 864 := by norm_num
  have hj : ∑ a ∈ V.filter (fun a => ¬ 25 ≤ e a), e a * (e a - 12) ≤
      (V.filter (fun a => ¬ 25 ≤ e a)).card * 288 := by
    rw [← smul_eq_mul]
    apply Finset.sum_le_card_nsmul
    intro a ha
    have h : e a ≤ 24 := by have := (Finset.mem_filter.mp ha).2; omega
    calc e a * (e a - 12) ≤ 24 * (24 - 12) := Nat.mul_le_mul h (Nat.sub_le_sub_right h 12)
      _ = 288 := by norm_num
  have hc := Finset.card_filter_add_card_filter_not (s := V) (fun a => 25 ≤ e a)
  omega

end OMA.Erdos827Inversion
