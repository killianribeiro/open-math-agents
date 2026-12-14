import FormalConjectures.ErdosProblems.«827»
import Mathlib

/-! # Erdős 827 n_five_le, poor case (prover 19): rectangular conics carry ≤ 24 points

The leaf's "poor" hypothesis bounds by 12 the subsets Z of X on a rectangular conic with no two
distinct points symmetric about the conic's centre. Splitting the points of the conic by a
lexicographic half-plane through the centre gives two such subsets, so EVERY rectangular conic
carries at most 24 points of X (rconic_card_le_24), with no symmetry hypothesis.

Relevance to H3 (see research/p19/NOTES.md): with a at the origin, the mirror condition at y for
the pair {x, z} (R(a y x) = R(a y z)) says y lies on the rectangular hyperbola H_xz through a that is
centred at the midpoint of xz (prover 11, mirror_rect_conic, edge {a, y}). Hence each pair {x, z}
contributes at most |X ∩ H_xz| - 3 ≤ 21 to D. -/

namespace OMA.Erdos827P19
open Finset EuclideanGeometry Erdos827

/-- The poor-case hypothesis, verbatim from H3. -/
def Poor (X : Finset ℝ²) : Prop :=
  ∀ (A B D E F : ℝ), (A ≠ 0 ∨ B ≠ 0) → ∀ Z ⊆ X,
    (∀ p ∈ Z, A * (p 0 ^ 2 - p 1 ^ 2) + 2 * B * (p 0 * p 1) + D * p 0 + E * p 1 + F = 0) →
    (∀ p ∈ Z, ∀ q ∈ Z, p ≠ q →
      (A ^ 2 + B ^ 2) * (p 0 + q 0) + (A * D + B * E) ≠ 0 ∨
      (A ^ 2 + B ^ 2) * (p 1 + q 1) - (A * E - B * D) ≠ 0) →
    Z.card ≤ 12

lemma ext2 {p q : ℝ²} (h0 : p 0 = q 0) (h1 : p 1 = q 1) : p = q := by
  ext i; fin_cases i <;> simp [h0, h1]

/-- **Every rectangular conic carries at most 24 points of X** in the poor case. -/
theorem rconic_card_le_24 {X : Finset ℝ²} (poor : Poor X) (A B D E F : ℝ) (hAB : A ≠ 0 ∨ B ≠ 0)
    (S : Finset ℝ²) (hSX : S ⊆ X)
    (hS : ∀ p ∈ S, A * (p 0 ^ 2 - p 1 ^ 2) + 2 * B * (p 0 * p 1) + D * p 0 + E * p 1 + F = 0) :
    S.card ≤ 24 := by
  set K := A ^ 2 + B ^ 2 with hK
  have Kpos : 0 < K := by
    rcases hAB with h | h
    · have := pow_pos (abs_pos.mpr h) 2; rw [sq_abs] at this; positivity
    · have := pow_pos (abs_pos.mpr h) 2; rw [sq_abs] at this; positivity
  set α := -(A * D + B * E) with hα
  set β := A * E - B * D with hβ
  let c : ℝ² → Prop := fun p => 2 * (K * p 0) < α ∨ (2 * (K * p 0) = α ∧ 2 * (K * p 1) ≤ β)
  have sym : ∀ p q : ℝ², (A ^ 2 + B ^ 2) * (p 0 + q 0) + (A * D + B * E) = 0 →
      (A ^ 2 + B ^ 2) * (p 1 + q 1) - (A * E - B * D) = 0 →
      K * p 0 + K * q 0 = α ∧ K * p 1 + K * q 1 = β := by
    intro p q h0 h1; constructor <;> [linear_combination h0; linear_combination h1]
  have inj : ∀ p q : ℝ², K * p 0 = K * q 0 → K * p 1 = K * q 1 → p = q := fun p q h0 h1 =>
    ext2 (mul_left_cancel₀ Kpos.ne' h0) (mul_left_cancel₀ Kpos.ne' h1)
  have h1 : (S.filter c).card ≤ 12 := by
    refine poor A B D E F hAB _ ((filter_subset _ _).trans hSX)
      (fun p hp => hS p (mem_filter.mp hp).1) ?_
    intro p hp q hq hpq
    by_contra hcon
    simp only [ne_eq, not_or, not_not] at hcon
    obtain ⟨e0, e1⟩ := sym p q hcon.1 hcon.2
    have cp := (mem_filter.mp hp).2
    have cq := (mem_filter.mp hq).2
    apply hpq
    rcases cp with cp | ⟨cp0, cp1⟩ <;> rcases cq with cq | ⟨cq0, cq1⟩
    · exfalso; linarith
    · exfalso; linarith
    · exfalso; linarith
    · exact inj p q (by linarith) (by linarith)
  have h2 : (S.filter (fun p => ¬ c p)).card ≤ 12 := by
    refine poor A B D E F hAB _ ((filter_subset _ _).trans hSX)
      (fun p hp => hS p (mem_filter.mp hp).1) ?_
    intro p hp q hq hpq
    by_contra hcon
    simp only [ne_eq, not_or, not_not] at hcon
    obtain ⟨e0, e1⟩ := sym p q hcon.1 hcon.2
    have cp := (mem_filter.mp hp).2
    have cq := (mem_filter.mp hq).2
    simp only [c, not_or, not_and, not_le, not_lt] at cp cq
    obtain ⟨cp0, cp1⟩ := cp
    obtain ⟨cq0, cq1⟩ := cq
    have ep : 2 * (K * p 0) = α := by linarith
    have eq' : 2 * (K * q 0) = α := by linarith
    have := cp1 ep
    have := cq1 eq'
    linarith
  have hsub : S ⊆ S.filter c ∪ S.filter (fun p => ¬ c p) := fun p hp => by
    by_cases h : c p <;> simp [hp, h]
  calc S.card ≤ (S.filter c ∪ S.filter (fun p => ¬ c p)).card := card_le_card hsub
    _ ≤ (S.filter c).card + (S.filter (fun p => ¬ c p)).card := card_union_le _ _
    _ ≤ 24 := by omega

end OMA.Erdos827P19
