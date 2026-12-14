import OMAReductions.R_Erdos827_erdos_827_variants_n_five_le_R1_H3_R3_H1_R1_H2_R1_H3_R2_H2_R2
import Mathlib

/-! Prover 16 (reusing prover 3): proof of H2 (charging) of reduction n_five_le.R1.H3.R3.H1.R1.H2.R1.H3.R2.H2.R2. -/

namespace OMA.Prover3
open Finset EuclideanGeometry Erdos827
open scoped Classical

lemma two_faces_union {Q T T' : Finset ℝ²} (hQ : Q.card = 4) (hT : T ⊆ Q) (hT' : T' ⊆ Q)
    (c1 : T.card = 3) (c2 : T'.card = 3) (hne : T ≠ T') :
    T ∪ T' = Q ∧ (T ∩ T').card = 2 := by
  have h1 : T ∪ T' ⊆ Q := union_subset hT hT'
  have h2 : 3 < (T ∪ T').card := by
    have hs : T ⊂ T ∪ T' := by
      refine ssubset_of_subset_of_ne subset_union_left ?_
      intro h
      apply hne
      have hsub : T' ⊆ T := by rw [h]; exact subset_union_right
      exact (eq_of_subset_of_card_le hsub (by omega)).symm
    have := card_lt_card hs; omega
  have heq : T ∪ T' = Q := eq_of_subset_of_card_le h1 (by omega)
  refine ⟨heq, ?_⟩
  have := card_union_add_card_inter T T'
  rw [heq] at this; omega

theorem H3_charging : ∀ (X : Finset ℝ²),
    2 * ((X.powersetCard 4).filter (fun Q => ¬ HasDistinctCircumradii Q)).card ≤
    ∑ B ∈ X.powersetCard 2, ((((X.powersetCard 3).filter (B ⊆ ·)) ×ˢ
      ((X.powersetCard 3).filter (B ⊆ ·))).filter (fun x => x.2 ≠ x.1 ∧
      ∃ r, OnCircleOfRadius x.1 r ∧ OnCircleOfRadius x.2 r)).card := by
  intro X
  set Bad := (X.powersetCard 4).filter (fun Q => ¬ HasDistinctCircumradii Q) with hBad
  set t : Finset ℝ² → Finset (Finset ℝ² × Finset ℝ²) := fun B => ((((X.powersetCard 3).filter (B ⊆ ·)) ×ˢ
      ((X.powersetCard 3).filter (B ⊆ ·))).filter (fun x => x.2 ≠ x.1 ∧
      ∃ r, OnCircleOfRadius x.1 r ∧ OnCircleOfRadius x.2 r)) with ht
  rw [show (∑ B ∈ X.powersetCard 2, ((((X.powersetCard 3).filter (B ⊆ ·)) ×ˢ
      ((X.powersetCard 3).filter (B ⊆ ·))).filter (fun x => x.2 ≠ x.1 ∧
      ∃ r, OnCircleOfRadius x.1 r ∧ OnCircleOfRadius x.2 r)).card) = ∑ B ∈ X.powersetCard 2, (t B).card from rfl,
    ← Finset.card_sigma]
  have key : ∀ Q ∈ Bad, ∃ p : Finset ℝ² × Finset ℝ², p.1 ⊆ Q ∧ p.2 ⊆ Q ∧ p.1.card = 3 ∧
      p.2.card = 3 ∧ p.1 ≠ p.2 ∧ ∃ r, OnCircleOfRadius p.1 r ∧ OnCircleOfRadius p.2 r := by
    intro Q hQ
    have hb := (mem_filter.mp hQ).2
    unfold HasDistinctCircumradii at hb
    push Not at hb
    obtain ⟨T, hT, T', hT', c1, c2, hne, r, h1, h2⟩ := hb
    exact ⟨(T, T'), hT, hT', c1, c2, hne, r, h1, h2⟩
  choose! pick hpick using key
  let φ : Finset ℝ² × Bool → (Σ _ : Finset ℝ², Finset ℝ² × Finset ℝ²) := fun z =>
    ⟨(pick z.1).1 ∩ (pick z.1).2, if z.2 then ((pick z.1).2, (pick z.1).1) else pick z.1⟩
  have hcard : (Bad ×ˢ (univ : Finset Bool)).card ≤ ((X.powersetCard 2).sigma t).card := by
    refine card_le_card_of_injOn φ ?_ ?_
    · intro z hz
      obtain ⟨hQ, -⟩ := mem_product.mp hz
      obtain ⟨s1, s2, c1, c2, hne, r, o1, o2⟩ := hpick z.1 hQ
      have hQ4 := mem_powersetCard.mp (mem_filter.mp hQ).1
      obtain ⟨-, hi⟩ := two_faces_union hQ4.2 s1 s2 c1 c2 hne
      have hX1 : (pick z.1).1 ⊆ X := s1.trans hQ4.1
      have hX2 : (pick z.1).2 ⊆ X := s2.trans hQ4.1
      simp only [φ, coe_sigma, Set.mem_sigma_iff, mem_coe]
      refine ⟨mem_powersetCard.mpr ⟨inter_subset_left.trans hX1, hi⟩, ?_⟩
      rcases z with ⟨Q, b⟩
      cases b
      · simp only [ht, Bool.false_eq_true, if_false, mem_filter, mem_product, mem_powersetCard]
        exact ⟨⟨⟨⟨hX1, c1⟩, inter_subset_left⟩, ⟨⟨hX2, c2⟩, inter_subset_right⟩⟩, Ne.symm hne, r, o1, o2⟩
      · simp only [ht, if_true, mem_filter, mem_product, mem_powersetCard]
        exact ⟨⟨⟨⟨hX2, c2⟩, inter_subset_right⟩, ⟨⟨hX1, c1⟩, inter_subset_left⟩⟩, hne, r, o2, o1⟩
    · intro z hz w hw hzw
      obtain ⟨hQ, -⟩ := mem_product.mp (mem_coe.mp hz)
      obtain ⟨hR, -⟩ := mem_product.mp (mem_coe.mp hw)
      obtain ⟨s1, s2, c1, c2, hne, -⟩ := hpick z.1 hQ
      obtain ⟨u1, u2, d1, d2, hne', -⟩ := hpick w.1 hR
      have hQ4 := mem_powersetCard.mp (mem_filter.mp hQ).1
      have hR4 := mem_powersetCard.mp (mem_filter.mp hR).1
      obtain ⟨hU, -⟩ := two_faces_union hQ4.2 s1 s2 c1 c2 hne
      obtain ⟨hU', -⟩ := two_faces_union hR4.2 u1 u2 d1 d2 hne'
      have hsnd := congrArg (fun s : (Σ _ : Finset ℝ², Finset ℝ² × Finset ℝ²) => s.2) hzw
      simp only [φ] at hsnd
      rcases z with ⟨Q, b⟩
      rcases w with ⟨R, b'⟩
      simp only at hsnd hU hU' hne hne'
      have hQR : Q = R := by
        rw [← hU, ← hU']
        cases b <;> cases b' <;> simp only [Bool.false_eq_true, if_false, if_true, Prod.ext_iff] at hsnd <;>
          obtain ⟨e1, e2⟩ := hsnd <;> rw [e1, e2] <;> first | rfl | exact union_comm _ _
      subst hQR
      cases b <;> cases b' <;> simp only [Bool.false_eq_true, if_false, if_true, Prod.ext_iff] at hsnd
      · rfl
      · exact absurd hsnd.1 hne
      · exact absurd hsnd.2 hne
      · rfl
  rw [card_product, card_univ, Fintype.card_bool, mul_comm] at hcard
  exact hcard

end OMA.Prover3


theorem OMA.solution : OMA.R_Erdos827_erdos_827_variants_n_five_le_R1_H3_R3_H1_R1_H2_R1_H3_R2_H2_R2.H2 := OMA.Prover3.H3_charging
