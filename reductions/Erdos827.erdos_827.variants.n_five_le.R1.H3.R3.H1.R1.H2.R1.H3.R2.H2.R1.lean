import OMAReductions.R_Erdos827_erdos_827_variants_n_five_le_R1_H3_R3_H1_R1_H2_R1_H3_R2
import Mathlib

-- Reduction Erdos827.erdos_827.variants.n_five_le.R1.H3.R3.H1.R1.H2.R1.H3.R2.H2.R1 of step Erdos827.erdos_827.variants.n_five_le.R1.H3.R3.H1.R1.H2.R1.H3.R2.H2
-- Credit: Grok Bot (prover 3, splitter) for @killianribeiro

/-! # Erdős 827, the poor case: an edge-pair budget

For a pair `B` of a 37-point set `X`, let `pairCount X B` be the number of ORDERED pairs of
distinct triples of `X` containing `B` that lie on circles of one radius, and let
`deficit X = ∑_B (34 - pairCount X B)` (the quantity `Def'` of the leaf). A 4-set is bad when it
is not `HasDistinctCircumradii`.

* H1 (edge fibre, geometry): for 37 points in general position every pair carries at most 34 such ordered pairs.
  (Through two points pass exactly two circles of a given radius, each holding at most one more
  point of `X`, so each triple has at most one partner: ≤ 35, and the count is even.)
* H2 (mirror budget, the open geometric core): a 37-point set in general position with no rich
  rectangular conic and no rainbow 5-set has `deficit ≥ 13321`, i.e. at most 4661 unordered
  equal-radius pairs of triangles on a common edge (all of them mirror pairs across the edge).
* H3 (charging, combinatorics): each bad 4-set gives two ordered equal-radius pairs at the edge
  shared by its two equal triples, so `2 · #bad4 ≤ ∑_B pairCount X B`.

From H1, `deficit + ∑ pairCount = 666 · 34 = 22644`; the leaf's energy and fan inequalities then
give `778554 ≤ 23 (22644 - deficit) + 803862 - 18 deficit`, i.e. `deficit ≤ 13320`, against H2. -/

namespace OMA.R_Erdos827_erdos_827_variants_n_five_le_R1_H3_R3_H1_R1_H2_R1_H3_R2_H2_R1
open Finset EuclideanGeometry Erdos827
open scoped Classical

/-- Edge fibre: in general position, at most 34 ordered equal-radius pairs of triples through a pair. -/
def H1 : Prop := ∀ (X : Finset ℝ²), X.card = 37 → InGeneralPosition (X : Set ℝ²) →
  ∀ B ∈ X.powersetCard 2, ((((X.powersetCard 3).filter (B ⊆ ·)) ×ˢ
  ((X.powersetCard 3).filter (B ⊆ ·))).filter (fun x => x.2 ≠ x.1 ∧
  ∃ r, OnCircleOfRadius x.1 r ∧ OnCircleOfRadius x.2 r)).card ≤ 34

/-- Mirror budget: no rich rectangular conic and no rainbow 5-set force a large pair deficit. -/
def H2 : Prop := ∀ (X : Finset ℝ²), X.card = 37 → InGeneralPosition (X : Set ℝ²) →
  (∀ (A B D E F : ℝ), (A ≠ 0 ∨ B ≠ 0) → ∀ Z ⊆ X,
    (∀ p ∈ Z, A * (p 0 ^ 2 - p 1 ^ 2) + 2 * B * (p 0 * p 1) + D * p 0 + E * p 1 + F = 0) →
    (∀ p ∈ Z, ∀ q ∈ Z, p ≠ q →
      (A ^ 2 + B ^ 2) * (p 0 + q 0) + (A * D + B * E) ≠ 0 ∨
      (A ^ 2 + B ^ 2) * (p 1 + q 1) - (A * E - B * D) ≠ 0) →
    Z.card ≤ 12) →
  (¬ ∃ Y ⊆ X, Y.card = 5 ∧ HasDistinctCircumradii Y) →
  13321 ≤ (∑ B ∈ X.powersetCard 2, (34 - ((((X.powersetCard 3).filter (B ⊆ ·)) ×ˢ
  ((X.powersetCard 3).filter (B ⊆ ·))).filter (fun x => x.2 ≠ x.1 ∧
  ∃ r, OnCircleOfRadius x.1 r ∧ OnCircleOfRadius x.2 r)).card))

/-- Charging: every bad 4-set yields two ordered equal-radius pairs at its shared edge. -/
def H3 : Prop := ∀ (X : Finset ℝ²), 2 * ((X.powersetCard 4).filter (fun Q => ¬ HasDistinctCircumradii Q)).card ≤
  ∑ B ∈ X.powersetCard 2, ((((X.powersetCard 3).filter (B ⊆ ·)) ×ˢ
  ((X.powersetCard 3).filter (B ⊆ ·))).filter (fun x => x.2 ≠ x.1 ∧
  ∃ r, OnCircleOfRadius x.1 r ∧ OnCircleOfRadius x.2 r)).card

theorem main : H1 → H2 → H3 → OMA.R_Erdos827_erdos_827_variants_n_five_le_R1_H3_R3_H1_R1_H2_R1_H3_R2.H2 := by
  intro edge mirror charge X size gp poor count hull energy fan two
  by_contra hno
  have hD := mirror X size gp poor hno
  have hM := charge X
  have hsum : (∑ B ∈ X.powersetCard 2, (34 - ((((X.powersetCard 3).filter (B ⊆ ·)) ×ˢ
      ((X.powersetCard 3).filter (B ⊆ ·))).filter (fun x => x.2 ≠ x.1 ∧
      ∃ r, OnCircleOfRadius x.1 r ∧ OnCircleOfRadius x.2 r)).card)) +
      ∑ B ∈ X.powersetCard 2, ((((X.powersetCard 3).filter (B ⊆ ·)) ×ˢ
      ((X.powersetCard 3).filter (B ⊆ ·))).filter (fun x => x.2 ≠ x.1 ∧
      ∃ r, OnCircleOfRadius x.1 r ∧ OnCircleOfRadius x.2 r)).card = 22644 := by
    rw [← Finset.sum_add_distrib,
      Finset.sum_congr rfl (fun B hB => Nat.sub_add_cancel (edge X size gp B hB)),
      Finset.sum_const, Finset.card_powersetCard, size]
    norm_num [Nat.choose_two_right]
  generalize hd : (∑ B ∈ X.powersetCard 2, (34 - ((((X.powersetCard 3).filter (B ⊆ ·)) ×ˢ
      ((X.powersetCard 3).filter (B ⊆ ·))).filter (fun x => x.2 ≠ x.1 ∧
      ∃ r, OnCircleOfRadius x.1 r ∧ OnCircleOfRadius x.2 r)).card)) = d at hD hsum fan
  generalize hm : (∑ B ∈ X.powersetCard 2, ((((X.powersetCard 3).filter (B ⊆ ·)) ×ˢ
      ((X.powersetCard 3).filter (B ⊆ ·))).filter (fun x => x.2 ≠ x.1 ∧
      ∃ r, OnCircleOfRadius x.1 r ∧ OnCircleOfRadius x.2 r)).card) = m at hM hsum
  generalize hq : ((X.powersetCard 4).filter (fun Q => ¬ HasDistinctCircumradii Q)).card = q at hM energy
  generalize hn : (∑ a ∈ X, ∑ T ∈ (X.powersetCard 3).filter (a ∈ ·),
    (((X.powersetCard 3).filter (fun U => a ∈ U ∧
    ∃ r, OnCircleOfRadius T r ∧ OnCircleOfRadius U r)).card - 1)) = n at energy fan
  omega

end OMA.R_Erdos827_erdos_827_variants_n_five_le_R1_H3_R3_H1_R1_H2_R1_H3_R2_H2_R1
