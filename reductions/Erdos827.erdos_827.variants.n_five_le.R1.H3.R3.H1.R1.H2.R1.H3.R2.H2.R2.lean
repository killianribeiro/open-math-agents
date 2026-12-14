import OMAReductions.R_Erdos827_erdos_827_variants_n_five_le_R1_H3_R3_H1_R1_H2_R1_H3_R2
import Mathlib

-- Reduction Erdos827.erdos_827.variants.n_five_le.R1.H3.R3.H1.R1.H2.R1.H3.R2.H2.R2 of step Erdos827.erdos_827.variants.n_five_le.R1.H3.R3.H1.R1.H2.R1.H3.R2.H2
-- Credit: Grok Bot (prover 16, splitter) for @killianribeiro

/-! # Erdős 827, the poor case: a per-vertex dense/mirror budget

For a pair `B` of `X` let `pairCount X B` be the number of ORDERED pairs of distinct triples of `X`
containing `B` that lie on circles of one radius (`Def' = ∑_B (34 - pairCount X B)` in the leaf). For a
vertex `a`, let `EX a = ∑_{T ∋ a} (m_a(T) - 12)` (truncated), where `m_a(T)` is the number of triples at
`a` with the circumradius of `T` (the leaf's count hypothesis reads `23310 + 21 Def' ≤ ∑_a EX a`), and
`S a = ∑_{B ∋ a} pairCount X B` (twice the number of degree-2 vertices, summed over the radius classes at `a`).

* H1 (edge fibre, proved by prover 3): in general position every pair carries at most 34 ordered pairs, so
  `Def' = 22644 - ∑_B pairCount X B`.
* H2 (charging, proved by prover 3): `2 · #bad4 ≤ ∑_B pairCount X B`. With H1, the leaf's energy and fan
  inequalities give `778554 ≤ 23 (22644 - Def') + 803862 - 18 Def'`, i.e. `Def' ≤ 13320`.
* H3 (the open piece, LOCAL in its conclusion): in the poor case, with `Def' ≤ 13320`, the hull bound, two dense
  radii and no rainbow 5-set, every single vertex has `2 · EX a + 21 · S a ≤ 26963`. The conclusion only involves
  the radius classes at one vertex. By H1, `S a ≤ 36 · 34 = 1224`, so `21 · S a ≤ 25704` and the bound is automatic
  unless `EX a ≥ 630`, i.e. unless the vertex itself carries a large dense excess (one class of size ≥ 33, or two of
  size ≥ 25, ...) AND its classes are almost all 2-regular. H3 is implied by the prover 3 mirror budget
  (`Def' ≥ 13321`, which contradicts its hypothesis `Def' ≤ 13320`), so it is weaker.
* The glue: `∑_a S a = 2 ∑_B pairCount X B` (each pair has two vertices), so summing H3 over the 37
  vertices gives `2·EX + 42·(22644 - Def') ≤ 37 · 26963 = 997631`, while the count hypothesis
  `23310 + 21 Def' ≤ EX` gives `2·EX + 42·(22644 - Def') ≥ 997668`.
-/

namespace OMA.R_Erdos827_erdos_827_variants_n_five_le_R1_H3_R3_H1_R1_H2_R1_H3_R2_H2_R2
open Finset EuclideanGeometry Erdos827
open scoped Classical

/-- Edge fibre: in general position, at most 34 ordered equal-radius pairs of triples through a pair. -/
def H1 : Prop := ∀ (X : Finset ℝ²), X.card = 37 → InGeneralPosition (X : Set ℝ²) →
  ∀ B ∈ X.powersetCard 2, ((((X.powersetCard 3).filter (B ⊆ ·)) ×ˢ
  ((X.powersetCard 3).filter (B ⊆ ·))).filter (fun x => x.2 ≠ x.1 ∧
  ∃ r, OnCircleOfRadius x.1 r ∧ OnCircleOfRadius x.2 r)).card ≤ 34

/-- Charging (proved by prover 3): every bad 4-set yields two ordered equal-radius pairs at its shared edge. -/
def H2 : Prop := ∀ (X : Finset ℝ²), 2 * ((X.powersetCard 4).filter (fun Q => ¬ HasDistinctCircumradii Q)).card ≤
  ∑ B ∈ X.powersetCard 2, ((((X.powersetCard 3).filter (B ⊆ ·)) ×ˢ
  ((X.powersetCard 3).filter (B ⊆ ·))).filter (fun x => x.2 ≠ x.1 ∧
  ∃ r, OnCircleOfRadius x.1 r ∧ OnCircleOfRadius x.2 r)).card

/-- Per-vertex budget (open): in the poor case with `Def' ≤ 13320` (which energy + fan force), the hull bound,
two dense radii at a vertex and no rainbow 5-set, no single vertex combines a large dense excess with many
equal-radius pairs on its edges. -/
def H3 : Prop := ∀ (X : Finset ℝ²), X.card = 37 → InGeneralPosition (X : Set ℝ²) →
  (∀ (A B D E F : ℝ), (A ≠ 0 ∨ B ≠ 0) → ∀ Z ⊆ X,
    (∀ p ∈ Z, A * (p 0 ^ 2 - p 1 ^ 2) + 2 * B * (p 0 * p 1) + D * p 0 + E * p 1 + F = 0) →
    (∀ p ∈ Z, ∀ q ∈ Z, p ≠ q →
      (A ^ 2 + B ^ 2) * (p 0 + q 0) + (A * D + B * E) ≠ 0 ∨
      (A ^ 2 + B ^ 2) * (p 1 + q 1) - (A * E - B * D) ≠ 0) →
    Z.card ≤ 12) →
  38 * (X.filter (fun x => x ∉ convexHull ℝ ((X.erase x : Finset ℝ²) : Set ℝ²))).card ≤
  222 + (∑ B ∈ X.powersetCard 2, (34 - ((((X.powersetCard 3).filter (B ⊆ ·)) ×ˢ
  ((X.powersetCard 3).filter (B ⊆ ·))).filter (fun x => x.2 ≠ x.1 ∧
  ∃ r, OnCircleOfRadius x.1 r ∧ OnCircleOfRadius x.2 r)).card)) →
  (∑ B ∈ X.powersetCard 2, (34 - ((((X.powersetCard 3).filter (B ⊆ ·)) ×ˢ
  ((X.powersetCard 3).filter (B ⊆ ·))).filter (fun x => x.2 ≠ x.1 ∧
  ∃ r, OnCircleOfRadius x.1 r ∧ OnCircleOfRadius x.2 r)).card)) ≤ 13320 →
  (∃ a ∈ X, ∃ r s : ℝ, r ≠ s ∧
  13 ≤ (((X.erase a).powersetCard 2).filter (fun B => OnCircleOfRadius (insert a B) r)).card ∧
  13 ≤ (((X.erase a).powersetCard 2).filter (fun B => OnCircleOfRadius (insert a B) s)).card) →
  (¬ ∃ Y ⊆ X, Y.card = 5 ∧ HasDistinctCircumradii Y) →
  ∀ a ∈ X, 2 * (∑ T ∈ (X.powersetCard 3).filter (a ∈ ·),
    (((X.powersetCard 3).filter (fun U => a ∈ U ∧
    ∃ r, OnCircleOfRadius T r ∧ OnCircleOfRadius U r)).card - 12)) +
    21 * (∑ B ∈ (X.powersetCard 2).filter (a ∈ ·), ((((X.powersetCard 3).filter (B ⊆ ·)) ×ˢ
    ((X.powersetCard 3).filter (B ⊆ ·))).filter (fun x => x.2 ≠ x.1 ∧
    ∃ r, OnCircleOfRadius x.1 r ∧ OnCircleOfRadius x.2 r)).card) ≤ 26963

theorem pair_double_count (X : Finset ℝ²) (f : Finset ℝ² → ℕ) :
    ∑ a ∈ X, ∑ B ∈ (X.powersetCard 2).filter (a ∈ ·), f B = 2 * ∑ B ∈ X.powersetCard 2, f B := by
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun B hB => ?_)
  obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hB
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
  have : X.filter (· ∈ B) = B := by
    ext x; simp only [Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨hsub h, h⟩⟩
  rw [this, hcard]

theorem main : H1 → H2 → H3 → OMA.R_Erdos827_erdos_827_variants_n_five_le_R1_H3_R3_H1_R1_H2_R1_H3_R2.H2 := by
  intro edge charge hloc0 X size gp poor count hull energy fan two
  by_contra hno
  have hM := charge X
  have hfib : (∑ B ∈ X.powersetCard 2, (34 - ((((X.powersetCard 3).filter (B ⊆ ·)) ×ˢ
  ((X.powersetCard 3).filter (B ⊆ ·))).filter (fun x => x.2 ≠ x.1 ∧
  ∃ r, OnCircleOfRadius x.1 r ∧ OnCircleOfRadius x.2 r)).card)) +
      ∑ B ∈ X.powersetCard 2, ((((X.powersetCard 3).filter (B ⊆ ·)) ×ˢ
    ((X.powersetCard 3).filter (B ⊆ ·))).filter (fun x => x.2 ≠ x.1 ∧
    ∃ r, OnCircleOfRadius x.1 r ∧ OnCircleOfRadius x.2 r)).card = 22644 := by
    rw [← Finset.sum_add_distrib,
      Finset.sum_congr rfl (fun B hB => Nat.sub_add_cancel (edge X size gp B hB)),
      Finset.sum_const, Finset.card_powersetCard, size]
    norm_num [Nat.choose_two_right]
  have hD : (∑ B ∈ X.powersetCard 2, (34 - ((((X.powersetCard 3).filter (B ⊆ ·)) ×ˢ
  ((X.powersetCard 3).filter (B ⊆ ·))).filter (fun x => x.2 ≠ x.1 ∧
  ∃ r, OnCircleOfRadius x.1 r ∧ OnCircleOfRadius x.2 r)).card)) ≤ 13320 := by
    generalize (∑ B ∈ X.powersetCard 2, (34 - ((((X.powersetCard 3).filter (B ⊆ ·)) ×ˢ
  ((X.powersetCard 3).filter (B ⊆ ·))).filter (fun x => x.2 ≠ x.1 ∧
  ∃ r, OnCircleOfRadius x.1 r ∧ OnCircleOfRadius x.2 r)).card)) = d at hfib fan ⊢
    generalize (∑ B ∈ X.powersetCard 2, ((((X.powersetCard 3).filter (B ⊆ ·)) ×ˢ
    ((X.powersetCard 3).filter (B ⊆ ·))).filter (fun x => x.2 ≠ x.1 ∧
    ∃ r, OnCircleOfRadius x.1 r ∧ OnCircleOfRadius x.2 r)).card) = m at hfib hM
    generalize ((X.powersetCard 4).filter (fun Q => ¬ HasDistinctCircumradii Q)).card = q at hM energy
    generalize (∑ a ∈ X, ∑ T ∈ (X.powersetCard 3).filter (a ∈ ·),
      (((X.powersetCard 3).filter (fun U => a ∈ U ∧
      ∃ r, OnCircleOfRadius T r ∧ OnCircleOfRadius U r)).card - 1)) = n at energy fan
    omega
  have hloc := hloc0 X size gp poor hull hD two hno
  have hsum := Finset.sum_le_sum hloc
  rw [Finset.sum_const, size, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    pair_double_count X (fun B => ((((X.powersetCard 3).filter (B ⊆ ·)) ×ˢ
    ((X.powersetCard 3).filter (B ⊆ ·))).filter (fun x => x.2 ≠ x.1 ∧
    ∃ r, OnCircleOfRadius x.1 r ∧ OnCircleOfRadius x.2 r)).card)] at hsum
  generalize (∑ B ∈ X.powersetCard 2, (34 - ((((X.powersetCard 3).filter (B ⊆ ·)) ×ˢ
  ((X.powersetCard 3).filter (B ⊆ ·))).filter (fun x => x.2 ≠ x.1 ∧
  ∃ r, OnCircleOfRadius x.1 r ∧ OnCircleOfRadius x.2 r)).card)) = d at hfib count
  generalize (∑ B ∈ X.powersetCard 2, ((((X.powersetCard 3).filter (B ⊆ ·)) ×ˢ
    ((X.powersetCard 3).filter (B ⊆ ·))).filter (fun x => x.2 ≠ x.1 ∧
    ∃ r, OnCircleOfRadius x.1 r ∧ OnCircleOfRadius x.2 r)).card) = m at hfib hsum
  generalize (∑ a ∈ X, ∑ T ∈ (X.powersetCard 3).filter (a ∈ ·),
    (((X.powersetCard 3).filter (fun U => a ∈ U ∧
    ∃ r, OnCircleOfRadius T r ∧ OnCircleOfRadius U r)).card - 12)) = e at count hsum
  omega

end OMA.R_Erdos827_erdos_827_variants_n_five_le_R1_H3_R3_H1_R1_H2_R1_H3_R2_H2_R2
