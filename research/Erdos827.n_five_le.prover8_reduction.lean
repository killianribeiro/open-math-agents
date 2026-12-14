import FormalConjectures.ErdosProblems.«827»
import Mathlib

/-! # Erdős 827 leaf H2: the conditional reduction "M ≤ 4661 closes the poor case" (prover 8)

Vocabulary of the open leaf
reductions/Erdos827.erdos_827.variants.n_five_le.R1.H3.R3.H1.R1.H2.R1.H3.R2.lean, def H2:

* P X B : ordered pairs (T, T') of distinct triples of X containing the edge B, lying on circles of
  one common radius (exactly the finset whose card appears in the leaf's Def').
* Sord X = ∑_B |P X B| : ordered equal-radius pairs sharing an edge. Two distinct triples share at
  most one edge, so Sord X = 2 M, and M X := Sord X / 2 is the number of unordered pairs of
  equal-circumradius triangles sharing an edge.
* Def' X = ∑_B (34 - |P X B|) (truncated), D4set X = the 4-subsets without distinct circumradii.

Proved here, with no geometric input at all (not even general position or the fibre bound):
* def_add_sord  : 22644 ≤ Def' + Sord           (i.e. Def' ≥ 22644 - 2M)
* two_D4_le     : 2 * |D4set| ≤ Sord            (i.e. D4 ≤ M)
* leaf_of_mirror_bound : M ≤ 4661 together with the leaf's energy and fan hypotheses is
  contradictory, so the leaf conclusion holds. (Even Sord ≤ 9323 suffices.) -/

namespace OMA.Erdos827Prover8
open Finset EuclideanGeometry Erdos827
open scoped Classical

/-- Ordered pairs of distinct equal-radius triples of X through the edge B (leaf vocabulary). -/
noncomputable def P (X B : Finset ℝ²) : Finset (Finset ℝ² × Finset ℝ²) :=
  (((X.powersetCard 3).filter (B ⊆ ·)) ×ˢ ((X.powersetCard 3).filter (B ⊆ ·))).filter
    (fun x => x.2 ≠ x.1 ∧ ∃ r, OnCircleOfRadius x.1 r ∧ OnCircleOfRadius x.2 r)

/-- Ordered count of equal-circumradius triangle pairs sharing an edge. -/
noncomputable def Sord (X : Finset ℝ²) : ℕ := ∑ B ∈ X.powersetCard 2, (P X B).card

/-- M: unordered pairs of equal-circumradius triangles sharing an edge. -/
noncomputable def M (X : Finset ℝ²) : ℕ := Sord X / 2

/-- The leaf's total edge deficiency Def'. -/
noncomputable def Def' (X : Finset ℝ²) : ℕ := ∑ B ∈ X.powersetCard 2, (34 - (P X B).card)

/-- The leaf's bad 4-sets. -/
noncomputable def D4set (X : Finset ℝ²) : Finset (Finset ℝ²) :=
  (X.powersetCard 4).filter (fun Q => ¬ HasDistinctCircumradii Q)

/-- (b), inequality direction: Def' + Sord ≥ 666 · 34. -/
theorem def_add_sord (X : Finset ℝ²) (hX : X.card = 37) : 22644 ≤ Def' X + Sord X := by
  unfold Def' Sord
  rw [← sum_add_distrib]
  have h : ∑ _B ∈ X.powersetCard 2, (34 : ℕ) = 22644 := by
    rw [sum_const, card_powersetCard, hX]; decide
  rw [← h]
  exact sum_le_sum (fun _ _ => by omega)

/-- Two distinct 3-subsets of a 4-set meet in exactly 2 points and cover it. -/
theorem inter_union_of_four {Q T T' : Finset ℝ²} (hQ : Q.card = 4) (hT : T ⊆ Q) (hT' : T' ⊆ Q)
    (h3 : T.card = 3) (h3' : T'.card = 3) (hne : T ≠ T') :
    (T ∩ T').card = 2 ∧ T ∪ T' = Q := by
  have hu := card_union_add_card_inter T T'
  have hle : (T ∪ T').card ≤ 4 := hQ ▸ card_le_card (union_subset hT hT')
  have hi : (T ∩ T').card ≤ 2 := by
    by_contra hc
    have h1 : T ∩ T' = T := eq_of_subset_of_card_le inter_subset_left (by omega)
    have h2 : T ⊆ T' := h1 ▸ inter_subset_right
    exact hne (eq_of_subset_of_card_le h2 (by omega))
  refine ⟨by omega, ?_⟩
  exact eq_of_subset_of_card_le (union_subset hT hT') (by omega)

/-- (c): D4 ≤ M, in the form 2 · D4 ≤ Sord. Each bad 4-set Q contributes two ordered pairs
(T, T'), (T', T) with T ∪ T' = Q, and these fibres are disjoint. -/
theorem two_D4_le (X : Finset ℝ²) : 2 * (D4set X).card ≤ Sord X := by
  set s := (X.powersetCard 2).sigma (P X) with hs
  have hS : Sord X = s.card := by rw [hs, card_sigma]; rfl
  let F : Finset ℝ² → Finset (Σ _ : Finset ℝ², Finset ℝ² × Finset ℝ²) :=
    fun Q => s.filter (fun z => z.2.1 ∪ z.2.2 = Q)
  have hdisj : (D4set X : Set (Finset ℝ²)).PairwiseDisjoint F := by
    intro Q _ Q' _ hQQ'
    exact disjoint_filter.2 (fun _ _ h1 h2 => hQQ' (h1.symm.trans h2))
  have hsub : (D4set X).biUnion F ⊆ s := biUnion_subset.2 (fun _ _ => filter_subset _ _)
  have hcard := card_le_card hsub
  rw [card_biUnion hdisj] at hcard
  have h2 : ∀ Q ∈ D4set X, 2 ≤ (F Q).card := by
    intro Q hQ
    simp only [D4set, mem_filter, mem_powersetCard] at hQ
    obtain ⟨⟨hQX, hQ4⟩, hbad⟩ := hQ
    simp only [HasDistinctCircumradii, not_forall, not_not] at hbad
    obtain ⟨T, hT, T', hT', h3, h3', hne, r, hr, hr'⟩ := hbad
    obtain ⟨hi, hun⟩ := inter_union_of_four hQ4 hT hT' h3 h3' hne
    have mem : ∀ U U' : Finset ℝ², U ⊆ Q → U' ⊆ Q → U.card = 3 → U'.card = 3 → U' ≠ U →
        OnCircleOfRadius U r → OnCircleOfRadius U' r → (U ∩ U').card = 2 → U ∪ U' = Q →
        (⟨U ∩ U', (U, U')⟩ : Σ _ : Finset ℝ², Finset ℝ² × Finset ℝ²) ∈ F Q := by
      intro U U' hU hU' hc hc' hne' hu hu' hic hun'
      simp only [F, hs, mem_filter, mem_sigma, mem_powersetCard, P, mem_product]
      refine ⟨⟨⟨(inter_subset_left.trans hU).trans hQX, hic⟩, ⟨⟨⟨hU.trans hQX, hc⟩,
        inter_subset_left⟩, ⟨⟨hU'.trans hQX, hc'⟩, inter_subset_right⟩⟩, hne', r, hu, hu'⟩, hun'⟩
    have m1 := mem T T' hT hT' h3 h3' (Ne.symm hne) hr hr' hi hun
    have m2 := mem T' T hT' hT h3' h3 hne hr' hr (by rw [inter_comm]; exact hi)
      (by rw [union_comm]; exact hun)
    refine one_lt_card.2 ⟨_, m1, _, m2, ?_⟩
    intro heq
    have := congrArg (fun z : Σ _ : Finset ℝ², Finset ℝ² × Finset ℝ² => z.2.1) heq
    exact hne this
  calc 2 * (D4set X).card = ∑ _Q ∈ D4set X, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ Q ∈ D4set X, (F Q).card := sum_le_sum h2
    _ ≤ s.card := hcard
    _ = Sord X := hS.symm

/-- Pure arithmetic core: energy + fan + (b) + (c) + Sord ≤ 9323 is contradictory. -/
theorem arith_contra (N D4 Df S : ℕ) (henergy : 778554 ≤ 46 * D4 + N)
    (hfan : N + 18 * Df ≤ 803862) (hb : 22644 ≤ Df + S) (hc : 2 * D4 ≤ S) (hS : S ≤ 9323) :
    False := by omega

/-- (d): the conditional reduction. With the leaf's hypotheses (in the leaf's order and exact
wording) and the mirror bound M ≤ 4661, the leaf's conclusion holds (vacuously: the energy and
fan hypotheses become contradictory). -/
theorem leaf_of_mirror_bound (X : Finset ℝ²) (size : X.card = 37)
    (_gp : InGeneralPosition (X : Set ℝ²))
    (_norich : ∀ (A B D E F : ℝ), (A ≠ 0 ∨ B ≠ 0) → ∀ Z ⊆ X,
      (∀ p ∈ Z, A * (p 0 ^ 2 - p 1 ^ 2) + 2 * B * (p 0 * p 1) + D * p 0 + E * p 1 + F = 0) →
      (∀ p ∈ Z, ∀ q ∈ Z, p ≠ q →
        (A ^ 2 + B ^ 2) * (p 0 + q 0) + (A * D + B * E) ≠ 0 ∨
        (A ^ 2 + B ^ 2) * (p 1 + q 1) - (A * E - B * D) ≠ 0) →
      Z.card ≤ 12)
    (_count : 23310 + 21 * (∑ B ∈ X.powersetCard 2, (34 - ((((X.powersetCard 3).filter (B ⊆ ·)) ×ˢ
      ((X.powersetCard 3).filter (B ⊆ ·))).filter (fun x => x.2 ≠ x.1 ∧
      ∃ r, OnCircleOfRadius x.1 r ∧ OnCircleOfRadius x.2 r)).card)) ≤
      ∑ a ∈ X, ∑ T ∈ (X.powersetCard 3).filter (a ∈ ·),
      (((X.powersetCard 3).filter (fun U => a ∈ U ∧
      ∃ r, OnCircleOfRadius T r ∧ OnCircleOfRadius U r)).card - 12))
    (_hull : 38 * (X.filter (fun x => x ∉ convexHull ℝ ((X.erase x : Finset ℝ²) : Set ℝ²))).card ≤
      222 + ∑ B ∈ X.powersetCard 2, (34 - ((((X.powersetCard 3).filter (B ⊆ ·)) ×ˢ
      ((X.powersetCard 3).filter (B ⊆ ·))).filter (fun x => x.2 ≠ x.1 ∧
      ∃ r, OnCircleOfRadius x.1 r ∧ OnCircleOfRadius x.2 r)).card))
    (energy : 778554 ≤ 46 * ((X.powersetCard 4).filter (fun Q => ¬ HasDistinctCircumradii Q)).card +
      ∑ a ∈ X, ∑ T ∈ (X.powersetCard 3).filter (a ∈ ·),
      (((X.powersetCard 3).filter (fun U => a ∈ U ∧
      ∃ r, OnCircleOfRadius T r ∧ OnCircleOfRadius U r)).card - 1))
    (fan : (∑ a ∈ X, ∑ T ∈ (X.powersetCard 3).filter (a ∈ ·),
      (((X.powersetCard 3).filter (fun U => a ∈ U ∧
      ∃ r, OnCircleOfRadius T r ∧ OnCircleOfRadius U r)).card - 1)) +
      18 * (∑ B ∈ X.powersetCard 2, (34 - ((((X.powersetCard 3).filter (B ⊆ ·)) ×ˢ
      ((X.powersetCard 3).filter (B ⊆ ·))).filter (fun x => x.2 ≠ x.1 ∧
      ∃ r, OnCircleOfRadius x.1 r ∧ OnCircleOfRadius x.2 r)).card)) ≤ 803862)
    (_two : ∃ a ∈ X, ∃ r s : ℝ, r ≠ s ∧
      13 ≤ (((X.erase a).powersetCard 2).filter (fun B => OnCircleOfRadius (insert a B) r)).card ∧
      13 ≤ (((X.erase a).powersetCard 2).filter (fun B => OnCircleOfRadius (insert a B) s)).card)
    (h : M X ≤ 4661) :
    ∃ Y ⊆ X, Y.card = 5 ∧ HasDistinctCircumradii Y := by
  exfalso
  have hb := def_add_sord X size
  have hc := two_D4_le X
  have hS : Sord X ≤ 9323 := by unfold M at h; omega
  change 778554 ≤ 46 * (D4set X).card + _ at energy
  change _ + 18 * Def' X ≤ 803862 at fan
  exact arith_contra _ _ _ _ energy fan hb hc hS

end OMA.Erdos827Prover8
