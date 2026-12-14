import FormalConjectures.ErdosProblems.«827»
import Mathlib

/-! # Erdős 827 n_five_le, poor case, H3 (prover 18): reduction of H3 to a pure per-vertex dense-excess bound

H3 (reductions/...R2.H2.R2.lean) asks, for every vertex a, 2 * EX a + 21 * S a ≤ 26963.
* card_pairs_through : exactly |X| - 1 pairs of X contain a given a ∈ X.
* S_le : with the edge-fibre bound H1 (proved, proofs/...R2.H2.R2.H1.lean), S a ≤ 36 * 34 = 1224.
* H3_conclusion_of_EX_le : hence H3's conclusion at a follows from EX a ≤ 629.
* WARNING: EX a ≤ 629 is NOT true at every vertex in general position (research/p16/tangent.py: a
  36-chord tangent cycle at a gives EX a = 864 with S a = 72), so H3 cannot be reduced to a pure EX bound;
  any proof must trade EX a against S a (see research/p18/NOTES.md).
-/

namespace OMA.Erdos827P18
open Finset EuclideanGeometry Erdos827
open scoped Classical

/-- The edge-fibre statement (H1 of the reduction, proved by prover 3). -/
def EdgeFibre : Prop := ∀ (X : Finset ℝ²), X.card = 37 → InGeneralPosition (X : Set ℝ²) →
  ∀ B ∈ X.powersetCard 2, ((((X.powersetCard 3).filter (B ⊆ ·)) ×ˢ
  ((X.powersetCard 3).filter (B ⊆ ·))).filter (fun x => x.2 ≠ x.1 ∧
  ∃ r, OnCircleOfRadius x.1 r ∧ OnCircleOfRadius x.2 r)).card ≤ 34

/-- Dense excess at a vertex. -/
noncomputable def EX (X : Finset ℝ²) (a : ℝ²) : ℕ := ∑ T ∈ (X.powersetCard 3).filter (a ∈ ·),
    (((X.powersetCard 3).filter (fun U => a ∈ U ∧
    ∃ r, OnCircleOfRadius T r ∧ OnCircleOfRadius U r)).card - 12)

/-- Pair count at a vertex. -/
noncomputable def S (X : Finset ℝ²) (a : ℝ²) : ℕ := ∑ B ∈ (X.powersetCard 2).filter (a ∈ ·),
    ((((X.powersetCard 3).filter (B ⊆ ·)) ×ˢ
    ((X.powersetCard 3).filter (B ⊆ ·))).filter (fun x => x.2 ≠ x.1 ∧
    ∃ r, OnCircleOfRadius x.1 r ∧ OnCircleOfRadius x.2 r)).card

theorem card_pairs_through (X : Finset ℝ²) (a : ℝ²) (ha : a ∈ X) :
    ((X.powersetCard 2).filter (a ∈ ·)).card = X.card - 1 := by
  have key : (X.powersetCard 2).filter (a ∈ ·) = (X.erase a).image (fun y => ({a, y} : Finset ℝ²)) := by
    ext B
    simp only [mem_filter, mem_powersetCard, mem_image, mem_erase]
    constructor
    · rintro ⟨⟨hsub, hcard⟩, haB⟩
      obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hcard
      rcases Finset.mem_insert.mp haB with h | h
      · subst h
        exact ⟨v, ⟨Ne.symm huv, hsub (by simp)⟩, rfl⟩
      · rw [Finset.mem_singleton] at h; subst h
        exact ⟨u, ⟨huv, hsub (by simp)⟩, Finset.pair_comm _ _⟩
    · rintro ⟨y, ⟨hya, hy⟩, rfl⟩
      refine ⟨⟨?_, Finset.card_pair (Ne.symm hya)⟩, by simp⟩
      intro z hz
      rcases Finset.mem_insert.mp hz with h | h
      · rw [h]; exact ha
      · rw [Finset.mem_singleton.mp h]; exact hy
  rw [key, Finset.card_image_of_injOn, Finset.card_erase_of_mem ha]
  intro y hy z hz hyz
  have hy' := (Finset.mem_coe.mp hy)
  rw [Finset.mem_erase] at hy'
  have hmem : y ∈ ({a, z} : Finset ℝ²) := by
    have h0 : y ∈ ({a, y} : Finset ℝ²) := by simp
    simpa [hyz] using h0
  rcases Finset.mem_insert.mp hmem with h | h
  · exact absurd h hy'.1
  · exact Finset.mem_singleton.mp h

theorem S_le (hfib : EdgeFibre) (X : Finset ℝ²) (hX : X.card = 37)
    (gp : InGeneralPosition (X : Set ℝ²)) (a : ℝ²) (ha : a ∈ X) : S X a ≤ 1224 := by
  unfold S
  calc _ ≤ ∑ B ∈ (X.powersetCard 2).filter (a ∈ ·), 34 :=
        Finset.sum_le_sum (fun B hB => hfib X hX gp B (Finset.mem_filter.mp hB).1)
    _ = 1224 := by rw [Finset.sum_const, card_pairs_through X a ha, hX]; rfl

theorem H3_conclusion_of_EX_le (hfib : EdgeFibre) (X : Finset ℝ²) (hX : X.card = 37)
    (gp : InGeneralPosition (X : Set ℝ²)) (a : ℝ²) (ha : a ∈ X) (hEX : EX X a ≤ 629) :
    2 * (∑ T ∈ (X.powersetCard 3).filter (a ∈ ·),
    (((X.powersetCard 3).filter (fun U => a ∈ U ∧
    ∃ r, OnCircleOfRadius T r ∧ OnCircleOfRadius U r)).card - 12)) +
    21 * (∑ B ∈ (X.powersetCard 2).filter (a ∈ ·), ((((X.powersetCard 3).filter (B ⊆ ·)) ×ˢ
    ((X.powersetCard 3).filter (B ⊆ ·))).filter (fun x => x.2 ≠ x.1 ∧
    ∃ r, OnCircleOfRadius x.1 r ∧ OnCircleOfRadius x.2 r)).card) ≤ 26963 := by
  have hS := S_le hfib X hX gp a ha
  change 2 * EX X a + 21 * S X a ≤ 26963
  omega

end OMA.Erdos827P18
