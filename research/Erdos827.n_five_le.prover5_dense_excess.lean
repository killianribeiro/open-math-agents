import Mathlib

/-!
# Erdős 827, poor-case leaf: excess is paid for by dense radius classes (Prover 5)

Abstract form. For each vertex a in V let S a be its family of triangles and c the radius
coloring. If every radius fibre at a vertex has at most 36 triangles (the fan cap fan_le),
then the dense excess (sum over a, sum over g in S a, of m(g) - 12, truncated) is at most 864
times the number of dense (vertex, radius) pairs, a dense radius being one with at least
13 triangles.

With the leaf's count hypothesis 23310 + 21 Def' <= EX this gives
23310 + 21 Def' <= 864 * densePairs, i.e. at least 27 + ceil(21 Def'/864) dense classes.
Numerically (Prover 5) generic constructions realise at most 5 dense classes of size 13
(a dimension count: 12 conditions per class versus 70 degrees of freedom).
-/

namespace OMA.Prover5_827
open Finset

theorem vertex_excess_le {β : Type*} [DecidableEq β] (s : Finset β) (c : β → ℝ)
    (cap : ∀ r, (s.filter (fun q => c q = r)).card ≤ 36) :
    ∑ g ∈ s, ((s.filter (fun q => c q = c g)).card - 12) ≤
      864 * ((s.image c).filter (fun r => 13 ≤ (s.filter (fun q => c q = r)).card)).card := by
  classical
  set R := (s.image c).filter (fun r => 13 ≤ (s.filter (fun q => c q = r)).card) with hR
  have term : ∀ g ∈ s, ((s.filter (fun q => c q = c g)).card - 12) ≤
      if c g ∈ R then 24 else 0 := by
    intro g hg
    split_ifs with h
    · have := cap (c g); omega
    · have : ¬ 13 ≤ (s.filter (fun q => c q = c g)).card := by
        intro h13
        exact h (mem_filter.mpr ⟨mem_image_of_mem c hg, h13⟩)
      omega
  refine (sum_le_sum term).trans ?_
  rw [← sum_filter, sum_const, smul_eq_mul]
  have sub : s.filter (fun g => c g ∈ R) ⊆ R.biUnion (fun r => s.filter (fun q => c q = r)) := by
    intro g hg
    obtain ⟨hg, hr⟩ := mem_filter.mp hg
    exact mem_biUnion.mpr ⟨c g, hr, mem_filter.mpr ⟨hg, rfl⟩⟩
  have le : (s.filter (fun g => c g ∈ R)).card ≤ 36 * R.card := by
    refine (card_le_card sub).trans (card_biUnion_le.trans ?_)
    calc _ ≤ ∑ r ∈ R, 36 := sum_le_sum (fun r _ => cap r)
      _ = 36 * R.card := by rw [sum_const, smul_eq_mul, mul_comm]
  omega

theorem excess_le_dense {α β : Type*} [DecidableEq β] (V : Finset α) (S : α → Finset β)
    (c : β → ℝ) (cap : ∀ a ∈ V, ∀ r, ((S a).filter (fun q => c q = r)).card ≤ 36) :
    ∑ a ∈ V, ∑ g ∈ S a, (((S a).filter (fun q => c q = c g)).card - 12) ≤
      864 * ∑ a ∈ V, (((S a).image c).filter
        (fun r => 13 ≤ ((S a).filter (fun q => c q = r)).card)).card := by
  rw [mul_sum]
  exact sum_le_sum fun a ha => vertex_excess_le (S a) c (cap a ha)

/-- The leaf's count hypothesis forces many dense classes. -/
theorem dense_classes_lower {α β : Type*} [DecidableEq β] (V : Finset α) (S : α → Finset β)
    (c : β → ℝ) (cap : ∀ a ∈ V, ∀ r, ((S a).filter (fun q => c q = r)).card ≤ 36) (D : ℕ)
    (count : 23310 + 21 * D ≤
      ∑ a ∈ V, ∑ g ∈ S a, (((S a).filter (fun q => c q = c g)).card - 12)) :
    23310 + 21 * D ≤ 864 * ∑ a ∈ V, (((S a).image c).filter
        (fun r => 13 ≤ ((S a).filter (fun q => c q = r)).card)).card :=
  count.trans (excess_le_dense V S c cap)

theorem dense_classes_ge_27 {α β : Type*} [DecidableEq β] (V : Finset α) (S : α → Finset β)
    (c : β → ℝ) (cap : ∀ a ∈ V, ∀ r, ((S a).filter (fun q => c q = r)).card ≤ 36) (D : ℕ)
    (count : 23310 + 21 * D ≤
      ∑ a ∈ V, ∑ g ∈ S a, (((S a).filter (fun q => c q = c g)).card - 12)) :
    27 ≤ ∑ a ∈ V, (((S a).image c).filter
        (fun r => 13 ≤ ((S a).filter (fun q => c q = r)).card)).card := by
  have := dense_classes_lower V S c cap D count
  omega

end OMA.Prover5_827
