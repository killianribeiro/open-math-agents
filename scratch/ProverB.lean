import FormalConjectures.ErdosProblems.«827»

/-!
Prover B (approach B, MaRo15 three-level pigeonhole with the degeneracy gap):
the disjoint-witness part of the count, proved abstractly from the fibre bound.
A 5-set G has a disjoint witness at a if two distinct equal-coloured triples of G
meet exactly in a. With at most two completions per (pair, colour), the number of
such 5-sets out of 37 points is at most 37 * 630 * 35 / 2 = 407925 < 435897 = C(37,5).
-/
namespace OMA.ProverB
open Finset
open scoped Classical
variable {α : Type*} [DecidableEq α]

/-- Triples through a of colour r number at most 36 (max degree two in the fan). -/
lemma fan_le (X : Finset α) (c : Finset α → ℝ) (hX : X.card = 37)
    (edges : ∀ B⊆X, B.card=2 → ∀ r, ((X\B).filter (fun z => c (insert z B)=r)).card≤2)
    (a : α) (ha : a ∈ X) (r : ℝ) :
    ((((X.erase a).powersetCard 2).image (insert a)).filter (fun T => c T = r)).card ≤ 36 := by
  set S := (((X.erase a).powersetCard 2).image (insert a)).filter (fun T => c T = r)
  let R (T : Finset α) (P : α) : Prop := P ∈ T
  have low : ∀ T ∈ S, 2 ≤ ((X.erase a).filter (R T)).card := by
    intro T hT
    obtain ⟨hT, -⟩ := mem_filter.mp hT
    obtain ⟨B, hB, rfl⟩ := mem_image.mp hT
    obtain ⟨sub, sz⟩ := mem_powersetCard.mp hB
    calc 2 = B.card := sz.symm
      _ ≤ _ := card_le_card (fun P hP => mem_filter.mpr ⟨sub hP, mem_insert_of_mem hP⟩)
  have high : ∀ P ∈ X.erase a, (S.filter (fun T => R T P)).card ≤ 2 := by
    intro P hP
    obtain ⟨hPa, hPX⟩ := mem_erase.mp hP
    have hB : ({a, P} : Finset α) ⊆ X := by
      intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption
    have hBc : ({a, P} : Finset α).card = 2 := card_pair (Ne.symm hPa)
    refine le_trans (card_le_card (t := ((X \ {a, P}).filter (fun z => c (insert z {a, P}) = r)).image (fun z => insert z ({a, P} : Finset α))) ?_) (card_image_le.trans (edges _ hB hBc r))
    intro T hT
    obtain ⟨hT, hPT⟩ := mem_filter.mp hT
    obtain ⟨hT, col⟩ := mem_filter.mp hT
    obtain ⟨B, hB', rfl⟩ := mem_image.mp hT
    obtain ⟨sub, sz⟩ := mem_powersetCard.mp hB'
    have hPB : P ∈ B := by
      rcases mem_insert.mp hPT with h | h
      · exact absurd h hPa
      · exact h
    obtain ⟨z, hz⟩ := card_eq_one.mp (show (B.erase P).card = 1 by rw [card_erase_of_mem hPB, sz])
    have hzB : z ∈ B.erase P := by rw [hz]; exact mem_singleton_self z
    have hBeq : B = {P, z} := by
      rw [← insert_erase hPB, hz]
    have hza : z ≠ a := fun h => by
      have := sub (mem_of_mem_erase hzB); rw [h] at this; simp at this
    have hzP : z ≠ P := ne_of_mem_erase hzB
    refine mem_image.mpr ⟨z, mem_filter.mpr ⟨mem_sdiff.mpr ⟨(mem_erase.mp (sub (mem_of_mem_erase hzB))).2, ?_⟩, ?_⟩, ?_⟩
    · simp only [mem_insert, mem_singleton, not_or]; exact ⟨hza, hzP⟩
    · rw [← col, hBeq]; congr 1; ext x; simp only [mem_insert, mem_singleton]; tauto
    · rw [hBeq]; ext x; simp only [mem_insert, mem_singleton]; tauto
  have e := card_nsmul_le_card_nsmul (r := R) (s := S) (t := X.erase a) low high
  have hc : (X.erase a).card = 36 := by rw [card_erase_of_mem ha, hX]
  simp only [smul_eq_mul, hc] at e
  omega

end OMA.ProverB
