import FormalConjectures.ErdosProblems.«827»
import Mathlib

/-! # Erdős 827 n_five_le, poor case (prover 33): the per-conic share bound

In the poor case, a rectangular conic H through the vertex a carries m points of Y = X \ {a}
of which 2p lie in centrally symmetric pairs (p "mirror pairs").  Each pair {x, z} of H
contributes |Y ∩ H| - 2 = m - 2 to D_a (prover 19's formula D_a = Σ_H p_H (m_H - 2)).
We prove p (m - 2) ≤ 231, i.e. (2p)(m - 2) ≤ 462, together with the sharper facts
2p ≤ 22 and 2m ≤ 24 + 2p (and 2m ≤ 22 + 2p when a's antipode 2h - a is not in X).

The combinatorial core is abstract: for an involution σ and a finite set T in which every
σ-free subset has at most 12 elements, 2|T| ≤ 24 + |paired points of T| (free_bound). -/

namespace OMA.Erdos827P33
open Finset EuclideanGeometry Erdos827

section Abstract
variable {α : Type*} [DecidableEq α]

/-- Points of T whose σ-partner is a different point of T. -/
def paired (σ : α → α) (T : Finset α) : Finset α := T.filter (fun p => σ p ∈ T ∧ σ p ≠ p)

/-- Z contains no two distinct σ-partners. -/
def Free (σ : α → α) (Z : Finset α) : Prop := ∀ p ∈ Z, ∀ q ∈ Z, p ≠ q → q ≠ σ p

theorem exists_free (σ : α → α) (hσ : Function.Involutive σ) :
    ∀ (n : ℕ) (T : Finset α), T.card = n →
      ∃ Z ⊆ T, Free σ Z ∧ 2 * T.card ≤ 2 * Z.card + (paired σ T).card := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro T hT
  by_cases h : ∃ p ∈ T, σ p ∈ T ∧ σ p ≠ p
  · obtain ⟨p, hp, hsp, hne⟩ := h
    set T' := (T.erase p).erase (σ p) with hT'
    have memT' : ∀ y, y ∈ T' ↔ y ≠ σ p ∧ y ≠ p ∧ y ∈ T := by
      intro y; simp [hT', mem_erase]
    have h1 : σ p ∈ T.erase p := mem_erase.mpr ⟨hne, hsp⟩
    have hT'card : T'.card + 2 = T.card := by
      have e1 := card_erase_of_mem h1
      have e2 := card_erase_of_mem hp
      have h2 : 2 ≤ T.card := by
        have hsub : ({p, σ p} : Finset α) ⊆ T := by
          intro x hx
          rcases mem_insert.mp hx with rfl | hx
          · exact hp
          · rw [mem_singleton.mp hx]; exact hsp
        have := card_le_card hsub
        rwa [card_pair hne.symm] at this
      rw [hT', e1, e2]; omega
    obtain ⟨Z', hZ'T', hZ'free, hZ'⟩ := ih T'.card (by omega) T' rfl
    have hpZ' : p ∉ Z' := fun h' => ((memT' p).mp (hZ'T' h')).2.1 rfl
    refine ⟨insert p Z', ?_, ?_, ?_⟩
    · intro x hx
      rcases mem_insert.mp hx with hxp | hx'
      · rw [hxp]; exact hp
      · exact ((memT' x).mp (hZ'T' hx')).2.2
    · intro x hx y hy hxy
      rcases mem_insert.mp hx with hxp | hx' <;> rcases mem_insert.mp hy with hyp | hy'
      · exact absurd (hxp.trans hyp.symm) hxy
      · rw [hxp]; exact ((memT' y).mp (hZ'T' hy')).1
      · rw [hyp]; intro hpx
        have : x = σ p := by rw [hpx, hσ x]
        exact ((memT' x).mp (hZ'T' hx')).1 this
      · exact hZ'free x hx' y hy' hxy
    · have hsub : insert p (insert (σ p) (paired σ T')) ⊆ paired σ T := by
        intro x hx
        rcases mem_insert.mp hx with hxp | hx
        · rw [hxp]; exact mem_filter.mpr ⟨hp, hsp, hne⟩
        rcases mem_insert.mp hx with hxs | hx
        · rw [hxs]; exact mem_filter.mpr ⟨hsp, by rw [hσ p]; exact hp, by rw [hσ p]; exact hne.symm⟩
        · obtain ⟨hxT, hsxT, hsx⟩ := mem_filter.mp hx
          exact mem_filter.mpr ⟨((memT' x).mp hxT).2.2, ((memT' _).mp hsxT).2.2, hsx⟩
      have hspn : σ p ∉ paired σ T' := fun h' =>
        ((memT' (σ p)).mp (mem_filter.mp h').1).1 rfl
      have hpn : p ∉ insert (σ p) (paired σ T') := by
        intro h'
        rcases mem_insert.mp h' with h' | h'
        · exact hne h'.symm
        · exact ((memT' p).mp (mem_filter.mp h').1).2.1 rfl
      have hc := card_le_card hsub
      rw [card_insert_of_notMem hpn, card_insert_of_notMem hspn] at hc
      rw [card_insert_of_notMem hpZ']
      omega
  · refine ⟨T, subset_refl _, ?_, ?_⟩
    · intro x hx y hy hxy hyx
      apply h
      exact ⟨x, hx, hyx ▸ hy, fun h' => hxy (by rw [hyx, h'])⟩
    · omega

/-- **Abstract poor bound.** If every σ-free subset of T has ≤ 12 points, 2|T| ≤ 24 + |paired σ T|. -/
theorem free_bound (σ : α → α) (hσ : Function.Involutive σ) (T : Finset α)
    (hpoor : ∀ Z ⊆ T, Free σ Z → Z.card ≤ 12) :
    2 * T.card ≤ 24 + (paired σ T).card := by
  obtain ⟨Z, hZT, hZf, hZ⟩ := exists_free σ hσ T.card T rfl
  have := hpoor Z hZT hZf
  omega

lemma paired_subset (σ : α → α) (T : Finset α) : paired σ T ⊆ T := filter_subset _ _

/-- **Abstract per-conic share bound.** T = points on the conic (including the vertex a),
Y' = T \ {a}, c = number of paired points of Y' (= 2 × number of mirror pairs), m = |Y'|.
Then c ≤ 22, 2m ≤ 24 + c, and c (m - 2) ≤ 462 (i.e. p (m - 2) ≤ 231). -/
theorem share_bound (σ : α → α) (hσ : Function.Involutive σ) (T : Finset α) (a : α) (ha : a ∈ T)
    (hpoor : ∀ Z ⊆ T, Free σ Z → Z.card ≤ 12) :
    (paired σ (T.erase a)).card ≤ 22 ∧
    2 * (T.erase a).card ≤ 24 + (paired σ (T.erase a)).card ∧
    (paired σ (T.erase a)).card * ((T.erase a).card - 2) ≤ 462 := by
  set Y' := T.erase a with hY'
  set P := paired σ Y' with hP
  have hfb := free_bound σ hσ T hpoor
  have hTc : Y'.card + 1 = T.card := card_erase_add_one ha
  have hPY : P ⊆ Y' := paired_subset σ Y'
  -- paired points of T lie in P ∪ {a, σ a}
  have hcover : paired σ T ⊆ insert a (insert (σ a) P) := by
    intro x hx
    obtain ⟨hxT, hsxT, hsx⟩ := mem_filter.mp hx
    by_cases hxa : x = a
    · exact mem_insert.mpr (Or.inl hxa)
    by_cases hxsa : x = σ a
    · exact mem_insert_of_mem (mem_insert.mpr (Or.inl hxsa))
    refine mem_insert_of_mem (mem_insert_of_mem (mem_filter.mpr ⟨mem_erase.mpr ⟨hxa, hxT⟩, ?_, hsx⟩))
    refine mem_erase.mpr ⟨fun h' => hxsa ?_, hsxT⟩
    rw [← h', hσ x]
  by_cases hE : σ a ∈ T ∧ σ a ≠ a
  · -- the antipode a* of a is in Y' and is unpaired there
    have hsaY : σ a ∈ Y' := mem_erase.mpr ⟨hE.2, hE.1⟩
    have hsaP : σ a ∉ P := by
      intro h'
      have := (mem_filter.mp h').2.1
      rw [hσ a] at this
      exact (notMem_erase a T) this
    have hPY2 : P ⊆ Y'.erase (σ a) := fun x hx =>
      mem_erase.mpr ⟨fun h' => hsaP (h' ▸ hx), hPY hx⟩
    have hc1 := card_le_card hPY2
    rw [card_erase_of_mem hsaY] at hc1
    have hc2 := (card_le_card hcover).trans (card_insert_le _ _)
    have hc3 := card_insert_le (σ a) P
    have hc22 : P.card ≤ 22 := by omega
    refine ⟨hc22, by omega, ?_⟩
    calc P.card * (Y'.card - 2) ≤ 22 * 21 := Nat.mul_le_mul hc22 (by omega)
      _ = 462 := by norm_num
  · -- otherwise no paired point of T is a or σ a
    have hcover2 : paired σ T ⊆ P := by
      intro x hx
      have hx' := hcover hx
      obtain ⟨hxT, hsxT, hsx⟩ := mem_filter.mp hx
      rcases mem_insert.mp hx' with hxa | hx'
      · rw [hxa] at hsxT hsx; exact absurd ⟨hsxT, hsx⟩ hE
      rcases mem_insert.mp hx' with hxs | hx'
      · exfalso; apply hE
        rw [hxs] at hxT hsx
        refine ⟨hxT, fun h' => hsx ?_⟩
        rw [h']; exact h'
      · exact hx'
    have hc1 := card_le_card hPY
    have hc2 := card_le_card hcover2
    have hc22 : P.card ≤ 22 := by omega
    refine ⟨hc22, by omega, ?_⟩
    calc P.card * (Y'.card - 2) ≤ 22 * 20 := Nat.mul_le_mul hc22 (by omega)
      _ ≤ 462 := by norm_num

end Abstract

/- ## Geometric instance: rectangular conics in the poor case -/

/-- The poor-case hypothesis, verbatim from H3 (= prover 19's Poor). -/
def Poor (X : Finset ℝ²) : Prop :=
  ∀ (A B D E F : ℝ), (A ≠ 0 ∨ B ≠ 0) → ∀ Z ⊆ X,
    (∀ p ∈ Z, A * (p 0 ^ 2 - p 1 ^ 2) + 2 * B * (p 0 * p 1) + D * p 0 + E * p 1 + F = 0) →
    (∀ p ∈ Z, ∀ q ∈ Z, p ≠ q →
      (A ^ 2 + B ^ 2) * (p 0 + q 0) + (A * D + B * E) ≠ 0 ∨
      (A ^ 2 + B ^ 2) * (p 1 + q 1) - (A * E - B * D) ≠ 0) →
    Z.card ≤ 12

/-- Symmetric about the centre of the conic, written exactly as in Poor. -/
def SymC (A B D E : ℝ) (p q : ℝ²) : Prop :=
  (A ^ 2 + B ^ 2) * (p 0 + q 0) + (A * D + B * E) = 0 ∧
  (A ^ 2 + B ^ 2) * (p 1 + q 1) - (A * E - B * D) = 0

/-- Points of S having a distinct symmetric partner in S (the "mirror-paired" points). -/
noncomputable def pairedC (A B D E : ℝ) (S : Finset ℝ²) : Finset ℝ² := by
  classical exact S.filter (fun p => ∃ q ∈ S, q ≠ p ∧ SymC A B D E p q)

lemma ext2 {p q : ℝ²} (h0 : p 0 = q 0) (h1 : p 1 = q 1) : p = q := by
  ext i; fin_cases i <;> simp [h0, h1]

/-- **Per-conic share bound (poor case).** Let S ⊆ X lie on the rectangular conic
A(x²-y²)+2Bxy+Dx+Ey+F = 0 and contain the vertex a. With Y' = S \ {a} (m = |Y'| points) and
c = number of points of Y' having a distinct symmetric partner in Y' (c = 2 p_H), we get
c ≤ 22, 2m ≤ 24 + c and c (m - 2) ≤ 462, i.e. p_H (m_H - 2) ≤ 231. -/
theorem conic_share_le_231 {X : Finset ℝ²} (poor : Poor X) (A B D E F : ℝ) (hAB : A ≠ 0 ∨ B ≠ 0)
    (S : Finset ℝ²) (hSX : S ⊆ X) (a : ℝ²) (haS : a ∈ S)
    (hS : ∀ p ∈ S, A * (p 0 ^ 2 - p 1 ^ 2) + 2 * B * (p 0 * p 1) + D * p 0 + E * p 1 + F = 0) :
    (pairedC A B D E (S.erase a)).card ≤ 22 ∧
    2 * (S.erase a).card ≤ 24 + (pairedC A B D E (S.erase a)).card ∧
    (pairedC A B D E (S.erase a)).card * ((S.erase a).card - 2) ≤ 462 := by
  classical
  set K := A ^ 2 + B ^ 2 with hK
  have Kpos : 0 < K := by
    rcases hAB with h | h
    · have := pow_pos (abs_pos.mpr h) 2; rw [sq_abs] at this; positivity
    · have := pow_pos (abs_pos.mpr h) 2; rw [sq_abs] at this; positivity
  set h0 := -(A * D + B * E) / K
  set h1 := (A * E - B * D) / K
  let c : ℝ² := EuclideanSpace.single 0 h0 + EuclideanSpace.single 1 h1
  have c0 : c 0 = h0 := by simp [c]
  have c1 : c 1 = h1 := by simp [c]
  let σ : ℝ² → ℝ² := fun p => c - p
  have hσ : Function.Involutive σ := fun p => sub_sub_cancel c p
  have σ0 : ∀ p : ℝ², σ p 0 = h0 - p 0 := fun p => by
    show (c - p) 0 = h0 - p 0
    rw [PiLp.sub_apply, c0]
  have σ1 : ∀ p : ℝ², σ p 1 = h1 - p 1 := fun p => by
    show (c - p) 1 = h1 - p 1
    rw [PiLp.sub_apply, c1]
  have symiff : ∀ p q : ℝ², SymC A B D E p q ↔ q = σ p := by
    intro p q
    constructor
    · rintro ⟨e0, e1⟩
      apply ext2
      · rw [σ0]; simp only [h0]; field_simp; linarith
      · rw [σ1]; simp only [h1]; field_simp; linarith
    · rintro rfl
      constructor
      · rw [σ0]; simp only [h0]; field_simp; ring
      · rw [σ1]; simp only [h1]; field_simp; ring
  have hpe : ∀ T : Finset ℝ², pairedC A B D E T = paired σ T := by
    intro T
    ext p
    simp only [pairedC, paired, mem_filter]
    constructor
    · rintro ⟨hp, q, hq, hqp, hs⟩
      rw [symiff] at hs; subst hs; exact ⟨hp, hq, hqp⟩
    · rintro ⟨hp, hq, hqp⟩
      exact ⟨hp, σ p, hq, hqp, (symiff p (σ p)).mpr rfl⟩
  have hpoor : ∀ Z ⊆ S, Free σ Z → Z.card ≤ 12 := by
    intro Z hZ hfree
    refine poor A B D E F hAB Z (hZ.trans hSX) (fun p hp => hS p (hZ hp)) ?_
    intro p hp q hq hpq
    by_contra hcon
    simp only [ne_eq, not_or, not_not] at hcon
    exact hfree p hp q hq hpq ((symiff p q).mp hcon)
  rw [hpe]
  exact share_bound σ hσ S a haS hpoor

end OMA.Erdos827P33

#print axioms OMA.Erdos827P33.share_bound
#print axioms OMA.Erdos827P33.conic_share_le_231
