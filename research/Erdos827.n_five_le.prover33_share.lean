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


/- ## Pairing exclusivity (prover 33)

If a rectangular conic through a, x, y has x paired with z (z = σ x), then z lies on a fixed circle
through a and y (the image of the nine-point circle of a x y under the homothety (x, 2)):
in complex notation Im[(a-x)(a-z) · conj((y-x)(y-z))] = 0 (partner_arc).
Hence if x is paired with z₁ on one rectangular conic through a, x, y and with z₂ on another, then
the cross-ratio of a, y, z₁, z₂ is real (two_partners_concyclic): the four points are concyclic or
collinear.  In general position (z₁ ≠ z₂, both ≠ a, y) this is impossible, so for fixed x, y at most
ONE rectangular conic through a, x, y pairs x with a partner other than y. -/

/-- The points of the rectangular conic. -/
def OnC (A B D E F : ℝ) (p : ℝ²) : Prop :=
  A * (p 0 ^ 2 - p 1 ^ 2) + 2 * B * (p 0 * p 1) + D * p 0 + E * p 1 + F = 0

/-- Im[(a-x)(a-z) conj((y-x)(y-z))] up to sign, in coordinates. -/
def arcG (a x y z : ℝ²) : ℝ :=
  ((a 0 - x 0) * (a 0 - z 0) - (a 1 - x 1) * (a 1 - z 1)) *
      ((y 0 - x 0) * (y 1 - z 1) + (y 1 - x 1) * (y 0 - z 0)) -
    ((a 0 - x 0) * (a 1 - z 1) + (a 1 - x 1) * (a 0 - z 0)) *
      ((y 0 - x 0) * (y 0 - z 0) - (y 1 - x 1) * (y 1 - z 1))

theorem partner_arc {A B D E F : ℝ} (hAB : A ≠ 0 ∨ B ≠ 0) {a x y z : ℝ²}
    (ha : OnC A B D E F a) (hx : OnC A B D E F x) (hy : OnC A B D E F y) (hz : SymC A B D E x z) :
    arcG a x y z = 0 := by
  unfold OnC at ha hx hy
  obtain ⟨e0, e1⟩ := hz
  have Kpos : 0 < A ^ 2 + B ^ 2 := by
    rcases hAB with h | h
    · have := pow_pos (abs_pos.mpr h) 2; rw [sq_abs] at this; positivity
    · have := pow_pos (abs_pos.mpr h) 2; rw [sq_abs] at this; positivity
  have hU : (A ^ 2 + B ^ 2) * (A * ((a 0 - x 0) * (a 0 - z 0) - (a 1 - x 1) * (a 1 - z 1)) +
      B * ((a 0 - x 0) * (a 1 - z 1) + (a 1 - x 1) * (a 0 - z 0))) = 0 := by
    linear_combination (A ^ 2 + B ^ 2) * ha - (A ^ 2 + B ^ 2) * hx
      - (a 0 - x 0) * (A * e0 + B * e1) - (a 1 - x 1) * (B * e0 - A * e1)
  have hV : (A ^ 2 + B ^ 2) * (A * ((y 0 - x 0) * (y 0 - z 0) - (y 1 - x 1) * (y 1 - z 1)) +
      B * ((y 0 - x 0) * (y 1 - z 1) + (y 1 - x 1) * (y 0 - z 0))) = 0 := by
    linear_combination (A ^ 2 + B ^ 2) * hy - (A ^ 2 + B ^ 2) * hx
      - (y 0 - x 0) * (A * e0 + B * e1) - (y 1 - x 1) * (B * e0 - A * e1)
  have hU' := (mul_eq_zero.mp hU).resolve_left Kpos.ne'
  have hV' := (mul_eq_zero.mp hV).resolve_left Kpos.ne'
  unfold arcG
  rcases hAB with hA | hB
  · apply mul_left_cancel₀ hA
    linear_combination ((y 0 - x 0) * (y 1 - z 1) + (y 1 - x 1) * (y 0 - z 0)) * hU'
      - ((a 0 - x 0) * (a 1 - z 1) + (a 1 - x 1) * (a 0 - z 0)) * hV'
  · apply mul_left_cancel₀ hB
    linear_combination -((y 0 - x 0) * (y 0 - z 0) - (y 1 - x 1) * (y 1 - z 1)) * hU'
      + ((a 0 - x 0) * (a 0 - z 0) - (a 1 - x 1) * (a 1 - z 1)) * hV'

/-- Im[(a-z)(y-w) conj((y-z)(a-w))]: zero iff a, y, z, w are concyclic or collinear
(real cross-ratio). -/
def cyc4 (a y z w : ℝ²) : ℝ :=
  ((a 1 - z 1) * (y 0 - z 0) - (a 0 - z 0) * (y 1 - z 1)) *
      ((a 0 - w 0) * (y 0 - w 0) + (a 1 - w 1) * (y 1 - w 1)) -
    ((a 0 - z 0) * (y 0 - z 0) + (a 1 - z 1) * (y 1 - z 1)) *
      ((a 1 - w 1) * (y 0 - w 0) - (a 0 - w 0) * (y 1 - w 1))

lemma im_trick (s0 s1 t0 t1 u0 u1 : ℝ) (h1 : s0 * t1 + s1 * t0 = 0) (h2 : s0 * u1 + s1 * u0 = 0) :
    (s0 ^ 2 + s1 ^ 2) * (t1 * u0 - t0 * u1) = 0 := by
  linear_combination (s0 * u0 - s1 * u1) * h1 - (s0 * t0 - s1 * t1) * h2

lemma core_cyc (a0 a1 x0 x1 y0 y1 z0 z1 w0 w1 : ℝ)
    (h1 : ((a0 - x0) * (a0 - z0) - (a1 - x1) * (a1 - z1)) *
      ((y0 - x0) * (y1 - z1) + (y1 - x1) * (y0 - z0)) -
      ((a0 - x0) * (a1 - z1) + (a1 - x1) * (a0 - z0)) *
      ((y0 - x0) * (y0 - z0) - (y1 - x1) * (y1 - z1)) = 0)
    (h2 : ((a0 - x0) * (a0 - w0) - (a1 - x1) * (a1 - w1)) *
      ((y0 - x0) * (y1 - w1) + (y1 - x1) * (y0 - w0)) -
      ((a0 - x0) * (a1 - w1) + (a1 - x1) * (a0 - w0)) *
      ((y0 - x0) * (y0 - w0) - (y1 - x1) * (y1 - w1)) = 0)
    (hP : 0 < (a0 - x0) ^ 2 + (a1 - x1) ^ 2) (hQ : 0 < (y0 - x0) ^ 2 + (y1 - x1) ^ 2) :
    ((a1 - z1) * (y0 - z0) - (a0 - z0) * (y1 - z1)) *
      ((a0 - w0) * (y0 - w0) + (a1 - w1) * (y1 - w1)) -
    ((a0 - z0) * (y0 - z0) + (a1 - z1) * (y1 - z1)) *
      ((a1 - w1) * (y0 - w0) - (a0 - w0) * (y1 - w1)) = 0 := by
  have key := im_trick
    ((a0 - x0) * (y0 - x0) + (a1 - x1) * (y1 - x1))
    ((a1 - x1) * (y0 - x0) - (a0 - x0) * (y1 - x1))
    ((a0 - z0) * (y0 - z0) + (a1 - z1) * (y1 - z1))
    ((a1 - z1) * (y0 - z0) - (a0 - z0) * (y1 - z1))
    ((a0 - w0) * (y0 - w0) + (a1 - w1) * (y1 - w1))
    ((a1 - w1) * (y0 - w0) - (a0 - w0) * (y1 - w1))
    (by linear_combination (-1 : ℝ) * h1) (by linear_combination (-1 : ℝ) * h2)
  have hS : ((a0 - x0) * (y0 - x0) + (a1 - x1) * (y1 - x1)) ^ 2 +
      ((a1 - x1) * (y0 - x0) - (a0 - x0) * (y1 - x1)) ^ 2 =
      ((a0 - x0) ^ 2 + (a1 - x1) ^ 2) * ((y0 - x0) ^ 2 + (y1 - x1) ^ 2) := by ring
  rw [hS] at key
  have := (mul_eq_zero.mp key).resolve_left (mul_pos hP hQ).ne'
  linear_combination this

/-- **Pairing exclusivity.** x paired with z on one rectangular conic through a, x, y and with w on
another one: then a, y, z, w are concyclic or collinear. -/
theorem two_partners_concyclic {A B D E F A' B' D' E' F' : ℝ} (hAB : A ≠ 0 ∨ B ≠ 0)
    (hAB' : A' ≠ 0 ∨ B' ≠ 0) {a x y z w : ℝ²} (hax : a ≠ x) (hyx : y ≠ x)
    (ha : OnC A B D E F a) (hx : OnC A B D E F x) (hy : OnC A B D E F y) (hz : SymC A B D E x z)
    (ha' : OnC A' B' D' E' F' a) (hx' : OnC A' B' D' E' F' x) (hy' : OnC A' B' D' E' F' y)
    (hw : SymC A' B' D' E' x w) :
    cyc4 a y z w = 0 := by
  have h1 := partner_arc hAB ha hx hy hz
  have h2 := partner_arc hAB' ha' hx' hy' hw
  have hP : 0 < (a 0 - x 0) ^ 2 + (a 1 - x 1) ^ 2 := by
    by_contra hc
    apply hax
    apply ext2 <;> nlinarith [sq_nonneg (a 0 - x 0), sq_nonneg (a 1 - x 1)]
  have hQ : 0 < (y 0 - x 0) ^ 2 + (y 1 - x 1) ^ 2 := by
    by_contra hc
    apply hyx
    apply ext2 <;> nlinarith [sq_nonneg (y 0 - x 0), sq_nonneg (y 1 - x 1)]
  exact core_cyc (a 0) (a 1) (x 0) (x 1) (y 0) (y 1) (z 0) (z 1) (w 0) (w 1) h1 h2 hP hQ


/- ## Orthocentric obstruction (prover 33)

A rectangular conic through a, y and through the orthocentre h of a triangle a y r: if h is paired on
the conic (its centre-symmetric partner z is a point), then a, y, z, r are concyclic or collinear
(the classical fact that the reflection of the orthocentre in the centre lies on the circumcircle).
Consequence in general position: on a rectangular conic containing an orthocentric quadruple of X,
none of the four points is paired (each of them is the orthocentre of the other three). In particular
two distinct rectangular conics through a share at most 2 further points of X unless the 4 common
points are orthocentric, and then none of the common points is paired on either conic. -/

lemma core_ortho (a0 a1 h0 h1 y0 y1 r0 r1 z0 z1 : ℝ)
    (harc : ((a0 - h0) * (a0 - z0) - (a1 - h1) * (a1 - z1)) *
      ((y0 - h0) * (y1 - z1) + (y1 - h1) * (y0 - z0)) -
      ((a0 - h0) * (a1 - z1) + (a1 - h1) * (a0 - z0)) *
      ((y0 - h0) * (y0 - z0) - (y1 - h1) * (y1 - z1)) = 0)
    (e1 : (h0 - a0) * (r0 - y0) + (h1 - a1) * (r1 - y1) = 0)
    (e2 : (h0 - y0) * (r0 - a0) + (h1 - y1) * (r1 - a1) = 0)
    (hP : 0 < (a0 - h0) ^ 2 + (a1 - h1) ^ 2) (hQ : 0 < (y0 - h0) ^ 2 + (y1 - h1) ^ 2) :
    ((a1 - z1) * (y0 - z0) - (a0 - z0) * (y1 - z1)) *
      ((a0 - r0) * (y0 - r0) + (a1 - r1) * (y1 - r1)) -
    ((a0 - z0) * (y0 - z0) + (a1 - z1) * (y1 - z1)) *
      ((a1 - r1) * (y0 - r0) - (a0 - r0) * (y1 - r1)) = 0 := by
  have hu : ((a0 - h0) * (y0 - h0) + (a1 - h1) * (y1 - h1)) *
      ((a1 - r1) * (y0 - r0) - (a0 - r0) * (y1 - r1)) +
      ((a1 - h1) * (y0 - h0) - (a0 - h0) * (y1 - h1)) *
      ((a0 - r0) * (y0 - r0) + (a1 - r1) * (y1 - r1)) = 0 := by
    linear_combination (a0 * h1 - a0 * y1 - a1 * h0 + a1 * y0 + h0 * r1 - h1 * r0 - y0 * r1 + y1 * r0) * e1 + (-a0 * y1 + a0 * r1 + a1 * y0 - a1 * r0 + h0 * y1 - h0 * r1 - h1 * y0 + h1 * r0) * e2
  have key := im_trick
    ((a0 - h0) * (y0 - h0) + (a1 - h1) * (y1 - h1))
    ((a1 - h1) * (y0 - h0) - (a0 - h0) * (y1 - h1))
    ((a0 - z0) * (y0 - z0) + (a1 - z1) * (y1 - z1))
    ((a1 - z1) * (y0 - z0) - (a0 - z0) * (y1 - z1))
    ((a0 - r0) * (y0 - r0) + (a1 - r1) * (y1 - r1))
    ((a1 - r1) * (y0 - r0) - (a0 - r0) * (y1 - r1))
    (by linear_combination (-1 : ℝ) * harc) hu
  have hS : ((a0 - h0) * (y0 - h0) + (a1 - h1) * (y1 - h1)) ^ 2 +
      ((a1 - h1) * (y0 - h0) - (a0 - h0) * (y1 - h1)) ^ 2 =
      ((a0 - h0) ^ 2 + (a1 - h1) ^ 2) * ((y0 - h0) ^ 2 + (y1 - h1) ^ 2) := by ring
  rw [hS] at key
  have := (mul_eq_zero.mp key).resolve_left (mul_pos hP hQ).ne'
  linear_combination this

/-- **Orthocentric obstruction.** h = orthocentre of a y r ((h-a)⊥(r-y), (h-y)⊥(r-a)) lies with a, y on a
rectangular conic and z is h's centre-symmetric partner: then a, y, z, r are concyclic or collinear. -/
theorem ortho_partner_concyclic {A B D E F : ℝ} (hAB : A ≠ 0 ∨ B ≠ 0) {a h y r z : ℝ²}
    (ha : OnC A B D E F a) (hh : OnC A B D E F h) (hy : OnC A B D E F y) (hz : SymC A B D E h z)
    (e1 : (h 0 - a 0) * (r 0 - y 0) + (h 1 - a 1) * (r 1 - y 1) = 0)
    (e2 : (h 0 - y 0) * (r 0 - a 0) + (h 1 - y 1) * (r 1 - a 1) = 0)
    (hah : a ≠ h) (hyh : y ≠ h) :
    cyc4 a y z r = 0 := by
  have harc := partner_arc hAB ha hh hy hz
  have hP : 0 < (a 0 - h 0) ^ 2 + (a 1 - h 1) ^ 2 := by
    by_contra hc
    apply hah
    apply ext2 <;> nlinarith [sq_nonneg (a 0 - h 0), sq_nonneg (a 1 - h 1)]
  have hQ : 0 < (y 0 - h 0) ^ 2 + (y 1 - h 1) ^ 2 := by
    by_contra hc
    apply hyh
    apply ext2 <;> nlinarith [sq_nonneg (y 0 - h 0), sq_nonneg (y 1 - h 1)]
  exact core_ortho (a 0) (a 1) (h 0) (h 1) (y 0) (y 1) (r 0) (r 1) (z 0) (z 1) harc e1 e2 hP hQ

end OMA.Erdos827P33

#print axioms OMA.Erdos827P33.share_bound
#print axioms OMA.Erdos827P33.conic_share_le_231
#print axioms OMA.Erdos827P33.partner_arc
#print axioms OMA.Erdos827P33.two_partners_concyclic
#print axioms OMA.Erdos827P33.ortho_partner_concyclic
