import FormalConjectures.ErdosProblems.«827»
import Mathlib

/-! # Erdős 827 leaf H2 (prover 12): two rectangular conics share at most 4 points

Elementary (Bézout-free) proof of the conic-conic bound needed for the poor case:
two non-proportional rectangular conics A(x²-y²)+2Bxy+Dx+Ey+F = 0 meet in at most 4 points of
any set with no three points on a line.  Method: in the pencil take G with A = 0; it is a line
(at most 2 points), a line pair (at most 4 points) or a hyperbola (x-x₀)(y-y₀) = k, k ≠ 0,
parametrised by u = x - x₀; the other conic then becomes a nonzero quartic in u. -/

namespace OMA.Erdos827P12
open Erdos827 EuclideanGeometry Polynomial

lemma ext2 {p q : ℝ²} (h0 : p 0 = q 0) (h1 : p 1 = q 1) : p = q := by
  ext i; fin_cases i
  · exact h0
  · exact h1

/-- Core. On the hyperbola (x-x₀)(y-y₀) = k (k ≠ 0) a rectangular conic, written in the
shifted coordinates, that is not a multiple of uv - k has at most 4 points. -/
theorem hyp_inter_le_four (S : Finset ℝ²) (x0 y0 k A B D E F : ℝ) (hk : k ≠ 0)
    (hnd : A ≠ 0 ∨ D ≠ 0 ∨ E ≠ 0 ∨ F + 2 * B * k ≠ 0)
    (hS : ∀ p ∈ S, (p 0 - x0) * (p 1 - y0) = k ∧
      A * ((p 0 - x0) ^ 2 - (p 1 - y0) ^ 2) + 2 * B * ((p 0 - x0) * (p 1 - y0))
        + D * (p 0 - x0) + E * (p 1 - y0) + F = 0) :
    S.card ≤ 4 := by
  set q : ℝ[X] := C A * X ^ 4 + C D * X ^ 3 + C (F + 2 * B * k) * X ^ 2 + C (E * k) * X
    + C (-(A * k ^ 2)) with hqdef
  have c4 : q.coeff 4 = A := by simp only [hqdef, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]; norm_num
  have c3 : q.coeff 3 = D := by simp only [hqdef, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]; norm_num
  have c2 : q.coeff 2 = F + 2 * B * k := by simp only [hqdef, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]; norm_num
  have c1 : q.coeff 1 = E * k := by simp only [hqdef, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]; norm_num
  have hq0 : q ≠ 0 := by
    intro h
    rw [h] at c4 c3 c2 c1
    simp only [coeff_zero] at c4 c3 c2 c1
    rcases hnd with h' | h' | h' | h'
    · exact h' c4.symm
    · exact h' c3.symm
    · exact h' (by
        have : E * k = 0 := c1.symm
        rcases mul_eq_zero.mp this with h'' | h''
        · exact h''
        · exact absurd h'' hk)
    · exact h' c2.symm
  have hdeg : q.natDegree ≤ 4 := by
    rw [hqdef]; compute_degree
  have hroot : ∀ p ∈ S, (p 0 - x0) ∈ q.roots := by
    intro p hp
    obtain ⟨h1, h2⟩ := hS p hp
    rw [mem_roots hq0, IsRoot, hqdef]
    simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X]
    set u := p 0 - x0
    set v := p 1 - y0
    linear_combination u ^ 2 * h2 + (A * (u * v + k) - 2 * B * u ^ 2 - E * u) * h1
  have hinj : Set.InjOn (fun p : ℝ² => p 0 - x0) (S : Set ℝ²) := by
    intro p hp p' hp' h
    simp only at h
    have e0 : p 0 = p' 0 := by linarith
    obtain ⟨h1, -⟩ := hS p hp
    obtain ⟨h1', -⟩ := hS p' hp'
    have hu : p 0 - x0 ≠ 0 := by
      intro h0; rw [h0, zero_mul] at h1; exact hk h1.symm
    have : (p 0 - x0) * (p 1 - y0) = (p 0 - x0) * (p' 1 - y0) := by
      rw [h1, h, h1']
    have e1 : p 1 = p' 1 := by
      have := mul_left_cancel₀ hu this; linarith
    exact ext2 e0 e1
  calc S.card = (S.image (fun p : ℝ² => p 0 - x0)).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ q.roots.toFinset.card := by
        apply Finset.card_le_card
        intro t ht
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ht
        exact Multiset.mem_toFinset.mpr (hroot p hp)
    _ ≤ q.roots.card := Multiset.toFinset_card_le _
    _ ≤ q.natDegree := card_roots' q
    _ ≤ 4 := hdeg


/-- The leaf's rectangular-conic form. -/
def rc (A B D E F : ℝ) (p : ℝ²) : ℝ :=
  A * (p 0 ^ 2 - p 1 ^ 2) + 2 * B * (p 0 * p 1) + D * p 0 + E * p 1 + F

/-- No three points of S on a line a x + b y + c = 0. -/
def NoThreeOnLine (S : Finset ℝ²) : Prop :=
  ∀ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0) → (S.filter (fun p => a * p 0 + b * p 1 + c = 0)).card ≤ 2

/-- Pencil step. G = 2B xy + Dx + Ey + F (nonzero, no x²-y² term) and a rectangular conic K that is
not a nonzero multiple-relation s K = t G with s ≠ 0 share at most 4 points of S. -/
theorem pencil_le_four (S : Finset ℝ²) (Bg Dg Eg Fg Ak Bk Dk Ek Fk : ℝ)
    (hcol : NoThreeOnLine S)
    (hGnz : Bg ≠ 0 ∨ Dg ≠ 0 ∨ Eg ≠ 0 ∨ Fg ≠ 0)
    (hnm : ∀ s t : ℝ, s ≠ 0 → ¬ (s * Ak = 0 ∧ s * Bk = t * Bg ∧ s * Dk = t * Dg ∧
      s * Ek = t * Eg ∧ s * Fk = t * Fg))
    (hG : ∀ p ∈ S, 2 * Bg * (p 0 * p 1) + Dg * p 0 + Eg * p 1 + Fg = 0)
    (hK : ∀ p ∈ S, rc Ak Bk Dk Ek Fk p = 0) :
    S.card ≤ 4 := by
  by_cases hB : Bg = 0
  · by_cases hDE : Dg ≠ 0 ∨ Eg ≠ 0
    · have hsub : S.filter (fun p => Dg * p 0 + Eg * p 1 + Fg = 0) = S := by
        apply Finset.filter_true_of_mem
        intro p hp; have := hG p hp; rw [hB] at this; linarith
      have := hcol Dg Eg Fg hDE
      rw [hsub] at this; omega
    · push Not at hDE
      have hF : Fg ≠ 0 := by
        rcases hGnz with h | h | h | h
        · exact absurd hB h
        · exact absurd hDE.1 h
        · exact absurd hDE.2 h
        · exact h
      have : S = ∅ := by
        apply Finset.eq_empty_of_forall_notMem
        intro p hp; have := hG p hp; rw [hB, hDE.1, hDE.2] at this
        apply hF; linarith
      rw [this]; simp
  · obtain ⟨x0, hx⟩ : ∃ x0 : ℝ, 2 * Bg * x0 = -Eg := ⟨-Eg / (2 * Bg), by field_simp⟩
    obtain ⟨y0, hy⟩ : ∃ y0 : ℝ, 2 * Bg * y0 = -Dg := ⟨-Dg / (2 * Bg), by field_simp⟩
    obtain ⟨k, hk'⟩ : ∃ k : ℝ, 4 * Bg ^ 2 * k = Dg * Eg - 2 * Bg * Fg :=
      ⟨(Dg * Eg - 2 * Bg * Fg) / (4 * Bg ^ 2), by field_simp⟩
    have hhyp : ∀ p ∈ S, (p 0 - x0) * (p 1 - y0) = k := by
      intro p hp
      have hGp := hG p hp
      have h4 : (4 * Bg ^ 2) * ((p 0 - x0) * (p 1 - y0)) = (4 * Bg ^ 2) * k := by
        linear_combination 2 * Bg * hGp - hk' - (2 * Bg * p 1 + Dg) * hx
          - (2 * Bg * p 0 + Eg) * hy + (2 * Bg * y0 + Dg) * hx
      have h4ne : (4 * Bg ^ 2) ≠ 0 := by positivity
      exact mul_left_cancel₀ h4ne h4
    by_cases hk0 : k = 0
    · have hsub : S ⊆ S.filter (fun p => 1 * p 0 + 0 * p 1 + (-x0) = 0) ∪
          S.filter (fun p => 0 * p 0 + 1 * p 1 + (-y0) = 0) := by
        intro p hp
        have := hhyp p hp; rw [hk0] at this
        rcases mul_eq_zero.mp this with h | h
        · apply Finset.mem_union_left; rw [Finset.mem_filter]; exact ⟨hp, by linarith⟩
        · apply Finset.mem_union_right; rw [Finset.mem_filter]; exact ⟨hp, by linarith⟩
      have h1 := hcol 1 0 (-x0) (Or.inl one_ne_zero)
      have h2 := hcol 0 1 (-y0) (Or.inr one_ne_zero)
      calc S.card ≤ _ := Finset.card_le_card hsub
        _ ≤ _ := Finset.card_union_le _ _
        _ ≤ 4 := by omega
    · apply hyp_inter_le_four S x0 y0 k Ak Bk (2 * Ak * x0 + 2 * Bk * y0 + Dk)
        (-2 * Ak * y0 + 2 * Bk * x0 + Ek) (rc Ak Bk Dk Ek Fk (x0 • (EuclideanSpace.single 0 1)
          + y0 • (EuclideanSpace.single 1 1))) hk0
      · by_contra hcon
        push Not at hcon
        obtain ⟨hA, hD, hE, hF⟩ := hcon
        simp only [rc, PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply] at hF
        norm_num at hF
        apply hnm Bg Bk hB
        refine ⟨by rw [hA, mul_zero], by ring, ?_, ?_, ?_⟩
        · rw [hA] at hD; linear_combination Bg * hD - Bk * hy
        · rw [hA] at hE; linear_combination Bg * hE - Bk * hx
        · rw [hA] at hD hE hF
          have h2B : (2 * Bg) ≠ 0 := by positivity
          have : (2 * Bg) * (Bg * Fk - Bk * Fg) = 0 := by
            linear_combination -2 * Bg ^ 2 * x0 * hD - 2 * Bg ^ 2 * y0 * hE + 2 * Bg ^ 2 * hF
              + 2 * Bg * Bk * x0 * hy - Bk * Dg * hx - Bk * hk'
          have := (mul_eq_zero.mp this).resolve_left h2B
          linarith
      · intro p hp
        refine ⟨hhyp p hp, ?_⟩
        have hKp := hK p hp
        simp only [rc, PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply] at hKp ⊢
        norm_num
        linear_combination hKp

/-- **Two rectangular conics share at most 4 points** of a set with no three on a line, unless
their coefficient vectors are proportional. Bézout-free. -/
theorem two_rect_conics_le_four (S : Finset ℝ²) (A1 B1 D1 E1 F1 A2 B2 D2 E2 F2 : ℝ)
    (hcol : NoThreeOnLine S)
    (hind : ∀ l m : ℝ, l * A1 + m * A2 = 0 → l * B1 + m * B2 = 0 → l * D1 + m * D2 = 0 →
      l * E1 + m * E2 = 0 → l * F1 + m * F2 = 0 → l = 0 ∧ m = 0)
    (h1 : ∀ p ∈ S, rc A1 B1 D1 E1 F1 p = 0) (h2 : ∀ p ∈ S, rc A2 B2 D2 E2 F2 p = 0) :
    S.card ≤ 4 := by
  by_cases hA : A1 = 0 ∧ A2 = 0
  · obtain ⟨hA1, hA2⟩ := hA
    apply pencil_le_four S B1 D1 E1 F1 A2 B2 D2 E2 F2 hcol
    · by_contra hc; push Not at hc
      have := hind 1 0 (by rw [hA1]; ring) (by rw [hc.1]; ring) (by rw [hc.2.1]; ring)
        (by rw [hc.2.2.1]; ring) (by rw [hc.2.2.2]; ring)
      exact one_ne_zero this.1
    · rintro s t hs ⟨-, hb, hd, he, hf⟩
      have := hind (-t) s (by rw [hA1, hA2]; ring) (by linarith) (by linarith) (by linarith)
        (by linarith)
      exact hs this.2
    · intro p hp; have := h1 p hp; simp only [rc] at this; rw [hA1] at this; linarith
    · exact h2
  · have hGnz : (A2 * B1 - A1 * B2) ≠ 0 ∨ (A2 * D1 - A1 * D2) ≠ 0 ∨ (A2 * E1 - A1 * E2) ≠ 0 ∨
        (A2 * F1 - A1 * F2) ≠ 0 := by
      by_contra hc; push Not at hc
      have := hind A2 (-A1) (by ring) (by linarith [hc.1]) (by linarith [hc.2.1])
        (by linarith [hc.2.2.1]) (by linarith [hc.2.2.2])
      exact hA ⟨by linarith [this.2], this.1⟩
    have hG : ∀ p ∈ S, 2 * (A2 * B1 - A1 * B2) * (p 0 * p 1) + (A2 * D1 - A1 * D2) * p 0 +
        (A2 * E1 - A1 * E2) * p 1 + (A2 * F1 - A1 * F2) = 0 := by
      intro p hp
      have e1 := h1 p hp; have e2 := h2 p hp
      simp only [rc] at e1 e2
      linear_combination A2 * e1 - A1 * e2
    by_cases hA1 : A1 = 0
    · have hA2 : A2 ≠ 0 := fun h => hA ⟨hA1, h⟩
      apply pencil_le_four S _ _ _ _ A2 B2 D2 E2 F2 hcol hGnz _ hG h2
      rintro s t hs ⟨ha, -⟩
      exact hs ((mul_eq_zero.mp ha).resolve_right hA2)
    · apply pencil_le_four S _ _ _ _ A1 B1 D1 E1 F1 hcol hGnz _ hG h1
      rintro s t hs ⟨ha, -⟩
      exact hs ((mul_eq_zero.mp ha).resolve_right hA1)

section collinear
open Finset

lemma sq_sum_ne_zero {a b : ℝ} (h : a ≠ 0 ∨ b ≠ 0) : a ^ 2 + b ^ 2 ≠ 0 := by
  intro h0
  have ha : a ^ 2 = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
  have hb : b ^ 2 = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
  rcases h with h | h
  · exact h (sq_eq_zero_iff.mp ha)
  · exact h (sq_eq_zero_iff.mp hb)

lemma ne_sq_sum_ne_zero {u v : ℝ²} (h : u ≠ v) :
    (u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2 ≠ 0 := by
  apply sq_sum_ne_zero
  by_contra h0
  push Not at h0
  apply h
  exact ext2 (sub_eq_zero.mp h0.1) (sub_eq_zero.mp h0.2)

/-- Copied from wip/Erdos827_n_five_le_R1_assembled.lean (line 9211). -/
lemma collinear_le_two {X : Finset ℝ²} (hNT : NonTrilinear (X : Set ℝ²))
    {α β γ : ℝ} (hnz : α ^ 2 + β ^ 2 ≠ 0) :
    (X.filter (fun z : ℝ² => α * z 0 + β * z 1 + γ = 0)).card ≤ 2 := by
  by_contra h3
  push Not at h3
  obtain ⟨S, hSX, hS3⟩ := exists_subset_card_eq
    (by omega : 3 ≤ (X.filter (fun z : ℝ² => α * z 0 + β * z 1 + γ = 0)).card)
  obtain ⟨z₁, z₂, z₃, h12, h13, h23, hSeq⟩ := card_eq_three.mp hS3
  have hz₁ := mem_filter.mp (hSX (by rw [hSeq]; simp : z₁ ∈ S))
  have hz₂ := mem_filter.mp (hSX (by rw [hSeq]; simp : z₂ ∈ S))
  have hz₃ := mem_filter.mp (hSX (by rw [hSeq]; simp : z₃ ∈ S))
  apply hNT hz₁.1 hz₂.1 hz₃.1 h12 h23 h13
  · rw [collinear_iff_exists_forall_eq_smul_vadd]
    have hdet : (z₂ 0 - z₁ 0) * (z₃ 1 - z₁ 1) - (z₂ 1 - z₁ 1) * (z₃ 0 - z₁ 0) = 0 := by
      have e1 : α * (z₂ 0 - z₁ 0) + β * (z₂ 1 - z₁ 1) = 0 := by linarith [hz₁.2, hz₂.2]
      have e2 : α * (z₃ 0 - z₁ 0) + β * (z₃ 1 - z₁ 1) = 0 := by linarith [hz₁.2, hz₃.2]
      have idA : α * ((z₂ 0 - z₁ 0) * (z₃ 1 - z₁ 1) - (z₂ 1 - z₁ 1) * (z₃ 0 - z₁ 0)) = 0 := by
        linear_combination (z₃ 1 - z₁ 1) * e1 - (z₂ 1 - z₁ 1) * e2
      have idB : β * ((z₂ 0 - z₁ 0) * (z₃ 1 - z₁ 1) - (z₂ 1 - z₁ 1) * (z₃ 0 - z₁ 0)) = 0 := by
        linear_combination (z₂ 0 - z₁ 0) * e2 - (z₃ 0 - z₁ 0) * e1
      rcases eq_or_ne α 0 with rfl | ha
      · have hb : β ≠ 0 := by intro hb; rw [hb] at hnz; simp at hnz
        exact (mul_eq_zero.mp idB).resolve_left hb
      · exact (mul_eq_zero.mp idA).resolve_left ha
    refine ⟨z₁, z₂ - z₁, fun w hw => ?_⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    rcases hw with rfl | rfl | hw3
    · refine ⟨0, by simp⟩
    · refine ⟨1, by simp⟩
    · rw [hw3]
      have nz21 : (z₂ 0 - z₁ 0) ^ 2 + (z₂ 1 - z₁ 1) ^ 2 ≠ 0 := ne_sq_sum_ne_zero h12.symm
      rcases ne_or_eq (z₂ 0 - z₁ 0) 0 with hdx | hdx
      · refine ⟨(z₃ 0 - z₁ 0) / (z₂ 0 - z₁ 0), ?_⟩
        apply ext2
        · simp [vadd_eq_add]; field_simp; ring
        · simp [vadd_eq_add]; field_simp; linarith
      · have hdy : z₂ 1 - z₁ 1 ≠ 0 := by
          intro hdy; rw [hdx, hdy] at nz21; simp at nz21
        have hdx3 : z₃ 0 - z₁ 0 = 0 := by
          rw [hdx] at hdet; simp at hdet
          exact hdet.resolve_left hdy
        refine ⟨(z₃ 1 - z₁ 1) / (z₂ 1 - z₁ 1), ?_⟩
        apply ext2
        · simp [vadd_eq_add, hdx]; linarith
        · simp [vadd_eq_add]; field_simp; ring


/-- A non-trilinear set (in particular a set in general position) has no three points on a line. -/
theorem noThreeOnLine_of_nonTrilinear {S : Finset ℝ²} (h : NonTrilinear (S : Set ℝ²)) :
    NoThreeOnLine S := by
  intro a b c hab
  apply collinear_le_two h
  exact sq_sum_ne_zero hab

end collinear

/-- Leaf vocabulary: in a non-trilinear set (e.g. one in general position), two rectangular
conics with non-proportional coefficient vectors share at most 4 points. -/
theorem two_rect_conics_le_four_of_nonTrilinear {X : Finset ℝ²} (hX : NonTrilinear (X : Set ℝ²))
    (A1 B1 D1 E1 F1 A2 B2 D2 E2 F2 : ℝ)
    (hind : ∀ l m : ℝ, l * A1 + m * A2 = 0 → l * B1 + m * B2 = 0 → l * D1 + m * D2 = 0 →
      l * E1 + m * E2 = 0 → l * F1 + m * F2 = 0 → l = 0 ∧ m = 0) :
    (X.filter (fun p => rc A1 B1 D1 E1 F1 p = 0 ∧ rc A2 B2 D2 E2 F2 p = 0)).card ≤ 4 := by
  apply two_rect_conics_le_four _ A1 B1 D1 E1 F1 A2 B2 D2 E2 F2 _ hind
  · intro p hp; exact (Finset.mem_filter.mp hp).2.1
  · intro p hp; exact (Finset.mem_filter.mp hp).2.2
  · exact noThreeOnLine_of_nonTrilinear (fun x hx y hy z hz =>
      hX (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hy).1 (Finset.mem_filter.mp hz).1)

end OMA.Erdos827P12
