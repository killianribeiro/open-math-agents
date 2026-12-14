import FormalConjectures.ErdosProblems.«827»
import Mathlib

/-! # Erdős 827, R1.H2 of the poor-case leaf: orthocentric 4-sets and parallelograms (prover 27)

Prover 22: #RectPairs = #(non-orth. 4-sets with one admissible pair) + 2·#parallelograms
+ 6·#orthocentric 4-sets. Here we bound the last two counts by elementary means.

* Orthocentric 4-sets (prover 22's clause: some labelling x,y,b,c has xy ⟂ bc and xc ⟂ yb).
  All three opposite-edge pairs are then perpendicular. For a fixed pair {a,a'} of a set with no
  three collinear points, the complements Q \ {a,a'} of the orthocentric 4-sets Q ⊇ {a,a'} are
  pairwise disjoint (two of them sharing a point p would put p and both partners on the line
  through p perpendicular to aa'). Hence each pair lies in at most ⌊(n-2)/2⌋ of them, and by
  double counting 6·#orth ≤ C(n,2)·⌊(n-2)/2⌋; for n = 37, #orth ≤ 1887.
* Parallelograms / point reflections (second file section).
-/

namespace OMA.Erdos827P27
open Finset EuclideanGeometry

lemma ext2 {u v : ℝ²} (h0 : u 0 = v 0) (h1 : u 1 = v 1) : u = v := by
  ext i; fin_cases i
  · exact h0
  · exact h1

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
  exact h (ext2 (sub_eq_zero.mp h0.1) (sub_eq_zero.mp h0.2))

/-- Coordinate form of "no three points on a line". -/
def NoThreeOnLine (X : Finset ℝ²) : Prop :=
  ∀ α β γ : ℝ, α ^ 2 + β ^ 2 ≠ 0 → (X.filter (fun z : ℝ² => α * z 0 + β * z 1 + γ = 0)).card ≤ 2

/-- Prover 12's collinear_le_two (copied): a non-trilinear set has no three points on a line. -/
theorem noThreeOnLine_of_nonTrilinear {X : Finset ℝ²} (hNT : NonTrilinear (X : Set ℝ²)) :
    NoThreeOnLine X := by
  intro α β γ hnz
  by_contra h3
  push Not at h3
  obtain ⟨S, hSX, hS3⟩ := exists_subset_card_eq
    (by omega : 3 ≤ (X.filter (fun z : ℝ² => α * z 0 + β * z 1 + γ = 0)).card)
  obtain ⟨z₁, z₂, z₃, h12, h13, h23, hSeq⟩ := card_eq_three.mp hS3
  have hz₁ := mem_filter.mp (hSX (by rw [hSeq]; simp : z₁ ∈ S))
  have hz₂ := mem_filter.mp (hSX (by rw [hSeq]; simp : z₂ ∈ S))
  have hz₃ := mem_filter.mp (hSX (by rw [hSeq]; simp : z₃ ∈ S))
  apply hNT hz₁.1 hz₂.1 hz₃.1 h12 h23 h13
  rw [collinear_iff_exists_forall_eq_smul_vadd]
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
  · exact ⟨0, by simp⟩
  · exact ⟨1, by simp⟩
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

/- ## Orthocentric 4-sets -/

/-- Segment xy is perpendicular to segment bc. -/
def Perp (x y b c : ℝ²) : Prop := (x 0 - y 0) * (b 0 - c 0) + (x 1 - y 1) * (b 1 - c 1) = 0

/-- Orthocentric 4-set: exactly the negation of the first clause of prover 22's NonDeg. -/
def IsOrth (Q : Finset ℝ²) : Prop :=
  ∃ x ∈ Q, ∃ y ∈ Q, ∃ b ∈ Q, ∃ c ∈ Q, x ≠ y ∧ x ≠ b ∧ x ≠ c ∧ y ≠ b ∧ y ≠ c ∧ b ≠ c ∧
    Perp x y b c ∧ Perp x c y b

/-- In an orthocentric 4-set every pair is perpendicular to the complementary pair. -/
theorem isOrth_perp {Q : Finset ℝ²} (hQ : Q.card = 4) (ho : IsOrth Q)
    {p q r s : ℝ²} (hp : p ∈ Q) (hq : q ∈ Q) (hr : r ∈ Q) (hs : s ∈ Q)
    (hpq : p ≠ q) (hpr : p ≠ r) (hps : p ≠ s) (hqr : q ≠ r) (hqs : q ≠ s) (hrs : r ≠ s) :
    Perp p q r s := by
  obtain ⟨x, hx, y, hy, b, hb, c, hc, hxy, hxb, hxc, hyb, hyc, hbc, h1, h2⟩ := ho
  have h3 : Perp x b y c := by unfold Perp at *; linear_combination h1 + h2
  have hsub : ({x, y, b, c} : Finset ℝ²) ⊆ Q := by
    intro z hz; simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> assumption
  have hcard : ({x, y, b, c} : Finset ℝ²).card = 4 := by
    rw [card_insert_of_notMem, card_insert_of_notMem, card_pair hbc]
    · simp [hyb, hyc]
    · simp [hxy, hxb, hxc]
  have heq : ({x, y, b, c} : Finset ℝ²) = Q := eq_of_subset_of_card_le hsub (by omega)
  have hm : ∀ z ∈ Q, z = x ∨ z = y ∨ z = b ∨ z = c := by
    intro z hz; rw [← heq] at hz; simpa using hz
  unfold Perp at *
  rcases hm p hp with rfl | rfl | rfl | rfl <;> rcases hm q hq with rfl | rfl | rfl | rfl <;>
    rcases hm r hr with rfl | rfl | rfl | rfl <;> rcases hm s hs with rfl | rfl | rfl | rfl <;>
    first
    | exact absurd rfl hpq | exact absurd rfl hpr | exact absurd rfl hps
    | exact absurd rfl hqr | exact absurd rfl hqs | exact absurd rfl hrs
    | linear_combination h1 | linear_combination -h1 | linear_combination h2
    | linear_combination -h2 | linear_combination h3 | linear_combination -h3

/-- Three points on a line perpendicular to a nonzero direction are excluded. -/
lemma perp_partner_unique {X : Finset ℝ²} (hX : NoThreeOnLine X) {a a' p d₁ d₂ : ℝ²}
    (haa : a ≠ a') (hp : p ∈ X) (h1 : d₁ ∈ X) (h2 : d₂ ∈ X) (hp1 : p ≠ d₁) (hp2 : p ≠ d₂)
    (h12 : d₁ ≠ d₂) (e1 : Perp a a' p d₁) (e2 : Perp a a' p d₂) : False := by
  have hnz := ne_sq_sum_ne_zero haa
  have hle := hX (a 0 - a' 0) (a 1 - a' 1) (-((a 0 - a' 0) * p 0 + (a 1 - a' 1) * p 1)) hnz
  have hsub : ({p, d₁, d₂} : Finset ℝ²) ⊆
      X.filter (fun z : ℝ² => (a 0 - a' 0) * z 0 + (a 1 - a' 1) * z 1 +
        -((a 0 - a' 0) * p 0 + (a 1 - a' 1) * p 1) = 0) := by
    intro z hz
    simp only [mem_insert, mem_singleton] at hz
    unfold Perp at e1 e2
    rcases hz with rfl | rfl | rfl
    · exact mem_filter.mpr ⟨hp, by ring⟩
    · exact mem_filter.mpr ⟨h1, by linear_combination -e1⟩
    · exact mem_filter.mpr ⟨h2, by linear_combination -e2⟩
  have h3 : ({p, d₁, d₂} : Finset ℝ²).card = 3 := by
    rw [card_insert_of_notMem, card_pair h12]; simp [hp1, hp2]
  have := card_le_card hsub
  omega

/-- The orthocentric 4-subsets of X. -/
noncomputable def orthSets (X : Finset ℝ²) : Finset (Finset ℝ²) := by
  classical exact (X.powersetCard 4).filter IsOrth

lemma mem_orthSets {X Q : Finset ℝ²} : Q ∈ orthSets X ↔ Q ⊆ X ∧ Q.card = 4 ∧ IsOrth Q := by
  classical
  unfold orthSets; simp [mem_powersetCard, and_assoc]

/-- **Pair fibre.** In a set with no three collinear points, a pair {a,a'} of X lies in at most
⌊(|X|-2)/2⌋ orthocentric 4-subsets: their complements are disjoint pairs. -/
theorem orth_pair_fibre {X : Finset ℝ²} (hX : NoThreeOnLine X) {a a' : ℝ²} (haa : a ≠ a')
    (ha : a ∈ X) (ha' : a' ∈ X) :
    2 * ((orthSets X).filter (fun Q => ({a, a'} : Finset ℝ²) ⊆ Q)).card + 2 ≤ X.card := by
  classical
  set F := (orthSets X).filter (fun Q => ({a, a'} : Finset ℝ²) ⊆ Q) with hF
  set B : Finset ℝ² := {a, a'} with hB
  have hBc : B.card = 2 := card_pair haa
  have hBX : B ⊆ X := by
    intro z hz; rw [hB] at hz; simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl <;> assumption
  have hmemF : ∀ Q ∈ F, Q ⊆ X ∧ Q.card = 4 ∧ IsOrth Q ∧ B ⊆ Q := by
    intro Q hQ
    rw [hF, mem_filter, mem_orthSets] at hQ
    exact ⟨hQ.1.1, hQ.1.2.1, hQ.1.2.2, hQ.2⟩
  have hcomp : ∀ Q ∈ F, (Q \ B).card = 2 := by
    intro Q hQ; obtain ⟨-, h4, -, hBQ⟩ := hmemF Q hQ
    rw [card_sdiff_of_subset hBQ, h4, hBc]
  have hrecon : ∀ Q ∈ F, B ∪ (Q \ B) = Q := by
    intro Q hQ; exact union_sdiff_of_subset (hmemF Q hQ).2.2.2
  have hpd : ∀ (Q : Finset ℝ²) (p d : ℝ²), Q.card = 4 → IsOrth Q → B ⊆ Q → Q \ B = {p, d} →
      d ≠ p → Q ⊆ X → Perp a a' p d ∧ d ∈ X := by
    intro Q p d h4 ho hBQ hQd hdp hQX
    have hpQ : p ∈ Q \ B := by rw [hQd]; simp
    have hdQ : d ∈ Q \ B := by rw [hQd]; simp
    rw [mem_sdiff] at hpQ hdQ
    have haQ : a ∈ Q := hBQ (by simp [hB])
    have ha'Q : a' ∈ Q := hBQ (by simp [hB])
    have hpa : p ≠ a := fun h => hpQ.2 (by rw [h, hB]; simp)
    have hpa' : p ≠ a' := fun h => hpQ.2 (by rw [h, hB]; simp)
    have hda : d ≠ a := fun h => hdQ.2 (by rw [h, hB]; simp)
    have hda' : d ≠ a' := fun h => hdQ.2 (by rw [h, hB]; simp)
    exact ⟨isOrth_perp h4 ho haQ ha'Q hpQ.1 hdQ.1 haa (Ne.symm hpa) (Ne.symm hda)
      (Ne.symm hpa') (Ne.symm hda') hdp.symm, hQX hdQ.1⟩
  have hdisj : (F : Set (Finset ℝ²)).PairwiseDisjoint (fun Q => Q \ B) := by
    intro Q₁ hQ₁ Q₂ hQ₂ hne
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    obtain ⟨hX1, h41, ho1, hB1⟩ := hmemF Q₁ hQ₁
    obtain ⟨hX2, h42, ho2, hB2⟩ := hmemF Q₂ hQ₂
    obtain ⟨d₁, hd1p, hd1⟩ : ∃ d, d ≠ p ∧ Q₁ \ B = {p, d} := by
      obtain ⟨u, v, huv, huv'⟩ := card_eq_two.mp (hcomp Q₁ hQ₁)
      rw [huv'] at hp1; simp only [mem_insert, mem_singleton] at hp1
      rcases hp1 with rfl | rfl
      · exact ⟨v, huv.symm, huv'⟩
      · exact ⟨u, huv, by rw [huv', pair_comm]⟩
    obtain ⟨d₂, hd2p, hd2⟩ : ∃ d, d ≠ p ∧ Q₂ \ B = {p, d} := by
      obtain ⟨u, v, huv, huv'⟩ := card_eq_two.mp (hcomp Q₂ hQ₂)
      rw [huv'] at hp2; simp only [mem_insert, mem_singleton] at hp2
      rcases hp2 with rfl | rfl
      · exact ⟨v, huv.symm, huv'⟩
      · exact ⟨u, huv, by rw [huv', pair_comm]⟩
    by_cases hdd : d₁ = d₂
    · apply hne
      rw [← hrecon Q₁ hQ₁, ← hrecon Q₂ hQ₂, hd1, hd2, hdd]
    · have hpX : p ∈ X := hX1 (mem_sdiff.mp hp1).1
      obtain ⟨e1, hd1X⟩ := hpd Q₁ p d₁ h41 ho1 hB1 hd1 hd1p hX1
      obtain ⟨e2, hd2X⟩ := hpd Q₂ p d₂ h42 ho2 hB2 hd2 hd2p hX2
      exact perp_partner_unique hX haa hpX hd1X hd2X hd1p.symm hd2p.symm hdd e1 e2
  have hcard := card_biUnion hdisj
  have hsub : F.biUnion (fun Q => Q \ B) ⊆ X \ B := by
    intro z hz
    obtain ⟨Q, hQ, hzQ⟩ := mem_biUnion.mp hz
    rw [mem_sdiff] at hzQ ⊢
    exact ⟨(hmemF Q hQ).1 hzQ.1, hzQ.2⟩
  have hsum : ∑ u ∈ F, (u \ B).card = 2 * F.card := by
    rw [sum_congr rfl hcomp, sum_const, smul_eq_mul, mul_comm]
  have h1 := card_le_card hsub
  rw [card_sdiff_of_subset hBX, hBc] at h1
  have hXB : 2 ≤ X.card := by have := card_le_card hBX; omega
  omega

/-- Double counting: 6·#orth = ∑ over pairs B of #{orthocentric Q ⊇ B}. -/
theorem six_mul_orth (X : Finset ℝ²) :
    6 * (orthSets X).card = ∑ B ∈ X.powersetCard 2,
      ((orthSets X).filter (fun Q => B ⊆ Q)).card := by
  classical
  have key : ∀ Q ∈ orthSets X, ((X.powersetCard 2).filter (fun B => B ⊆ Q)).card = 6 := by
    intro Q hQ
    obtain ⟨hQX, h4, -⟩ := mem_orthSets.mp hQ
    have : (X.powersetCard 2).filter (fun B => B ⊆ Q) = Q.powersetCard 2 := by
      ext B; simp only [mem_filter, mem_powersetCard]
      constructor
      · rintro ⟨⟨-, h2⟩, hBQ⟩; exact ⟨hBQ, h2⟩
      · rintro ⟨hBQ, h2⟩; exact ⟨⟨hBQ.trans hQX, h2⟩, hBQ⟩
    rw [this, card_powersetCard, h4]; decide
  calc 6 * (orthSets X).card
        = ∑ Q ∈ orthSets X, ((X.powersetCard 2).filter (fun B => B ⊆ Q)).card := by
        rw [sum_congr rfl key, sum_const, smul_eq_mul, mul_comm]
    _ = ∑ Q ∈ orthSets X, ∑ B ∈ X.powersetCard 2, if B ⊆ Q then 1 else 0 := by
        simp only [card_filter]
    _ = ∑ B ∈ X.powersetCard 2, ∑ Q ∈ orthSets X, if B ⊆ Q then 1 else 0 := sum_comm
    _ = _ := by simp only [card_filter]

/-- **Orthocentric bound.** 37 points with no three collinear span at most 1887 orthocentric
4-sets (6·#orth ≤ 666·17). -/
theorem orth_card_le {X : Finset ℝ²} (hX : NoThreeOnLine X) (h37 : X.card = 37) :
    (orthSets X).card ≤ 1887 := by
  classical
  have hfib : ∀ B ∈ X.powersetCard 2, ((orthSets X).filter (fun Q => B ⊆ Q)).card ≤ 17 := by
    intro B hB
    obtain ⟨hBX, h2⟩ := mem_powersetCard.mp hB
    obtain ⟨a, a', haa, rfl⟩ := card_eq_two.mp h2
    have := orth_pair_fibre hX haa (hBX (by simp)) (hBX (by simp))
    omega
  have hsum := sum_le_sum hfib
  rw [← six_mul_orth, sum_const, card_powersetCard, h37] at hsum
  have : Nat.choose 37 2 = 666 := by decide
  rw [this, smul_eq_mul] at hsum
  omega

theorem orth_card_le_of_gp {X : Finset ℝ²} (gp : InGeneralPosition (X : Set ℝ²))
    (h37 : X.card = 37) : (orthSets X).card ≤ 1887 :=
  orth_card_le (noThreeOnLine_of_nonTrilinear gp.1) h37

end OMA.Erdos827P27

#print axioms OMA.Erdos827P27.isOrth_perp
#print axioms OMA.Erdos827P27.orth_pair_fibre
#print axioms OMA.Erdos827P27.orth_card_le_of_gp


/- ## Parallelograms: two point reflections -/

namespace OMA.Erdos827P27
open Finset EuclideanGeometry

/-- No three-term progression: y + z = x + x forces y = z (x is never the midpoint of two
distinct points of X). -/
def NoAP3 (X : Finset ℝ²) : Prop := ∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ X, y + z = x + x → y = z

theorem noAP3_of_noThreeOnLine {X : Finset ℝ²} (hX : NoThreeOnLine X) : NoAP3 X := by
  intro x hx y hy z hz h
  by_contra hyz
  have h0 : y 0 + z 0 = x 0 + x 0 := by
    have := congrArg (fun v : ℝ² => v 0) h; simpa using this
  have h1 : y 1 + z 1 = x 1 + x 1 := by
    have := congrArg (fun v : ℝ² => v 1) h; simpa using this
  have hyx : y ≠ x := by
    rintro rfl; apply hyz; apply ext2 <;> linarith
  have hzx : z ≠ x := by
    rintro rfl; apply hyz; apply ext2 <;> linarith
  have hnz : (-(y 1 - x 1)) ^ 2 + (y 0 - x 0) ^ 2 ≠ 0 := by
    have := ne_sq_sum_ne_zero hyx
    intro h'; apply this; nlinarith
  have hle := hX (-(y 1 - x 1)) (y 0 - x 0) (-((-(y 1 - x 1)) * x 0 + (y 0 - x 0) * x 1)) hnz
  have hsub : ({x, y, z} : Finset ℝ²) ⊆ X.filter (fun w : ℝ² => (-(y 1 - x 1)) * w 0 +
      (y 0 - x 0) * w 1 + -((-(y 1 - x 1)) * x 0 + (y 0 - x 0) * x 1) = 0) := by
    intro w hw
    simp only [mem_insert, mem_singleton] at hw
    rcases hw with rfl | rfl | rfl
    · exact mem_filter.mpr ⟨hx, by ring⟩
    · exact mem_filter.mpr ⟨hy, by ring⟩
    · refine mem_filter.mpr ⟨hz, ?_⟩
      have e0 : w 0 = x 0 + x 0 - y 0 := by linarith
      have e1 : w 1 = x 1 + x 1 - y 1 := by linarith
      rw [e0, e1]; ring
  have h3 : ({x, y, z} : Finset ℝ²).card = 3 := by
    rw [card_insert_of_notMem, card_pair hyz]; simp [hyx.symm, hzx.symm]
  have := card_le_card hsub
  omega

/-- **Two centres.** Let X have no three-term progression and s ≠ t. With
A s = {x ∈ X : s - x ∈ X} (the points paired by the reflection about s/2),
2(|A s| + |A t|) ≤ 3|X|. -/
theorem two_centres {X : Finset ℝ²} (hX : NoAP3 X) {s t : ℝ²} (hst : s ≠ t) :
    2 * ((X.filter (fun x => s - x ∈ X)).card + (X.filter (fun x => t - x ∈ X)).card)
      ≤ 3 * X.card := by
  classical
  set As := X.filter (fun x => s - x ∈ X) with hAs
  set At := X.filter (fun x => t - x ∈ X) with hAt
  set D2 := As ∩ At with hD2
  set D1 := (As ∪ At) \ D2 with hD1
  have mAs : ∀ x, x ∈ As ↔ x ∈ X ∧ s - x ∈ X := fun x => by rw [hAs, mem_filter]
  have mAt : ∀ x, x ∈ At ↔ x ∈ X ∧ t - x ∈ X := fun x => by rw [hAt, mem_filter]
  have key : ∀ x ∈ D2, s - x ∈ D1 ∨ t - x ∈ D1 := by
    intro x hx
    rw [hD2, mem_inter, mAs, mAt] at hx
    obtain ⟨⟨hxX, hsx⟩, -, htx⟩ := hx
    by_contra hno
    push Not at hno
    obtain ⟨n1, n2⟩ := hno
    have hsA : s - x ∈ As := (mAs _).mpr ⟨hsx, by rw [sub_sub_cancel]; exact hxX⟩
    have htA : t - x ∈ At := (mAt _).mpr ⟨htx, by rw [sub_sub_cancel]; exact hxX⟩
    have hs2 : s - x ∈ D2 := by
      by_contra h; exact n1 (mem_sdiff.mpr ⟨mem_union_left _ hsA, h⟩)
    have ht2 : t - x ∈ D2 := by
      by_contra h; exact n2 (mem_sdiff.mpr ⟨mem_union_right _ htA, h⟩)
    rw [hD2, mem_inter, mAs, mAt] at hs2 ht2
    have e := hX x hxX (t - (s - x)) hs2.2.2 (s - (t - x)) ht2.1.2 (by abel)
    have : t - (s - x) - (s - (t - x)) = (2 : ℝ) • (t - s) := by rw [two_smul]; abel
    rw [e, sub_self] at this
    rcases smul_eq_zero.mp this.symm with h | h
    · norm_num at h
    · exact hst (sub_eq_zero.mp h).symm
  have hinj : D2.card ≤ D1.card := by
    apply card_le_card_of_injOn (fun x => if s - x ∈ D1 then s - x else t - x)
    · intro x hx
      have hx' : x ∈ D2 := hx
      simp only [Finset.mem_coe]
      split_ifs with h
      · exact h
      · exact (key x hx').resolve_left h
    · intro x₁ hx₁ x₂ hx₂ heq
      have hx₁' : x₁ ∈ D2 := hx₁
      have hx₂' : x₂ ∈ D2 := hx₂
      have bad : ∀ w y₁ y₂, w ∈ D1 → w = s - y₁ → w = t - y₂ → y₁ ∈ X → y₂ ∈ X → False := by
        intro w y₁ y₂ hw e1 e2 hy1 hy2
        rw [hD1, mem_sdiff] at hw
        apply hw.2
        have hwX : w ∈ X := by
          rcases mem_union.mp hw.1 with h | h
          · exact ((mAs w).mp h).1
          · exact ((mAt w).mp h).1
        rw [hD2, mem_inter, mAs, mAt]
        refine ⟨⟨hwX, ?_⟩, hwX, ?_⟩
        · rw [e1, sub_sub_cancel]; exact hy1
        · rw [e2, sub_sub_cancel]; exact hy2
      have X1 : x₁ ∈ X := ((mAs x₁).mp (mem_inter.mp hx₁').1).1
      have X2 : x₂ ∈ X := ((mAs x₂).mp (mem_inter.mp hx₂').1).1
      simp only at heq
      split_ifs at heq with h1 h2 h2
      · exact sub_right_injective heq
      · exact (bad _ x₁ x₂ h1 rfl heq X1 X2).elim
      · exact (bad _ x₂ x₁ h2 rfl heq.symm X2 X1).elim
      · exact sub_right_injective heq
  have hu := card_union_add_card_inter As At
  have e2 : D2.card = (As ∩ At).card := rfl
  have hd1 : D1.card + D2.card = (As ∪ At).card := by
    have e1 : D1.card = (As ∪ At).card - (As ∩ At).card := card_sdiff_of_subset inter_subset_union
    have := card_le_card (inter_subset_union : As ∩ At ⊆ As ∪ At)
    omega
  have hX' : (As ∪ At).card ≤ X.card :=
    card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
  omega

/-- For 37 points in general position: two distinct centres carry at most 55 paired points in
total (m_s + m_t ≤ 27 pairs), so at most one centre has ≥ 14 pairs. -/
theorem two_centres_37 {X : Finset ℝ²} (gp : InGeneralPosition (X : Set ℝ²)) (h37 : X.card = 37)
    {s t : ℝ²} (hst : s ≠ t) :
    (X.filter (fun x => s - x ∈ X)).card + (X.filter (fun x => t - x ∈ X)).card ≤ 55 := by
  have := two_centres (noAP3_of_noThreeOnLine (noThreeOnLine_of_nonTrilinear gp.1)) hst
  omega

end OMA.Erdos827P27

#print axioms OMA.Erdos827P27.noAP3_of_noThreeOnLine
#print axioms OMA.Erdos827P27.two_centres
#print axioms OMA.Erdos827P27.two_centres_37


/- ## Parallelograms via difference vectors -/

namespace OMA.Erdos827P27
open Finset EuclideanGeometry

/-- Translation matching: if X has no three-term progression and v ≠ 0, the points b of X with
b + v ∈ X number at most |X|/2 (R and R + v are disjoint subsets of X). -/
theorem translate_matching {X : Finset ℝ²} (hX : NoAP3 X) {v : ℝ²} (hv : v ≠ 0) :
    2 * (X.filter (fun b => b + v ∈ X)).card ≤ X.card := by
  classical
  set R := X.filter (fun b => b + v ∈ X) with hR
  have hinj : Function.Injective (fun b : ℝ² => b + v) := add_left_injective v
  have himg : (R.image (fun b => b + v)).card = R.card := card_image_of_injective _ hinj
  have hdisj : Disjoint R (R.image (fun b => b + v)) := by
    rw [disjoint_left]
    intro y hy hy'
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hy'
    rw [hR, mem_filter] at hb hy
    have e := hX (b + v) hb.2 b hb.1 (b + v + v) hy.2 (by abel)
    have : v + v = 0 := by
      have := congrArg (fun z => z - b) e
      simp only [add_sub_cancel_left, sub_self] at this
      rw [add_assoc] at this
      simpa [add_sub_cancel_left] using this.symm
    have h2 : (2 : ℝ) • v = 0 := by rw [two_smul]; exact this
    rcases smul_eq_zero.mp h2 with h | h
    · norm_num at h
    · exact hv h
  have hsub : R ∪ R.image (fun b => b + v) ⊆ X := by
    apply union_subset (filter_subset _ _)
    intro y hy
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hy
    exact (mem_filter.mp hb).2
  have := card_le_card hsub
  rw [card_union_of_disjoint hdisj, himg] at this
  omega

/-- Ordered nontrivial solutions of a + b = c + d in X (a ≠ c, a ≠ d). Each parallelogram of X
gives exactly 8 of them, and in a set without three-term progressions every solution is a
parallelogram. -/
noncomputable def quads (X : Finset ℝ²) : Finset ((ℝ² × ℝ²) × (ℝ² × ℝ²)) := by
  classical exact (((X ×ˢ X) ×ˢ (X ×ˢ X)).filter (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2 ∧ q.1.1 ≠ q.2.1 ∧ q.1.1 ≠ q.2.2))

/-- **Parallelogram bound.** Without three-term progressions,
#quads ≤ |X|(|X|-1)·(⌊|X|/2⌋ - 1); for |X| = 37 this is 22644, i.e. at most 2830 parallelograms. -/
theorem quads_card_le {X : Finset ℝ²} (hX : NoAP3 X) :
    (quads X).card ≤ (X.card / 2 - 1) * (X.card * X.card - X.card) := by
  classical
  have hmem : ∀ q, q ∈ quads X ↔ (q.1.1 ∈ X ∧ q.1.2 ∈ X) ∧ (q.2.1 ∈ X ∧ q.2.2 ∈ X) ∧
      q.1.1 + q.1.2 = q.2.1 + q.2.2 ∧ q.1.1 ≠ q.2.1 ∧ q.1.1 ≠ q.2.2 := by
    intro q; unfold quads; simp [and_assoc]
  let f : (ℝ² × ℝ²) × (ℝ² × ℝ²) → ℝ² × ℝ² := fun q => (q.1.1, q.2.1)
  have himg : (quads X).image f ⊆ X.offDiag := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := mem_image.mp hp
    obtain ⟨⟨h1, -⟩, ⟨h3, -⟩, -, hne, -⟩ := (hmem q).mp hq
    exact mem_offDiag.mpr ⟨h1, h3, hne⟩
  have hfib : ∀ p ∈ (quads X).image f, ((quads X).filter (fun q => f q = p)).card ≤
      X.card / 2 - 1 := by
    intro p hp
    obtain ⟨a, c⟩ := p
    have hac := mem_offDiag.mp (himg hp)
    obtain ⟨haX, hcX, hne⟩ := hac
    have hv : a - c ≠ 0 := sub_ne_zero.mpr hne
    set R := X.filter (fun b => b + (a - c) ∈ X) with hR
    have hcR : c ∈ R := by rw [hR, mem_filter]; refine ⟨hcX, ?_⟩; simpa using haX
    have hRb := translate_matching hX hv
    have hRc : R.card = (X.filter (fun b => b + (a - c) ∈ X)).card := rfl
    have hmaps : ∀ q ∈ (quads X).filter (fun q => f q = (a, c)), q.1.2 ∈ R.erase c := by
      intro q hq
      rw [mem_filter] at hq
      obtain ⟨hq, hfq⟩ := hq
      obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, hs, hn1, hn2⟩ := (hmem q).mp hq
      simp only [f, Prod.mk.injEq] at hfq
      obtain ⟨rfl, rfl⟩ := hfq
      have hd : q.1.2 + (q.1.1 - q.2.1) = q.2.2 := by
        have e : q.1.2 + (q.1.1 - q.2.1) = q.1.1 + q.1.2 - q.2.1 := by abel
        rw [e, hs]; abel
      refine mem_erase.mpr ⟨?_, ?_⟩
      · intro hb
        apply hn2
        rw [hb, add_comm] at hs
        exact add_left_cancel hs
      · rw [hR, mem_filter]; exact ⟨h2, by rw [hd]; exact h4⟩
    have hinj : Set.InjOn (fun q : (ℝ² × ℝ²) × (ℝ² × ℝ²) => q.1.2)
        ((quads X).filter (fun q => f q = (a, c)) : Set _) := by
      intro q hq q' hq' he
      simp only [coe_filter, Set.mem_ofPred_eq] at hq hq'
      obtain ⟨hq, hfq⟩ := hq
      obtain ⟨hq', hfq'⟩ := hq'
      obtain ⟨-, -, hs, -, -⟩ := (hmem q).mp hq
      obtain ⟨-, -, hs', -, -⟩ := (hmem q').mp hq'
      simp only [f, Prod.mk.injEq] at hfq hfq'
      simp only at he
      have e1 : q.1.1 = q'.1.1 := by rw [hfq.1, hfq'.1]
      have e3 : q.2.1 = q'.2.1 := by rw [hfq.2, hfq'.2]
      have e4 : q.2.2 = q'.2.2 := by
        have : q.2.1 + q.2.2 = q.2.1 + q'.2.2 := by rw [← hs, e1, he, hs', e3]
        exact add_left_cancel this
      obtain ⟨⟨x1, x2⟩, ⟨x3, x4⟩⟩ := q
      obtain ⟨⟨y1, y2⟩, ⟨y3, y4⟩⟩ := q'
      simp only at e1 e3 e4 he
      rw [e1, e3, e4, he]
    have := card_le_card_of_injOn (fun q : (ℝ² × ℝ²) × (ℝ² × ℝ²) => q.1.2) hmaps hinj
    rw [card_erase_of_mem hcR] at this
    omega
  have h1 := card_le_mul_card_image (quads X) (X.card / 2 - 1) hfib
  have h2 := card_le_card himg
  rw [offDiag_card] at h2
  calc (quads X).card ≤ (X.card / 2 - 1) * ((quads X).image f).card := h1
    _ ≤ (X.card / 2 - 1) * (X.card * X.card - X.card) := Nat.mul_le_mul_left _ h2

theorem quads_card_le_37 {X : Finset ℝ²} (gp : InGeneralPosition (X : Set ℝ²)) (h37 : X.card = 37) :
    (quads X).card ≤ 22644 := by
  have := quads_card_le (noAP3_of_noThreeOnLine (noThreeOnLine_of_nonTrilinear gp.1))
  rw [h37] at this
  simpa using this

end OMA.Erdos827P27

#print axioms OMA.Erdos827P27.translate_matching
#print axioms OMA.Erdos827P27.quads_card_le
#print axioms OMA.Erdos827P27.quads_card_le_37


/- ## Orthocentric 4-sets and rectangular conics -/

namespace OMA.Erdos827P27
open Finset EuclideanGeometry

/-- Rectangular conic (same normal form as prover 14's rconic and the leaf's statement). -/
def rc (A B D E F : ℝ) (p : ℝ²) : ℝ :=
  A * (p 0 ^ 2 - p 1 ^ 2) + 2 * B * (p 0 * p 1) + D * p 0 + E * p 1 + F

/-- Twice the signed area of the triangle pqr. -/
def cross3 (p q r : ℝ²) : ℝ := (q 0 - p 0) * (r 1 - p 1) - (q 1 - p 1) * (r 0 - p 0)

lemma cross3_ne_zero {X : Finset ℝ²} (hX : NoThreeOnLine X) {x y b : ℝ²} (hx : x ∈ X)
    (hy : y ∈ X) (hb : b ∈ X) (hxy : x ≠ y) (hxb : x ≠ b) (hyb : y ≠ b) : cross3 x y b ≠ 0 := by
  intro h0
  have hnz : (-(y 1 - x 1)) ^ 2 + (y 0 - x 0) ^ 2 ≠ 0 := by
    have := ne_sq_sum_ne_zero hxy.symm
    intro h'; apply this; nlinarith
  have hle := hX (-(y 1 - x 1)) (y 0 - x 0) (-((-(y 1 - x 1)) * x 0 + (y 0 - x 0) * x 1)) hnz
  have hsub : ({x, y, b} : Finset ℝ²) ⊆ X.filter (fun w : ℝ² => (-(y 1 - x 1)) * w 0 +
      (y 0 - x 0) * w 1 + -((-(y 1 - x 1)) * x 0 + (y 0 - x 0) * x 1) = 0) := by
    intro w hw
    simp only [mem_insert, mem_singleton] at hw
    unfold cross3 at h0
    rcases hw with rfl | rfl | rfl
    · exact mem_filter.mpr ⟨hx, by ring⟩
    · exact mem_filter.mpr ⟨hy, by ring⟩
    · exact mem_filter.mpr ⟨hb, by linear_combination h0⟩
  have h3 : ({x, y, b} : Finset ℝ²).card = 3 := by
    rw [card_insert_of_notMem, card_pair hyb]; simp [hxy, hxb]
  have := card_le_card hsub
  omega

/-- **Orthocentre on every rectangular conic.** If xy ⟂ bc and xc ⟂ yb (c is the orthocentre of
the non-degenerate triangle xyb), every rectangular conic through x, y, b passes through c.
(Explicit polynomial certificate.) -/
theorem orth_rc {x y b c : ℝ²} {A B D E F : ℝ} (h1 : Perp x y b c) (h2 : Perp x c y b)
    (hnc : cross3 x y b ≠ 0) (hx : rc A B D E F x = 0) (hy : rc A B D E F y = 0)
    (hb : rc A B D E F b = 0) : rc A B D E F c = 0 := by
  unfold Perp at h1 h2
  unfold rc at *
  unfold cross3 at hnc
  have key : (A * (c 0 ^ 2 - c 1 ^ 2) + 2 * B * (c 0 * c 1) + D * c 0 + E * c 1 + F) *
      ((y 0 - x 0) * (b 1 - x 1) - (y 1 - x 1) * (b 0 - x 0)) = 0 := by
    linear_combination
      ((y 0 - c 0) * (b 1 - c 1) - (y 1 - c 1) * (b 0 - c 0)) * hx
      + ((c 0 - x 0) * (b 1 - x 1) - (c 1 - x 1) * (b 0 - x 0)) * hy
      + ((y 0 - x 0) * (c 1 - x 1) - (y 1 - x 1) * (c 0 - x 0)) * hb
      + (A * b 0 * c 1 - A * b 0 * x 1 + A * b 1 * c 0 - A * b 1 * x 0 - A * c 0 * y 1
          - A * c 1 * y 0 + A * x 0 * y 1 + A * x 1 * y 0 - 2 * B * b 0 * c 0 + 2 * B * b 0 * x 0
          + 2 * B * c 0 * y 0 - 2 * B * x 0 * y 0) * h1
      + (-A * b 0 * x 1 + A * b 0 * y 1 - A * b 1 * x 0 + A * b 1 * y 0 + A * c 0 * x 1
          - A * c 0 * y 1 + A * c 1 * x 0 - A * c 1 * y 0 + 2 * B * b 0 * x 0 - 2 * B * b 0 * y 0
          - 2 * B * c 0 * x 0 + 2 * B * c 0 * y 0) * h2
  exact (mul_eq_zero.mp key).resolve_right hnc

/-- **Pencil.** In a set with no three collinear points, a rectangular conic through three points
of an orthocentric 4-subset Q passes through all of Q. -/
theorem isOrth_rc_of_three {X Q : Finset ℝ²} (hX : NoThreeOnLine X) (hQX : Q ⊆ X)
    (hQ : Q.card = 4) (ho : IsOrth Q) {A B D E F : ℝ} {p q r : ℝ²} (hp : p ∈ Q) (hq : q ∈ Q)
    (hr : r ∈ Q) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) (e1 : rc A B D E F p = 0)
    (e2 : rc A B D E F q = 0) (e3 : rc A B D E F r = 0) : ∀ s ∈ Q, rc A B D E F s = 0 := by
  intro s hs
  by_cases hsp : s = p
  · rw [hsp]; exact e1
  by_cases hsq : s = q
  · rw [hsq]; exact e2
  by_cases hsr : s = r
  · rw [hsr]; exact e3
  have h1 := isOrth_perp hQ ho hp hq hr hs hpq hpr (Ne.symm hsp) hqr (Ne.symm hsq) (Ne.symm hsr)
  have h2 := isOrth_perp hQ ho hp hs hq hr (Ne.symm hsp) hpq hpr (hsq) (hsr) hqr
  exact orth_rc h1 h2 (cross3_ne_zero hX (hQX hp) (hQX hq) (hQX hr) hpq hpr hqr) e1 e2 e3


end OMA.Erdos827P27

#print axioms OMA.Erdos827P27.orth_rc
#print axioms OMA.Erdos827P27.isOrth_rc_of_three


namespace OMA.Erdos827P27
open Finset EuclideanGeometry

/-- General form of the orthocentric bound: 6·#orth ≤ C(n,2)·⌊(n-2)/2⌋ for any set with no
three collinear points (n = 12, e.g. the points of X on one rectangular conic: ≤ 55). -/
theorem orth_card_le_general {X : Finset ℝ²} (hX : NoThreeOnLine X) :
    6 * (orthSets X).card ≤ X.card.choose 2 * ((X.card - 2) / 2) := by
  classical
  have hfib : ∀ B ∈ X.powersetCard 2, ((orthSets X).filter (fun Q => B ⊆ Q)).card ≤
      (X.card - 2) / 2 := by
    intro B hB
    obtain ⟨hBX, h2⟩ := mem_powersetCard.mp hB
    obtain ⟨a, a', haa, rfl⟩ := card_eq_two.mp h2
    have := orth_pair_fibre hX haa (hBX (by simp)) (hBX (by simp))
    omega
  have hsum := sum_le_sum hfib
  rw [← six_mul_orth, sum_const, card_powersetCard, smul_eq_mul] at hsum
  exact hsum

theorem orth_card_le_12 {X : Finset ℝ²} (hX : NoThreeOnLine X) (h12 : X.card = 12) :
    (orthSets X).card ≤ 55 := by
  have := orth_card_le_general hX
  rw [h12] at this
  have e : Nat.choose 12 2 = 66 := by decide
  rw [e] at this
  omega

end OMA.Erdos827P27

#print axioms OMA.Erdos827P27.orth_card_le_general
#print axioms OMA.Erdos827P27.orth_card_le_12


/-! # Prover 29: orthocentric 4-sets on one rectangular conic, and the conic cap

Namespace OMA.Erdos827P29 (built on prover 27's definitions above).

* rc_exists_through: through three non-collinear points and any fourth point there is a
  rectangular conic (A ≠ 0 ∨ B ≠ 0).
* orth_pair_common_rc: two orthocentric 4-subsets sharing a pair lie on ONE rectangular conic.
* orth_reflect_cdet (polynomial identity): if c is the orthocentre of xyb, all four lie on a
  rectangular conic, and s is the reflection of x in the centre of that conic, then y, b, c, s are
  concyclic (or collinear).
* refl_mem: hence (no four concyclic) the reflection in the conic's centre of a point p of an
  orthocentric Q ⊆ X lying on the conic is either outside X or another point of Q.
* orth_pair_conic_le_seven: under the leaf's conic cap, for any pair {a,a'} and any rectangular
  conic H, at most 7 orthocentric 4-subsets of X contain {a,a'} and lie on H.
-/

namespace OMA.Erdos827P29
open Finset EuclideanGeometry OMA.Erdos827P27

/-- The leaf's "no rich rectangular conic" hypothesis (verbatim from R1.H2). -/
def ConicCap (X : Finset ℝ²) : Prop :=
  ∀ (A B D E F : ℝ), (A ≠ 0 ∨ B ≠ 0) → ∀ Z ⊆ X,
    (∀ p ∈ Z, A * (p 0 ^ 2 - p 1 ^ 2) + 2 * B * (p 0 * p 1) + D * p 0 + E * p 1 + F = 0) →
    (∀ p ∈ Z, ∀ q ∈ Z, p ≠ q →
      (A ^ 2 + B ^ 2) * (p 0 + q 0) + (A * D + B * E) ≠ 0 ∨
      (A ^ 2 + B ^ 2) * (p 1 + q 1) - (A * E - B * D) ≠ 0) →
    Z.card ≤ 12

/-- q is the reflection of p in the centre of the conic rc A B D E F (cleared form). -/
def IsRefl (A B D E F : ℝ) (p q : ℝ²) : Prop :=
  (A ^ 2 + B ^ 2) * (p 0 + q 0) + (A * D + B * E) = 0 ∧
  (A ^ 2 + B ^ 2) * (p 1 + q 1) - (A * E - B * D) = 0

/-- Concyclicity determinant of p, q, r, s (zero iff concyclic or collinear). -/
def cdet (p q r s : ℝ²) : ℝ :=
  ((s 0 - p 0) ^ 2 + (s 1 - p 1) ^ 2) * cross3 p q r
  + ((q 0 - p 0) ^ 2 + (q 1 - p 1) ^ 2) * cross3 p r s
  - ((r 0 - p 0) ^ 2 + (r 1 - p 1) ^ 2) * cross3 p q s

lemma dist_coord (x y : ℝ²) : dist x y = Real.sqrt ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]

/-- Explicit circumcentre: if pqr is non-degenerate and cdet p q r s = 0, the four points lie on
one circle. -/
theorem cospherical_of_cdet {p q r s : ℝ²} (hk : cross3 p q r ≠ 0) (h : cdet p q r s = 0) :
    Cospherical (({p, q, r, s} : Finset ℝ²) : Set ℝ²) := by
  set k := cross3 p q r with hkd
  have hk' : k = (q 0 - p 0) * (r 1 - p 1) - (q 1 - p 1) * (r 0 - p 0) := by rw [hkd]; rfl
  set N0 := ((q 0 - p 0) ^ 2 + (q 1 - p 1) ^ 2) * (r 1 - p 1)
    - ((r 0 - p 0) ^ 2 + (r 1 - p 1) ^ 2) * (q 1 - p 1) with hN0
  set N1 := ((r 0 - p 0) ^ 2 + (r 1 - p 1) ^ 2) * (q 0 - p 0)
    - ((q 0 - p 0) ^ 2 + (q 1 - p 1) ^ 2) * (r 0 - p 0) with hN1
  let o : ℝ² := !₂[p 0 + N0 / (2 * k), p 1 + N1 / (2 * k)]
  have e0 : o 0 = p 0 + N0 / (2 * k) := rfl
  have e1 : o 1 = p 1 + N1 / (2 * k) := rfl
  have key : ∀ z : ℝ², ((z 0 - o 0) ^ 2 + (z 1 - o 1) ^ 2) - ((p 0 - o 0) ^ 2 + (p 1 - o 1) ^ 2)
      = (((z 0 - p 0) ^ 2 + (z 1 - p 1) ^ 2) * k - (z 0 - p 0) * N0 - (z 1 - p 1) * N1) / k := by
    intro z; rw [e0, e1]; field_simp; ring
  have hq : ((q 0 - p 0) ^ 2 + (q 1 - p 1) ^ 2) * k - (q 0 - p 0) * N0 - (q 1 - p 1) * N1 = 0 := by
    rw [hk', hN0, hN1]; ring
  have hr : ((r 0 - p 0) ^ 2 + (r 1 - p 1) ^ 2) * k - (r 0 - p 0) * N0 - (r 1 - p 1) * N1 = 0 := by
    rw [hk', hN0, hN1]; ring
  have hs : ((s 0 - p 0) ^ 2 + (s 1 - p 1) ^ 2) * k - (s 0 - p 0) * N0 - (s 1 - p 1) * N1 = 0 := by
    have : ((s 0 - p 0) ^ 2 + (s 1 - p 1) ^ 2) * k - (s 0 - p 0) * N0 - (s 1 - p 1) * N1
        = cdet p q r s := by
      rw [hk', hN0, hN1]; unfold cdet cross3; ring
    rw [this, h]
  refine ⟨o, dist p o, ?_⟩
  intro z hz
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff] at hz
  rw [dist_coord, dist_coord]
  congr 1
  have hz' : ((z 0 - p 0) ^ 2 + (z 1 - p 1) ^ 2) * k - (z 0 - p 0) * N0 - (z 1 - p 1) * N1 = 0 := by
    rcases hz with rfl | rfl | rfl | rfl
    · ring
    · exact hq
    · exact hr
    · exact hs
  have := key z
  rw [hz', zero_div] at this
  linarith

/-- No four concyclic: cdet of four distinct points of X (first three non-collinear) is nonzero. -/
theorem cdet_ne_zero {X : Finset ℝ²} (hC : NoFourConcyclic (X : Set ℝ²)) {p q r s : ℝ²}
    (hp : p ∈ X) (hq : q ∈ X) (hr : r ∈ X) (hs : s ∈ X) (hpq : p ≠ q) (hpr : p ≠ r) (hps : p ≠ s)
    (hqr : q ≠ r) (hqs : q ≠ s) (hrs : r ≠ s) (hk : cross3 p q r ≠ 0) : cdet p q r s ≠ 0 := by
  intro h
  have hsub : ((({p, q, r, s} : Finset ℝ²)) : Set ℝ²) ⊆ (X : Set ℝ²) := by
    intro z hz
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> assumption
  have hcard : ((({p, q, r, s} : Finset ℝ²)) : Set ℝ²).ncard = 4 := by
    rw [Set.ncard_coe_finset, Finset.card_insert_of_notMem (by simp [hpq, hpr, hps]),
      Finset.card_insert_of_notMem (by simp [hqr, hqs]), Finset.card_pair hrs]
  exact hC _ hsub hcard (cospherical_of_cdet hk h)

set_option maxHeartbeats 4000000 in
/-- Core of the reflection identity, with x translated to the origin (so F = 0). -/
theorem orth_reflect_core (y0 y1 b0 b1 c0 c1 s0 s1 A B D E : ℝ) (hAB : A ^ 2 + B ^ 2 ≠ 0)
    (hk : y0 * b1 - y1 * b0 ≠ 0)
    (h1 : (-y0) * (b0 - c0) + (-y1) * (b1 - c1) = 0)
    (h2 : (-c0) * (y0 - b0) + (-c1) * (y1 - b1) = 0)
    (hy : A * (y0 ^ 2 - y1 ^ 2) + 2 * B * (y0 * y1) + D * y0 + E * y1 = 0)
    (hb : A * (b0 ^ 2 - b1 ^ 2) + 2 * B * (b0 * b1) + D * b0 + E * b1 = 0)
    (hs0 : (A ^ 2 + B ^ 2) * s0 + (A * D + B * E) = 0)
    (hs1 : (A ^ 2 + B ^ 2) * s1 - (A * E - B * D) = 0) :
    ((s0 - y0) ^ 2 + (s1 - y1) ^ 2) * ((b0 - y0) * (c1 - y1) - (b1 - y1) * (c0 - y0))
    + ((b0 - y0) ^ 2 + (b1 - y1) ^ 2) * ((c0 - y0) * (s1 - y1) - (c1 - y1) * (s0 - y0))
    - ((c0 - y0) ^ 2 + (c1 - y1) ^ 2) * ((b0 - y0) * (s1 - y1) - (b1 - y1) * (s0 - y0)) = 0 := by
  set k := y0 * b1 - y1 * b0 with hkdef
  have hc0 : c0 = (-(y0 * b0 + y1 * b1) * (y1 - b1)) / k := by
    rw [eq_div_iff hk]; linear_combination (-(y1 - b1)) * h1 + (-y1) * h2
  have hc1 : c1 = ((y0 - b0) * (y0 * b0 + y1 * b1)) / k := by
    rw [eq_div_iff hk]; linear_combination (y0 - b0) * h1 + y0 * h2
  set qy := A * (y0 ^ 2 - y1 ^ 2) + 2 * B * (y0 * y1)
  set qb := A * (b0 ^ 2 - b1 ^ 2) + 2 * B * (b0 * b1)
  have hD : D = (-qy * b1 + qb * y1) / k := by
    rw [eq_div_iff hk]; linear_combination b1 * hy - y1 * hb
  have hE : E = (-qb * y0 + qy * b0) / k := by
    rw [eq_div_iff hk]; linear_combination y0 * hb - b0 * hy
  have hs0' : s0 = -(A * D + B * E) / (A ^ 2 + B ^ 2) := by
    field_simp; linear_combination hs0
  have hs1' : s1 = (A * E - B * D) / (A ^ 2 + B ^ 2) := by
    field_simp; linear_combination hs1
  rw [hs0', hs1', hc0, hc1, hD, hE]
  field_simp
  ring

/-- **Reflection identity.** c the orthocentre of xyb (xy ⟂ bc, xc ⟂ yb), x, y, b on a
rectangular conic, s the reflection of x in the conic's centre: then cdet y b c s = 0. -/
theorem orth_reflect_cdet {x y b c s : ℝ²} {A B D E F : ℝ} (hAB : A ^ 2 + B ^ 2 ≠ 0)
    (hk : cross3 x y b ≠ 0) (h1 : Perp x y b c) (h2 : Perp x c y b)
    (hx : rc A B D E F x = 0) (hy : rc A B D E F y = 0) (hb : rc A B D E F b = 0)
    (hs0 : (A ^ 2 + B ^ 2) * (x 0 + s 0) + (A * D + B * E) = 0)
    (hs1 : (A ^ 2 + B ^ 2) * (x 1 + s 1) - (A * E - B * D) = 0) :
    cdet y b c s = 0 := by
  unfold Perp at h1 h2
  unfold rc at hx hy hb
  unfold cross3 at hk
  have := orth_reflect_core (y 0 - x 0) (y 1 - x 1) (b 0 - x 0) (b 1 - x 1) (c 0 - x 0)
    (c 1 - x 1) (s 0 - x 0) (s 1 - x 1) A B (D + 2 * A * x 0 + 2 * B * x 1)
    (E - 2 * A * x 1 + 2 * B * x 0) hAB (by intro h; apply hk; linear_combination h)
    (by linear_combination h1) (by linear_combination h2)
    (by linear_combination hy - hx) (by linear_combination hb - hx)
    (by linear_combination hs0) (by linear_combination hs1)
  unfold cdet cross3
  linear_combination this

lemma sq_add_sq_ne_zero_of {A B : ℝ} (h : A ≠ 0 ∨ B ≠ 0) : A ^ 2 + B ^ 2 ≠ 0 := by
  rcases h with h | h
  · have := pow_pos (abs_pos.mpr h) 2; rw [sq_abs] at this; nlinarith [sq_nonneg B]
  · have := pow_pos (abs_pos.mpr h) 2; rw [sq_abs] at this; nlinarith [sq_nonneg A]

/-- **Reflection lemma.** Q ⊆ X orthocentric on a rectangular conic, p ∈ Q, s ∈ X the reflection
of p in the conic's centre: then s ∈ Q and s ≠ p. -/
theorem refl_mem {X Q : Finset ℝ²} (hX : NoThreeOnLine X) (hC : NoFourConcyclic (X : Set ℝ²))
    (hQ : Q ∈ orthSets X) {A B D E F : ℝ} (hAB : A ^ 2 + B ^ 2 ≠ 0)
    (hQc : ∀ z ∈ Q, rc A B D E F z = 0) {p s : ℝ²} (hp : p ∈ Q) (hs : s ∈ X)
    (hr : IsRefl A B D E F p s) : s ∈ Q ∧ s ≠ p := by
  obtain ⟨hQX, h4, ho⟩ := mem_orthSets.mp hQ
  have h3 : (Q.erase p).card = 3 := by rw [card_erase_of_mem hp, h4]
  obtain ⟨y, b, c, hyb, hyc, hbc, hE⟩ := card_eq_three.mp h3
  have hy : y ∈ Q.erase p := by rw [hE]; simp
  have hb : b ∈ Q.erase p := by rw [hE]; simp
  have hc : c ∈ Q.erase p := by rw [hE]; simp
  rw [mem_erase] at hy hb hc
  have e1 := isOrth_perp h4 ho hp hy.2 hb.2 hc.2 (Ne.symm hy.1) (Ne.symm hb.1) (Ne.symm hc.1)
    hyb hyc hbc
  have e2 := isOrth_perp h4 ho hp hc.2 hy.2 hb.2 (Ne.symm hc.1) (Ne.symm hy.1) (Ne.symm hb.1)
    (Ne.symm hyc) (Ne.symm hbc) hyb
  have hk := cross3_ne_zero hX (hQX hp) (hQX hy.2) (hQX hb.2) (Ne.symm hy.1) (Ne.symm hb.1) hyb
  have hcd := orth_reflect_cdet hAB hk e1 e2 (hQc p hp) (hQc y hy.2) (hQc b hb.2) hr.1 hr.2
  have hk' := cross3_ne_zero hX (hQX hy.2) (hQX hb.2) (hQX hc.2) hyb hyc hbc
  by_cases hsQ : s ∈ Q
  · refine ⟨hsQ, ?_⟩
    intro hsp
    rw [hsp] at hcd
    exact cdet_ne_zero hC (hQX hy.2) (hQX hb.2) (hQX hc.2) (hQX hp) hyb hyc hy.1 hbc hb.1 hc.1
      hk' hcd
  · exfalso
    have hsy : y ≠ s := fun h => hsQ (h ▸ hy.2)
    have hsb : b ≠ s := fun h => hsQ (h ▸ hb.2)
    have hsc : c ≠ s := fun h => hsQ (h ▸ hc.2)
    exact cdet_ne_zero hC (hQX hy.2) (hQX hb.2) (hQX hc.2) hs hyb hyc hsy hbc hsb hsc hk' hcd

/-- Solving for the linear part of a conic through three non-collinear points. -/
lemma lin_solve (a b c : ℝ²) (hk : cross3 a b c ≠ 0) (qa qb qc : ℝ) :
    ∃ D E F : ℝ, D * a 0 + E * a 1 + F = -qa ∧ D * b 0 + E * b 1 + F = -qb ∧
      D * c 0 + E * c 1 + F = -qc := by
  set k := cross3 a b c with hkd
  have hk' : k = (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0) := by rw [hkd]; rfl
  set D := (-(qb - qa) * (c 1 - a 1) + (qc - qa) * (b 1 - a 1)) / k
  set E := (-(qc - qa) * (b 0 - a 0) + (qb - qa) * (c 0 - a 0)) / k
  refine ⟨D, E, -qa - D * a 0 - E * a 1, by ring, ?_, ?_⟩
  · have : D * (b 0 - a 0) + E * (b 1 - a 1) = -(qb - qa) := by
      simp only [D, E]; field_simp; rw [hk']; ring
    linear_combination this
  · have : D * (c 0 - a 0) + E * (c 1 - a 1) = -(qc - qa) := by
      simp only [D, E]; field_simp; rw [hk']; ring
    linear_combination this

/-- Through three non-collinear points and any fourth point passes a rectangular conic. -/
theorem rc_exists_through (a b c p : ℝ²) (hk : cross3 a b c ≠ 0) :
    ∃ A B D E F : ℝ, (A ≠ 0 ∨ B ≠ 0) ∧ rc A B D E F a = 0 ∧ rc A B D E F b = 0 ∧
      rc A B D E F c = 0 ∧ rc A B D E F p = 0 := by
  obtain ⟨D1, E1, F1, a1, b1, c1⟩ := lin_solve a b c hk (a 0 ^ 2 - a 1 ^ 2) (b 0 ^ 2 - b 1 ^ 2)
    (c 0 ^ 2 - c 1 ^ 2)
  obtain ⟨D2, E2, F2, a2, b2, c2⟩ := lin_solve a b c hk (2 * (a 0 * a 1)) (2 * (b 0 * b 1))
    (2 * (c 0 * c 1))
  have C1 : ∀ z : ℝ², D1 * z 0 + E1 * z 1 + F1 = -(z 0 ^ 2 - z 1 ^ 2) → rc 1 0 D1 E1 F1 z = 0 := by
    intro z hz; unfold rc; linear_combination hz
  have C2 : ∀ z : ℝ², D2 * z 0 + E2 * z 1 + F2 = -(2 * (z 0 * z 1)) → rc 0 1 D2 E2 F2 z = 0 := by
    intro z hz; unfold rc; linear_combination hz
  have lin : ∀ (l1 l2 : ℝ) (z : ℝ²), rc l1 l2 (l1 * D1 + l2 * D2) (l1 * E1 + l2 * E2)
      (l1 * F1 + l2 * F2) z = l1 * rc 1 0 D1 E1 F1 z + l2 * rc 0 1 D2 E2 F2 z := by
    intro l1 l2 z; unfold rc; ring
  by_cases hp1 : rc 1 0 D1 E1 F1 p = 0
  · exact ⟨1, 0, D1, E1, F1, Or.inl one_ne_zero, C1 a a1, C1 b b1, C1 c c1, hp1⟩
  · refine ⟨rc 0 1 D2 E2 F2 p, -rc 1 0 D1 E1 F1 p,
      rc 0 1 D2 E2 F2 p * D1 + -rc 1 0 D1 E1 F1 p * D2,
      rc 0 1 D2 E2 F2 p * E1 + -rc 1 0 D1 E1 F1 p * E2,
      rc 0 1 D2 E2 F2 p * F1 + -rc 1 0 D1 E1 F1 p * F2, Or.inr (neg_ne_zero.mpr hp1), ?_⟩
    refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [lin]
    · rw [C1 a a1, C2 a a2]; ring
    · rw [C1 b b1, C2 b b2]; ring
    · rw [C1 c c1, C2 c c2]; ring
    · ring

/-- **Two orthocentric 4-sets sharing a pair lie on one rectangular conic.** -/
theorem orth_pair_common_rc {X : Finset ℝ²} (hX : NoThreeOnLine X) {Q₁ Q₂ : Finset ℝ²}
    (h₁ : Q₁ ∈ orthSets X) (h₂ : Q₂ ∈ orthSets X) {a a' : ℝ²} (haa : a ≠ a')
    (ha₁ : a ∈ Q₁) (ha₁' : a' ∈ Q₁) (ha₂ : a ∈ Q₂) (ha₂' : a' ∈ Q₂) :
    ∃ A B D E F : ℝ, (A ≠ 0 ∨ B ≠ 0) ∧ ∀ z ∈ Q₁ ∪ Q₂, rc A B D E F z = 0 := by
  obtain ⟨hX1, h41, ho1⟩ := mem_orthSets.mp h₁
  obtain ⟨hX2, h42, ho2⟩ := mem_orthSets.mp h₂
  have third : ∀ Q : Finset ℝ², Q.card = 4 → a ∈ Q → a' ∈ Q → ∃ c ∈ Q, c ≠ a ∧ c ≠ a' := by
    intro Q h4 ha ha'
    have : ((Q.erase a).erase a').card = 2 := by
      rw [card_erase_of_mem (mem_erase.mpr ⟨Ne.symm haa, ha'⟩), card_erase_of_mem ha, h4]
    obtain ⟨c, hc⟩ := card_pos.mp (by omega : 0 < ((Q.erase a).erase a').card)
    simp only [mem_erase] at hc
    exact ⟨c, hc.2.2, hc.2.1, hc.1⟩
  obtain ⟨c₁, hc₁, hc₁a, hc₁a'⟩ := third Q₁ h41 ha₁ ha₁'
  obtain ⟨c₂, hc₂, hc₂a, hc₂a'⟩ := third Q₂ h42 ha₂ ha₂'
  have hk := cross3_ne_zero hX (hX1 ha₁) (hX1 ha₁') (hX1 hc₁) haa (Ne.symm hc₁a) (Ne.symm hc₁a')
  obtain ⟨A, B, D, E, F, hAB, ea, ea', ec₁, ec₂⟩ := rc_exists_through a a' c₁ c₂ hk
  refine ⟨A, B, D, E, F, hAB, ?_⟩
  intro z hz
  rcases mem_union.mp hz with hz | hz
  · exact isOrth_rc_of_three hX hX1 h41 ho1 ha₁ ha₁' hc₁ haa (Ne.symm hc₁a) (Ne.symm hc₁a')
      ea ea' ec₁ z hz
  · exact isOrth_rc_of_three hX hX2 h42 ho2 ha₂ ha₂' hc₂ haa (Ne.symm hc₂a) (Ne.symm hc₂a')
      ea ea' ec₂ z hz

/-- Two chords p q and r s of directions perpendicular to a ≠ a' with the same midpoint force
p, q, r onto one line. -/
lemma same_mid_collinear {a a' p q r s : ℝ²} (haa : a ≠ a') (e1 : Perp a a' p q)
    (e2 : Perp a a' r s) (m0 : p 0 + q 0 = r 0 + s 0) (m1 : p 1 + q 1 = r 1 + s 1) :
    cross3 p q r = 0 := by
  unfold Perp at e1 e2
  unfold cross3
  have hnz := ne_sq_sum_ne_zero haa
  have h0 : (a 0 - a' 0) * ((q 0 - p 0) * (r 1 - p 1) - (q 1 - p 1) * (r 0 - p 0)) = 0 := by
    linear_combination (-(r 1 - s 1) / 2) * e1 + ((p 1 - q 1) / 2) * e2
      + (-(a 0 - a' 0) * (p 1 - q 1) / 2) * m0 + ((a 0 - a' 0) * (p 0 - q 0) / 2) * m1
  have h1 : (a 1 - a' 1) * ((q 0 - p 0) * (r 1 - p 1) - (q 1 - p 1) * (r 0 - p 0)) = 0 := by
    linear_combination (-(p 0 + q 0 - 2 * r 0) / 2) * e1 + (-(p 0 - q 0) / 2) * e2
      + ((a 0 - a' 0) * (p 0 - q 0) / 2) * m0 + ((a 1 - a' 1) * (p 0 - q 0) / 2) * m1
  have : ((a 0 - a' 0) ^ 2 + (a 1 - a' 1) ^ 2) *
      ((q 0 - p 0) * (r 1 - p 1) - (q 1 - p 1) * (r 0 - p 0)) = 0 := by
    linear_combination (a 0 - a' 0) * h0 + (a 1 - a' 1) * h1
  exact (mul_eq_zero.mp this).resolve_left hnz

/-- **Conic cap ⇒ few orthocentric 4-sets through a pair on one conic.** Under the leaf's
hypotheses (no three collinear, no four concyclic, conic cap), for any pair {a,a'} and any
rectangular conic H, at most 7 orthocentric 4-subsets of X contain {a,a'} and lie on H.
(The complements Q \ {a,a'} are disjoint pairs; by refl_mem a point of the union U whose mirror
image in the centre of H lies in U has its mirror image as its own partner, and two such pairs
would be parallel chords with a common midpoint, i.e. collinear. So U minus at most 2 points is
symmetric-free, and the cap gives 2·#Q - 2 ≤ 12.) -/
theorem orth_pair_conic_le_seven {X : Finset ℝ²} (hX : NoThreeOnLine X)
    (hC : NoFourConcyclic (X : Set ℝ²)) (hcap : ConicCap X) {a a' : ℝ²} (haa : a ≠ a')
    {A B D E F : ℝ} (hAB : A ≠ 0 ∨ B ≠ 0) :
    ((orthSets X).filter (fun Q => ({a, a'} : Finset ℝ²) ⊆ Q ∧
      ∀ z ∈ Q, rc A B D E F z = 0)).card ≤ 7 := by
  classical
  set S := (orthSets X).filter (fun Q => ({a, a'} : Finset ℝ²) ⊆ Q ∧
      ∀ z ∈ Q, rc A B D E F z = 0) with hS
  set Bp : Finset ℝ² := {a, a'} with hBp
  have hAB2 := sq_add_sq_ne_zero_of hAB
  have hBc : Bp.card = 2 := card_pair haa
  have hmemS : ∀ Q ∈ S, Q ∈ orthSets X ∧ Bp ⊆ Q ∧ ∀ z ∈ Q, rc A B D E F z = 0 := by
    intro Q hQ; rw [hS, mem_filter] at hQ; exact ⟨hQ.1, hQ.2.1, hQ.2.2⟩
  have hmemF : ∀ Q ∈ S, Q ⊆ X ∧ Q.card = 4 ∧ IsOrth Q ∧ Bp ⊆ Q := by
    intro Q hQ
    obtain ⟨h1, h2, -⟩ := hmemS Q hQ
    obtain ⟨a1, a2, a3⟩ := mem_orthSets.mp h1
    exact ⟨a1, a2, a3, h2⟩
  have hcomp : ∀ Q ∈ S, (Q \ Bp).card = 2 := by
    intro Q hQ; obtain ⟨-, h4, -, hBQ⟩ := hmemF Q hQ
    rw [card_sdiff_of_subset hBQ, h4, hBc]
  have hrecon : ∀ Q ∈ S, Bp ∪ (Q \ Bp) = Q := by
    intro Q hQ; exact union_sdiff_of_subset (hmemF Q hQ).2.2.2
  have haQ : ∀ Q ∈ S, a ∈ Q := fun Q hQ => (hmemF Q hQ).2.2.2 (by simp [hBp])
  have ha'Q : ∀ Q ∈ S, a' ∈ Q := fun Q hQ => (hmemF Q hQ).2.2.2 (by simp [hBp])
  have hperp : ∀ Q ∈ S, ∀ p ∈ Q \ Bp, ∀ d ∈ Q \ Bp, d ≠ p → Perp a a' p d := by
    intro Q hQ p hp d hd hdp
    obtain ⟨-, h4, ho, -⟩ := hmemF Q hQ
    rw [mem_sdiff] at hp hd
    have hpa : p ≠ a := fun h => hp.2 (by rw [h, hBp]; simp)
    have hpa' : p ≠ a' := fun h => hp.2 (by rw [h, hBp]; simp)
    have hda : d ≠ a := fun h => hd.2 (by rw [h, hBp]; simp)
    have hda' : d ≠ a' := fun h => hd.2 (by rw [h, hBp]; simp)
    exact isOrth_perp h4 ho (haQ Q hQ) (ha'Q Q hQ) hp.1 hd.1 haa (Ne.symm hpa) (Ne.symm hda)
      (Ne.symm hpa') (Ne.symm hda') hdp.symm
  have hdisj : (S : Set (Finset ℝ²)).PairwiseDisjoint (fun Q => Q \ Bp) := by
    intro Q₁ hQ₁ Q₂ hQ₂ hne
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    obtain ⟨hX1, h41, ho1, hB1⟩ := hmemF Q₁ hQ₁
    obtain ⟨hX2, h42, ho2, hB2⟩ := hmemF Q₂ hQ₂
    obtain ⟨d₁, hd1p, hd1⟩ : ∃ d, d ≠ p ∧ Q₁ \ Bp = {p, d} := by
      obtain ⟨u, v, huv, huv'⟩ := card_eq_two.mp (hcomp Q₁ hQ₁)
      rw [huv'] at hp1; simp only [mem_insert, mem_singleton] at hp1
      rcases hp1 with rfl | rfl
      · exact ⟨v, huv.symm, huv'⟩
      · exact ⟨u, huv, by rw [huv', pair_comm]⟩
    obtain ⟨d₂, hd2p, hd2⟩ : ∃ d, d ≠ p ∧ Q₂ \ Bp = {p, d} := by
      obtain ⟨u, v, huv, huv'⟩ := card_eq_two.mp (hcomp Q₂ hQ₂)
      rw [huv'] at hp2; simp only [mem_insert, mem_singleton] at hp2
      rcases hp2 with rfl | rfl
      · exact ⟨v, huv.symm, huv'⟩
      · exact ⟨u, huv, by rw [huv', pair_comm]⟩
    by_cases hdd : d₁ = d₂
    · apply hne
      rw [← hrecon Q₁ hQ₁, ← hrecon Q₂ hQ₂, hd1, hd2, hdd]
    · have hpX : p ∈ X := hX1 (mem_sdiff.mp hp1).1
      have e1 := hperp Q₁ hQ₁ p hp1 d₁ (by rw [hd1]; simp) hd1p
      have e2 := hperp Q₂ hQ₂ p hp2 d₂ (by rw [hd2]; simp) hd2p
      have hd1X : d₁ ∈ X := hX1 (mem_sdiff.mp (show d₁ ∈ Q₁ \ Bp by rw [hd1]; simp)).1
      have hd2X : d₂ ∈ X := hX2 (mem_sdiff.mp (show d₂ ∈ Q₂ \ Bp by rw [hd2]; simp)).1
      exact perp_partner_unique hX haa hpX hd1X hd2X hd1p.symm hd2p.symm hdd e1 e2
  set U := S.biUnion (fun Q => Q \ Bp) with hU
  have hUcard : U.card = 2 * S.card := by
    rw [hU, card_biUnion hdisj, sum_congr rfl hcomp, sum_const, smul_eq_mul, mul_comm]
  have hUmem : ∀ z ∈ U, ∃ Q ∈ S, z ∈ Q \ Bp := fun z hz => mem_biUnion.mp hz
  have hUX : U ⊆ X := by
    intro z hz; obtain ⟨Q, hQ, hzQ⟩ := hUmem z hz; exact (hmemF Q hQ).1 (mem_sdiff.mp hzQ).1
  have hUc : ∀ z ∈ U, rc A B D E F z = 0 := by
    intro z hz; obtain ⟨Q, hQ, hzQ⟩ := hUmem z hz; exact (hmemS Q hQ).2.2 z (mem_sdiff.mp hzQ).1
  set P : ℝ² → Prop := fun p => ∃ q ∈ U, q ≠ p ∧ IsRefl A B D E F p q with hP
  set Z := U.filter (fun p => ¬ P p) with hZ
  set R := U.filter P with hR
  have hsplit : R.card + Z.card = U.card := card_filter_add_card_filter_not P
  -- the symmetric-free part obeys the cap
  have hZ12 : Z.card ≤ 12 := by
    apply hcap A B D E F hAB Z
    · intro z hz; exact hUX (mem_filter.mp hz).1
    · intro z hz; have := hUc z (mem_filter.mp hz).1; unfold rc at this; exact this
    · intro p hp q hq hpq
      by_contra hcon
      push Not at hcon
      exact (mem_filter.mp hp).2 ⟨q, (mem_filter.mp hq).1, hpq.symm, hcon⟩
  -- a point of R is mirrored onto its own partner
  have hpartner : ∀ p ∈ R, ∀ Q ∈ S, p ∈ Q \ Bp →
      ∃ q ∈ Q \ Bp, q ≠ p ∧ IsRefl A B D E F p q := by
    intro p hp Q hQ hpQ
    obtain ⟨q, hqU, hqp, hr⟩ := (mem_filter.mp hp).2
    have hm := refl_mem hX hC (hmemS Q hQ).1 hAB2 (hmemS Q hQ).2.2 (mem_sdiff.mp hpQ).1
      (hUX hqU) hr
    obtain ⟨Q', -, hqQ'⟩ := hUmem q hqU
    exact ⟨q, mem_sdiff.mpr ⟨hm.1, (mem_sdiff.mp hqQ').2⟩, hqp, hr⟩
  have hR2 : R.card ≤ 2 := by
    rcases R.eq_empty_or_nonempty with hRe | ⟨p₀, hp₀⟩
    · rw [hRe]; simp
    obtain ⟨Q₀, hQ₀, hp₀Q⟩ := hUmem p₀ (mem_filter.mp hp₀).1
    obtain ⟨q₀, hq₀Q, hq₀p, hr₀⟩ := hpartner p₀ hp₀ Q₀ hQ₀ hp₀Q
    have hsub : R ⊆ Q₀ \ Bp := by
      intro p hp
      obtain ⟨Q, hQ, hpQ⟩ := hUmem p (mem_filter.mp hp).1
      by_cases hQQ : Q = Q₀
      · rw [← hQQ]; exact hpQ
      exfalso
      obtain ⟨q, hqQ, hqp, hr⟩ := hpartner p hp Q hQ hpQ
      have hdj := hdisj hQ hQ₀ hQQ
      simp only [Function.onFun] at hdj
      have hp₀nQ : p₀ ∉ Q \ Bp := fun h => (Finset.disjoint_left.mp hdj) h hp₀Q
      have hp₀p : p₀ ≠ p := fun h => hp₀nQ (h ▸ hpQ)
      have hp₀q : p₀ ≠ q := fun h => hp₀nQ (h ▸ hqQ)
      have e1 := hperp Q hQ p hpQ q hqQ hqp
      have e2 := hperp Q₀ hQ₀ p₀ hp₀Q q₀ hq₀Q hq₀p
      have m0 : p 0 + q 0 = p₀ 0 + q₀ 0 :=
        mul_left_cancel₀ hAB2 (by linear_combination hr.1 - hr₀.1)
      have m1 : p 1 + q 1 = p₀ 1 + q₀ 1 :=
        mul_left_cancel₀ hAB2 (by linear_combination hr.2 - hr₀.2)
      have hcol := same_mid_collinear haa e1 e2 m0 m1
      have hpX := hUX (mem_filter.mp hp).1
      have hqX : q ∈ X := (hmemF Q hQ).1 (mem_sdiff.mp hqQ).1
      have hp₀X := hUX (mem_filter.mp hp₀).1
      exact cross3_ne_zero hX hpX hqX hp₀X hqp.symm hp₀p.symm hp₀q.symm hcol
    have := card_le_card hsub
    rw [hcomp Q₀ hQ₀] at this
    exact this
  omega

lemma noThreeOnLine_mono {X Y : Finset ℝ²} (h : Y ⊆ X) (hX : NoThreeOnLine X) :
    NoThreeOnLine Y := by
  intro α β γ hne
  exact le_trans (card_le_card (filter_subset_filter _ h)) (hX α β γ hne)

lemma isRefl_symm {A B D E F : ℝ} {p q : ℝ²} (h : IsRefl A B D E F p q) : IsRefl A B D E F q p := by
  unfold IsRefl at *; constructor
  · linear_combination h.1
  · linear_combination h.2

lemma isRefl_unique {A B D E F : ℝ} (hAB : A ^ 2 + B ^ 2 ≠ 0) {p q q' : ℝ²}
    (h : IsRefl A B D E F p q) (h' : IsRefl A B D E F p q') : q = q' := by
  unfold IsRefl at *
  have e0 : q 0 = q' 0 := mul_left_cancel₀ hAB (by linear_combination h.1 - h'.1)
  have e1 : q 1 = q' 1 := mul_left_cancel₀ hAB (by linear_combination h.2 - h'.2)
  exact ext2 e0 e1

/-- **Per-conic bound under the cap.** For any rectangular conic H, at most 84 orthocentric
4-subsets of X lie on H. (Those avoiding every point whose mirror image in the centre of H is in X
live in a symmetric-free set W of size w; the others contain a symmetric pair of X (refl_mem), and
each of the π symmetric pairs lies in ≤ 7 of them (orth_pair_conic_le_seven); the cap applied to
W plus one point per pair gives w + π ≤ 12, and 6·#orth(W) ≤ C(w,2)·⌊(w-2)/2⌋.) Without the cap a
single conic can carry 911 of them (prover 27). -/
theorem orth_on_conic_le {X : Finset ℝ²} (hX : NoThreeOnLine X)
    (hC : NoFourConcyclic (X : Set ℝ²)) (hcap : ConicCap X) {A B D E F : ℝ}
    (hAB : A ≠ 0 ∨ B ≠ 0) :
    ((orthSets X).filter (fun Q => ∀ z ∈ Q, rc A B D E F z = 0)).card ≤ 84 := by
  classical
  have hAB2 := sq_add_sq_ne_zero_of hAB
  set V := X.filter (fun z => rc A B D E F z = 0) with hV
  set W := V.filter (fun p => ∀ q ∈ X, ¬ IsRefl A B D E F p q) with hW
  set Pi := (V.powersetCard 2).filter
    (fun T => ∃ p ∈ T, ∃ q ∈ T, p ≠ q ∧ IsRefl A B D E F p q) with hPi
  set ST : Finset ℝ² → Finset (Finset ℝ²) := fun T =>
    (orthSets X).filter (fun Q => T ⊆ Q ∧ ∀ z ∈ Q, rc A B D E F z = 0) with hST
  -- shape of a symmetric pair
  have hshape : ∀ T ∈ Pi, ∀ z ∈ T, ∃ w, IsRefl A B D E F z w ∧ T = {z, w} ∧ z ≠ w := by
    intro T hT z hz
    rw [hPi, mem_filter, mem_powersetCard] at hT
    obtain ⟨⟨-, h2⟩, p, hp, q, hq, hpq, hr⟩ := hT
    have hTe : T = {p, q} := by
      symm; apply eq_of_subset_of_card_le
      · intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption
      · rw [h2, card_pair hpq]
    rw [hTe] at hz; simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact ⟨q, hr, hTe, hpq⟩
    · exact ⟨p, isRefl_symm hr, by rw [hTe, pair_comm], hpq.symm⟩
  have hPiV : ∀ T ∈ Pi, T ⊆ V := fun T hT =>
    (mem_powersetCard.mp (mem_filter.mp hT).1).1
  have hPiEq : ∀ T ∈ Pi, ∀ T' ∈ Pi, ∀ z ∈ T, z ∈ T' → T = T' := by
    intro T hT T' hT' z hz hz'
    obtain ⟨w, hw, hTe, -⟩ := hshape T hT z hz
    obtain ⟨w', hw', hTe', -⟩ := hshape T' hT' z hz'
    rw [hTe, hTe', isRefl_unique hAB2 hw hw']
  -- splitting the orthocentric sets on H
  have hsplit : (orthSets X).filter (fun Q => ∀ z ∈ Q, rc A B D E F z = 0) ⊆
      orthSets W ∪ Pi.biUnion ST := by
    intro Q hQ
    obtain ⟨hQo, hQc⟩ := mem_filter.mp hQ
    obtain ⟨hQX, h4, ho⟩ := mem_orthSets.mp hQo
    by_cases h : ∀ p ∈ Q, ∀ q ∈ X, ¬ IsRefl A B D E F p q
    · apply mem_union_left
      refine mem_orthSets.mpr ⟨?_, h4, ho⟩
      intro p hp
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨hQX hp, hQc p hp⟩, h p hp⟩
    · push Not at h
      obtain ⟨p, hp, q, hqX, hr⟩ := h
      obtain ⟨hqQ, hqp⟩ := refl_mem hX hC hQo hAB2 hQc hp hqX hr
      apply mem_union_right
      refine mem_biUnion.mpr ⟨{p, q}, ?_, ?_⟩
      · refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_, card_pair hqp.symm⟩,
          p, by simp, q, by simp, hqp.symm, hr⟩
        intro x hx; simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact mem_filter.mpr ⟨hQX hp, hQc _ hp⟩
        · exact mem_filter.mpr ⟨hQX hqQ, hQc _ hqQ⟩
      · refine mem_filter.mpr ⟨hQo, ?_, hQc⟩
        intro x hx; simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
  have hST7 : ∀ T ∈ Pi, (ST T).card ≤ 7 := by
    intro T hT
    obtain ⟨z, hz⟩ := card_pos.mp (by rw [(mem_powersetCard.mp (mem_filter.mp hT).1).2]; norm_num :
      0 < T.card)
    obtain ⟨w, -, hTe, hzw⟩ := hshape T hT z hz
    have := orth_pair_conic_le_seven hX hC hcap hzw hAB (D := D) (E := E) (F := F)
    rw [hST]; simp only; rw [hTe]; exact this
  have hbig : (Pi.biUnion ST).card ≤ 7 * Pi.card := by
    calc (Pi.biUnion ST).card ≤ ∑ T ∈ Pi, (ST T).card := card_biUnion_le
      _ ≤ ∑ T ∈ Pi, 7 := sum_le_sum hST7
      _ = 7 * Pi.card := by rw [sum_const, smul_eq_mul, mul_comm]
  -- the cap: W together with one point of each symmetric pair
  let rep : Finset ℝ² → ℝ² := fun T => if h : T.Nonempty then h.choose else 0
  have hrep : ∀ T ∈ Pi, rep T ∈ T := by
    intro T hT
    have hne : T.Nonempty := card_pos.mp (by
      rw [(mem_powersetCard.mp (mem_filter.mp hT).1).2]; norm_num)
    simp only [rep, dif_pos hne]; exact hne.choose_spec
  have hinj : Set.InjOn rep (Pi : Set (Finset ℝ²)) := by
    intro T hT T' hT' he
    exact hPiEq T hT T' hT' (rep T) (hrep T hT) (he ▸ hrep T' hT')
  set Z := W ∪ Pi.image rep with hZ
  have hWX : W ⊆ X := fun z hz => (mem_filter.mp (mem_filter.mp hz).1).1
  have hdisjWZ : Disjoint W (Pi.image rep) := by
    rw [disjoint_left]
    intro z hzW hzI
    obtain ⟨T, hT, rfl⟩ := mem_image.mp hzI
    obtain ⟨w, hw, hTe, -⟩ := hshape T hT (rep T) (hrep T hT)
    have hwV : w ∈ V := hPiV T hT (by rw [hTe]; simp)
    exact (mem_filter.mp hzW).2 w (mem_filter.mp hwV).1 hw
  have hZcard : Z.card = W.card + Pi.card := by
    rw [hZ, card_union_of_disjoint hdisjWZ, card_image_of_injOn hinj]
  have hZ12 : Z.card ≤ 12 := by
    apply hcap A B D E F hAB Z
    · intro z hz
      rcases mem_union.mp hz with hz | hz
      · exact hWX hz
      · obtain ⟨T, hT, rfl⟩ := mem_image.mp hz
        exact (mem_filter.mp (hPiV T hT (hrep T hT))).1
    · intro z hz
      have hzV : z ∈ V := by
        rcases mem_union.mp hz with hz | hz
        · exact (mem_filter.mp hz).1
        · obtain ⟨T, hT, rfl⟩ := mem_image.mp hz
          exact hPiV T hT (hrep T hT)
      have := (mem_filter.mp hzV).2
      unfold rc at this; exact this
    · intro p hp q hq hpq
      by_contra hcon
      push Not at hcon
      have hr : IsRefl A B D E F p q := hcon
      have hqX : q ∈ X := by
        rcases mem_union.mp hq with hq | hq
        · exact hWX hq
        · obtain ⟨T, hT, rfl⟩ := mem_image.mp hq
          exact (mem_filter.mp (hPiV T hT (hrep T hT))).1
      have hpX : p ∈ X := by
        rcases mem_union.mp hp with hp | hp
        · exact hWX hp
        · obtain ⟨T, hT, rfl⟩ := mem_image.mp hp
          exact (mem_filter.mp (hPiV T hT (hrep T hT))).1
      rcases mem_union.mp hp with hpW | hpI
      · exact (mem_filter.mp hpW).2 q hqX hr
      rcases mem_union.mp hq with hqW | hqI
      · exact (mem_filter.mp hqW).2 p hpX (isRefl_symm hr)
      obtain ⟨T, hT, hTp⟩ := mem_image.mp hpI
      obtain ⟨T', hT', hTq⟩ := mem_image.mp hqI
      obtain ⟨w, hw, hTe, -⟩ := hshape T hT p (hTp ▸ hrep T hT)
      have hwq : w = q := isRefl_unique hAB2 hw hr
      have hqT : q ∈ T := by rw [hTe, hwq]; simp
      have := hPiEq T hT T' hT' q hqT (hTq ▸ hrep T' hT')
      apply hpq
      rw [← hTp, ← hTq, this]
  have hWorth := orth_card_le_general (noThreeOnLine_mono hWX hX)
  have hsum : W.card + Pi.card ≤ 12 := by omega
  have htot := card_le_card hsplit
  have hu := card_union_le (orthSets W) (Pi.biUnion ST)
  rw [Nat.choose_two_right] at hWorth
  have hw12 : W.card ≤ 12 := by omega
  generalize W.card = w at hWorth hsum hw12
  generalize (orthSets W).card = N1 at hWorth hu
  interval_cases w <;> omega

end OMA.Erdos827P29

#print axioms OMA.Erdos827P29.cospherical_of_cdet
#print axioms OMA.Erdos827P29.orth_reflect_cdet
#print axioms OMA.Erdos827P29.refl_mem
#print axioms OMA.Erdos827P29.rc_exists_through
#print axioms OMA.Erdos827P29.orth_pair_common_rc
#print axioms OMA.Erdos827P29.orth_pair_conic_le_seven
#print axioms OMA.Erdos827P29.orth_on_conic_le


/- # Prover 35: the per-pair fibre of RectPairs under the conic cap

For a pair Z = {a,a'} let F_Z be the 4-sets Q ⊇ Z with RectSym Q Z (the fibre of RectPairs over Z).
With s = a + a' and the "doubled squared" coordinates (complex: (2b - s)^2 - (a - a')^2)
  V0 b = (2b0-s0)^2-(2b1-s1)^2-((a0-a'0)^2-(a1-a'1)^2),  V1 b = 2(2b0-s0)(2b1-s1)-2(a0-a'0)(a1-a'1),
every rectangular conic centred at mid(a,a') through a satisfies 4(rc p - rc a) = A V0 p + B V1 p.
So RectSym {a,a',b,c} {a,a'} forces V b ∥ V c, and conversely all c with V c ∥ V b lie on ONE
rectangular conic centred at mid(a,a') through a, a', b. The conic cap bounds that conic by 24
points of X (a centre-free half has ≥ half the points), so each b has ≤ 21 partners, and
double counting gives 2·#F_Z ≤ 21·(|X| - 2); for |X| = 37, #F_Z ≤ 367.
-/

namespace OMA.Erdos827P35
open Finset EuclideanGeometry OMA.Erdos827P27 OMA.Erdos827P29

/-- Prover 11's RectSym (verbatim). -/
def RectSym (Q Z : Finset ℝ²) : Prop := ∃ A B D E F : ℝ, (A ≠ 0 ∨ B ≠ 0) ∧
  (∀ p ∈ Q, A * (p 0 ^ 2 - p 1 ^ 2) + 2 * B * (p 0 * p 1) + D * p 0 + E * p 1 + F = 0) ∧
  (∀ p ∈ Z, ∀ q ∈ Z, p ≠ q → (A ^ 2 + B ^ 2) * (p 0 + q 0) + (A * D + B * E) = 0 ∧
      (A ^ 2 + B ^ 2) * (p 1 + q 1) - (A * E - B * D) = 0)

def V0 (a a' b : ℝ²) : ℝ :=
  (2 * b 0 - (a 0 + a' 0)) ^ 2 - (2 * b 1 - (a 1 + a' 1)) ^ 2 - ((a 0 - a' 0) ^ 2 - (a 1 - a' 1) ^ 2)

def V1 (a a' b : ℝ²) : ℝ :=
  2 * (2 * b 0 - (a 0 + a' 0)) * (2 * b 1 - (a 1 + a' 1)) - 2 * (a 0 - a' 0) * (a 1 - a' 1)

/-- The fibre of RectPairs over the pair {a,a'}. -/
noncomputable def fibre (X : Finset ℝ²) (a a' : ℝ²) : Finset (Finset ℝ²) :=
  open scoped Classical in
  (X.powersetCard 4).filter (fun Q => ({a, a'} : Finset ℝ²) ⊆ Q ∧ RectSym Q {a, a'})

/-- The partners of b for the pair {a,a'}. -/
noncomputable def partners (X : Finset ℝ²) (a a' b : ℝ²) : Finset ℝ² :=
  open scoped Classical in
  X.filter (fun c => c ≠ a ∧ c ≠ a' ∧ c ≠ b ∧ V0 a a' b * V1 a a' c - V1 a a' b * V0 a a' c = 0)

/-- A centred conic: the linear coefficients are forced by the centre. -/
lemma centre_coeffs {A B D E s0 s1 : ℝ} (hAB : A ^ 2 + B ^ 2 ≠ 0)
    (h1 : (A ^ 2 + B ^ 2) * s0 + (A * D + B * E) = 0)
    (h2 : (A ^ 2 + B ^ 2) * s1 - (A * E - B * D) = 0) :
    D = -(A * s0 + B * s1) ∧ E = A * s1 - B * s0 := by
  constructor
  · have h : (A ^ 2 + B ^ 2) * (D + (A * s0 + B * s1)) = 0 := by
      linear_combination A * h1 + B * h2
    rcases mul_eq_zero.mp h with h | h
    · exact absurd h hAB
    · linarith
  · have h : (A ^ 2 + B ^ 2) * (E - (A * s1 - B * s0)) = 0 := by
      linear_combination B * h1 - A * h2
    rcases mul_eq_zero.mp h with h | h
    · exact absurd h hAB
    · linarith

/-- For a rectangular conic centred at mid(a,a') through a, every point p of the conic
satisfies A·V0 p + B·V1 p = 0. -/
lemma rc_V {a a' p : ℝ²} {A B D E F : ℝ} (hAB : A ^ 2 + B ^ 2 ≠ 0)
    (h1 : (A ^ 2 + B ^ 2) * (a 0 + a' 0) + (A * D + B * E) = 0)
    (h2 : (A ^ 2 + B ^ 2) * (a 1 + a' 1) - (A * E - B * D) = 0)
    (ha : A * (a 0 ^ 2 - a 1 ^ 2) + 2 * B * (a 0 * a 1) + D * a 0 + E * a 1 + F = 0)
    (hp : A * (p 0 ^ 2 - p 1 ^ 2) + 2 * B * (p 0 * p 1) + D * p 0 + E * p 1 + F = 0) :
    A * V0 a a' p + B * V1 a a' p = 0 := by
  obtain ⟨hD, hE⟩ := centre_coeffs hAB h1 h2
  subst hD hE
  unfold V0 V1
  linear_combination 4 * hp - 4 * ha

/-- Converse: with D, E chosen for the centre mid(a,a') and F for a, the conic contains every p
with A·V0 p + B·V1 p = 0. -/
lemma V_rc {a a' p : ℝ²} {A B : ℝ} (hp : A * V0 a a' p + B * V1 a a' p = 0) :
    A * (p 0 ^ 2 - p 1 ^ 2) + 2 * B * (p 0 * p 1) + (-(A * (a 0 + a' 0) + B * (a 1 + a' 1))) * p 0
      + (A * (a 1 + a' 1) - B * (a 0 + a' 0)) * p 1
      + (-(A * (a 0 ^ 2 - a 1 ^ 2) + 2 * B * (a 0 * a 1)
          + (-(A * (a 0 + a' 0) + B * (a 1 + a' 1))) * a 0
          + (A * (a 1 + a' 1) - B * (a 0 + a' 0)) * a 1)) = 0 := by
  unfold V0 V1 at hp
  linear_combination hp / 4

lemma V_zero {a a' b : ℝ²} (h0 : V0 a a' b = 0) (h1 : V1 a a' b = 0) : b = a ∨ b = a' := by
  have key : ((2 * b 0 - 2 * a 0) ^ 2 + (2 * b 1 - 2 * a 1) ^ 2) *
      ((2 * b 0 - 2 * a' 0) ^ 2 + (2 * b 1 - 2 * a' 1) ^ 2) = V0 a a' b ^ 2 + V1 a a' b ^ 2 := by
    unfold V0 V1; ring
  rw [h0, h1] at key
  have key' : ((2 * b 0 - 2 * a 0) ^ 2 + (2 * b 1 - 2 * a 1) ^ 2) *
      ((2 * b 0 - 2 * a' 0) ^ 2 + (2 * b 1 - 2 * a' 1) ^ 2) = 0 := by rw [key]; ring
  rcases mul_eq_zero.mp key' with h | h
  · left
    have e0 : (2 * b 0 - 2 * a 0) ^ 2 = 0 := by nlinarith [sq_nonneg (2 * b 0 - 2 * a 0), sq_nonneg (2 * b 1 - 2 * a 1)]
    have e1 : (2 * b 1 - 2 * a 1) ^ 2 = 0 := by nlinarith [sq_nonneg (2 * b 0 - 2 * a 0), sq_nonneg (2 * b 1 - 2 * a 1)]
    have f0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp e0
    have f1 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp e1
    exact ext2 (by linarith) (by linarith)
  · right
    have e0 : (2 * b 0 - 2 * a' 0) ^ 2 = 0 := by nlinarith [sq_nonneg (2 * b 0 - 2 * a' 0), sq_nonneg (2 * b 1 - 2 * a' 1)]
    have e1 : (2 * b 1 - 2 * a' 1) ^ 2 = 0 := by nlinarith [sq_nonneg (2 * b 0 - 2 * a' 0), sq_nonneg (2 * b 1 - 2 * a' 1)]
    have f0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp e0
    have f1 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp e1
    exact ext2 (by linarith) (by linarith)

lemma V_self_left (a a' : ℝ²) : V0 a a' a = 0 ∧ V1 a a' a = 0 := by
  unfold V0 V1; constructor <;> ring

lemma V_self_right (a a' : ℝ²) : V0 a a' a' = 0 ∧ V1 a a' a' = 0 := by
  unfold V0 V1; constructor <;> ring

/-- Any finite S has a subset W with no two distinct points p, q satisfying p + q = s
(s = twice a centre) and #S ≤ 2 #W. -/
lemma half_free (S : Finset ℝ²) (s : ℝ²) :
    ∃ W ⊆ S, (∀ p ∈ W, ∀ q ∈ W, p ≠ q → p + q ≠ s) ∧ S.card ≤ 2 * W.card := by
  classical
  let ord : ℝ² → Prop := fun p => 2 * p 0 < s 0 ∨ (2 * p 0 = s 0 ∧ 2 * p 1 ≤ s 1)
  let W := S.filter (fun p => ord p ∨ ∀ q ∈ S, p + q ≠ s)
  refine ⟨W, filter_subset _ _, ?_, ?_⟩
  · intro p hp q hq hne hpq
    have hp' := (mem_filter.mp hp)
    have hq' := (mem_filter.mp hq)
    have e0 : p 0 + q 0 = s 0 := by
      have := congrArg (fun v : ℝ² => v 0) hpq; simpa using this
    have e1 : p 1 + q 1 = s 1 := by
      have := congrArg (fun v : ℝ² => v 1) hpq; simpa using this
    rcases hp'.2 with hpo | hpn
    · rcases hq'.2 with hqo | hqn
      · rcases hpo with h | ⟨h, h'⟩ <;> rcases hqo with g | ⟨g, g'⟩
        · linarith
        · linarith
        · linarith
        · exact hne (ext2 (by linarith) (by linarith))
      · exact hqn p hp'.1 (by rw [add_comm]; exact hpq)
    · exact hpn q hq'.1 hpq
  · have hsub : S ⊆ W ∪ W.image (fun p => s - p) := by
      intro p hp
      by_cases hw : p ∈ W
      · exact mem_union_left _ hw
      · apply mem_union_right
        have hw' : ¬ (ord p ∨ ∀ q ∈ S, p + q ≠ s) := fun h => hw (mem_filter.mpr ⟨hp, h⟩)
        push Not at hw'
        obtain ⟨hno, q, hqS, hpq⟩ := hw'
        have e0 : p 0 + q 0 = s 0 := by
          have := congrArg (fun v : ℝ² => v 0) hpq; simpa using this
        have e1 : p 1 + q 1 = s 1 := by
          have := congrArg (fun v : ℝ² => v 1) hpq; simpa using this
        have hqeq : q = s - p := by rw [← hpq]; abel
        refine mem_image.mpr ⟨q, ?_, ?_⟩
        · refine mem_filter.mpr ⟨hqS, Or.inl ?_⟩
          have hno0 : s 0 ≤ 2 * p 0 := by
            by_contra h; push Not at h; exact hno (Or.inl h)
          rcases lt_or_eq_of_le hno0 with h | h
          · left; linarith
          · right
            refine ⟨by linarith, ?_⟩
            have hno1 : s 1 < 2 * p 1 := by
              by_contra h'; push Not at h'; exact hno (Or.inr ⟨h.symm, h'⟩)
            linarith
        · rw [hqeq]; abel
    calc S.card ≤ (W ∪ W.image (fun p => s - p)).card := card_le_card hsub
      _ ≤ W.card + (W.image (fun p => s - p)).card := card_union_le _ _
      _ ≤ W.card + W.card := Nat.add_le_add_left card_image_le _
      _ = 2 * W.card := by ring

/-- **Each b has at most 21 partners** (conic cap). -/
theorem partners_card_le {X : Finset ℝ²} (hX : NoThreeOnLine X) (hcap : ConicCap X)
    {a a' b : ℝ²} (ha : a ∈ X) (ha' : a' ∈ X) (hb : b ∈ X) (haa : a ≠ a') (hba : b ≠ a)
    (hba' : b ≠ a') : (partners X a a' b).card ≤ 21 := by
  classical
  set A := V1 a a' b with hA
  set B := -V0 a a' b with hB
  have hAB : A ≠ 0 ∨ B ≠ 0 := by
    by_contra h; push Not at h
    have h0 : V0 a a' b = 0 := by linarith [h.2]
    rcases V_zero h0 h.1 with h' | h'
    · exact hba h'
    · exact hba' h'
  set D := -(A * (a 0 + a' 0) + B * (a 1 + a' 1)) with hD
  set E := A * (a 1 + a' 1) - B * (a 0 + a' 0) with hE
  set F := -(A * (a 0 ^ 2 - a 1 ^ 2) + 2 * B * (a 0 * a 1) + D * a 0 + E * a 1) with hF
  set P := partners X a a' b with hP
  set S := insert a (insert a' (insert b P)) with hS
  have hPmem : ∀ c ∈ P, c ∈ X ∧ c ≠ a ∧ c ≠ a' ∧ c ≠ b ∧
      V0 a a' b * V1 a a' c - V1 a a' b * V0 a a' c = 0 := by
    intro c hc
    have := mem_filter.mp hc
    exact ⟨this.1, this.2.1, this.2.2.1, this.2.2.2.1, this.2.2.2.2⟩
  have hSX : S ⊆ X := by
    intro p hp
    rw [hS, mem_insert, mem_insert, mem_insert] at hp
    rcases hp with rfl | rfl | rfl | hp
    · exact ha
    · exact ha'
    · exact hb
    · exact (hPmem p hp).1
  have hScard : S.card = P.card + 3 := by
    have h1 : b ∉ P := fun h => (hPmem b h).2.2.2.1 rfl
    have h2 : a' ∉ insert b P := by
      rw [mem_insert]; rintro (h | h)
      · exact hba' h.symm
      · exact (hPmem a' h).2.2.1 rfl
    have h3 : a ∉ insert a' (insert b P) := by
      rw [mem_insert, mem_insert]; rintro (h | h | h)
      · exact haa h
      · exact hba h.symm
      · exact (hPmem a h).2.1 rfl
    rw [hS, card_insert_of_notMem h3, card_insert_of_notMem h2, card_insert_of_notMem h1]
  have hVS : ∀ p ∈ S, A * V0 a a' p + B * V1 a a' p = 0 := by
    intro p hp
    rw [hS, mem_insert, mem_insert, mem_insert] at hp
    rcases hp with rfl | rfl | rfl | hp
    · obtain ⟨h0, h1⟩ := V_self_left p a'; rw [h0, h1]; ring
    · obtain ⟨h0, h1⟩ := V_self_right a p; rw [h0, h1]; ring
    · rw [hA, hB]; ring
    · have := (hPmem p hp).2.2.2.2; rw [hA, hB]; linarith
  have hon : ∀ p ∈ S, A * (p 0 ^ 2 - p 1 ^ 2) + 2 * B * (p 0 * p 1) + D * p 0 + E * p 1 + F = 0 := by
    intro p hp
    have := V_rc (a := a) (a' := a') (p := p) (hVS p hp)
    rw [hD, hE, hF]; linarith
  obtain ⟨W, hWS, hWfree, hcardW⟩ := half_free S (a + a')
  have hW12 : W.card ≤ 12 := by
    apply hcap A B D E F hAB W (hWS.trans hSX) (fun p hp => hon p (hWS hp))
    intro p hp q hq hpq
    by_contra hcon
    push Not at hcon
    have hAB2 : A ^ 2 + B ^ 2 ≠ 0 := sq_add_sq_ne_zero_of hAB
    have g0 : (A ^ 2 + B ^ 2) * (p 0 + q 0 - (a 0 + a' 0)) = 0 := by
      rw [hD, hE] at hcon; linear_combination hcon.1
    have g1 : (A ^ 2 + B ^ 2) * (p 1 + q 1 - (a 1 + a' 1)) = 0 := by
      rw [hD, hE] at hcon; linear_combination hcon.2
    have k0 := (mul_eq_zero.mp g0).resolve_left hAB2
    have k1 := (mul_eq_zero.mp g1).resolve_left hAB2
    apply hWfree p hp q hq hpq
    apply ext2
    · simp; linarith
    · simp; linarith
  omega

/-- **Per-pair fibre bound.** Under the conic cap, 2·#{Q ⊇ {a,a'} : RectSym Q {a,a'}} ≤ 21·(|X|-2). -/
theorem fibre_card_le {X : Finset ℝ²} (hX : NoThreeOnLine X) (hcap : ConicCap X)
    {a a' : ℝ²} (ha : a ∈ X) (ha' : a' ∈ X) (haa : a ≠ a') :
    2 * (fibre X a a').card ≤ 21 * (X.card - 2) := by
  classical
  set Y := X \ {a, a'} with hY
  have hYcard : Y.card = X.card - 2 := by
    rw [hY, card_sdiff_of_subset (by intro p hp; simp at hp; rcases hp with rfl | rfl <;> assumption),
      card_pair haa]
  -- each Q in the fibre meets Y in exactly 2 points
  have hinter : ∀ Q ∈ fibre X a a', (Y ∩ Q).card = 2 := by
    intro Q hQ
    have hQ' := mem_filter.mp hQ
    have hQX : Q ⊆ X := (mem_powersetCard.mp hQ'.1).1
    have hQ4 : Q.card = 4 := (mem_powersetCard.mp hQ'.1).2
    have e : Y ∩ Q = Q \ {a, a'} := by
      ext p; simp only [hY, mem_inter, mem_sdiff]
      constructor
      · rintro ⟨⟨_, h⟩, hq⟩; exact ⟨hq, h⟩
      · rintro ⟨hq, h⟩; exact ⟨⟨hQX hq, h⟩, hq⟩
    rw [e, card_sdiff_of_subset hQ'.2.1, card_pair haa, hQ4]
  -- each b lies in at most 21 of them
  have hdeg : ∀ b ∈ Y, ((fibre X a a').filter (fun Q => b ∈ Q)).card ≤ 21 := by
    intro b hbY
    have hbY' := mem_sdiff.mp hbY
    have hbX := hbY'.1
    have hba : b ≠ a := fun h => hbY'.2 (by simp [h])
    have hba' : b ≠ a' := fun h => hbY'.2 (by simp [h])
    refine le_trans ?_ (partners_card_le hX hcap ha ha' hbX haa hba hba')
    have hsub : (fibre X a a').filter (fun Q => b ∈ Q) ⊆
        (partners X a a' b).image (fun c => ({a, a', b, c} : Finset ℝ²)) := by
      intro Q hQ
      have hQf := mem_filter.mp hQ
      have hQ' := mem_filter.mp hQf.1
      have hQX : Q ⊆ X := (mem_powersetCard.mp hQ'.1).1
      have hQ4 : Q.card = 4 := (mem_powersetCard.mp hQ'.1).2
      have haQ : a ∈ Q := hQ'.2.1 (by simp)
      have ha'Q : a' ∈ Q := hQ'.2.1 (by simp)
      have hbQ : b ∈ Q := hQf.2
      have h3 : ({a, a', b} : Finset ℝ²) ⊆ Q := by
        intro p hp; simp at hp; rcases hp with rfl | rfl | rfl <;> assumption
      have h3c : ({a, a', b} : Finset ℝ²).card = 3 := by
        rw [card_insert_of_notMem (by simp; exact ⟨haa, fun h => hba h.symm⟩),
          card_pair (fun h => hba' h.symm)]
      have h1 : (Q \ {a, a', b}).card = 1 := by
        rw [card_sdiff_of_subset h3, h3c, hQ4]
      obtain ⟨c, hc⟩ := card_eq_one.mp h1
      have hcQ : c ∈ Q \ {a, a', b} := by rw [hc]; simp
      have hcQ' := mem_sdiff.mp hcQ
      have hca : c ≠ a := fun h => hcQ'.2 (by simp [h])
      have hca' : c ≠ a' := fun h => hcQ'.2 (by simp [h])
      have hcb : c ≠ b := fun h => hcQ'.2 (by simp [h])
      have hQeq : ({a, a', b, c} : Finset ℝ²) = Q := by
        apply eq_of_subset_of_card_le
        · intro p hp; simp at hp; rcases hp with rfl | rfl | rfl | rfl
          · exact haQ
          · exact ha'Q
          · exact hbQ
          · exact hcQ'.1
        · have h4 : ({a, a', b, c} : Finset ℝ²).card = 4 := by
            rw [card_insert_of_notMem (by simp; exact ⟨haa, fun h => hba h.symm, fun h => hca h.symm⟩),
              card_insert_of_notMem (by simp; exact ⟨fun h => hba' h.symm, fun h => hca' h.symm⟩),
              card_pair (fun h => hcb h.symm)]
          rw [hQ4, h4]
      refine mem_image.mpr ⟨c, ?_, hQeq⟩
      refine mem_filter.mpr ⟨hQX hcQ'.1, hca, hca', hcb, ?_⟩
      obtain ⟨A, B, D, E, F, hAB, hon, hsym⟩ := hQ'.2.2
      have hAB2 : A ^ 2 + B ^ 2 ≠ 0 := sq_add_sq_ne_zero_of hAB
      obtain ⟨h1, h2⟩ := hsym a (by simp) a' (by simp) haa
      have vb := rc_V (p := b) hAB2 h1 h2 (hon a haQ) (hon b hbQ)
      have vc := rc_V (p := c) hAB2 h1 h2 (hon a haQ) (hon c hcQ'.1)
      have gA : A * (V0 a a' b * V1 a a' c - V1 a a' b * V0 a a' c) = 0 := by
        linear_combination V1 a a' c * vb - V1 a a' b * vc
      have gB : B * (V0 a a' b * V1 a a' c - V1 a a' b * V0 a a' c) = 0 := by
        linear_combination V0 a a' b * vc - V0 a a' c * vb
      rcases hAB with h | h
      · exact (mul_eq_zero.mp gA).resolve_left h
      · exact (mul_eq_zero.mp gB).resolve_left h
    exact (card_le_card hsub).trans card_image_le
  have hsum := sum_card_inter_le (s := Y) (B := fibre X a a') (n := 21) hdeg
  have hsum2 : ∑ t ∈ fibre X a a', (Y ∩ t).card = 2 * (fibre X a a').card := by
    rw [sum_congr rfl hinter, sum_const, smul_eq_mul, mul_comm]
  rw [hsum2, hYcard] at hsum
  linarith

/-- For 37 points: every pair lies in at most 367 RectPairs 4-sets. -/
theorem fibre_card_le_37 {X : Finset ℝ²} (gp : InGeneralPosition (X : Set ℝ²)) (h37 : X.card = 37)
    (hcap : ConicCap X) {a a' : ℝ²} (ha : a ∈ X) (ha' : a' ∈ X) (haa : a ≠ a') :
    (fibre X a a').card ≤ 367 := by
  have := fibre_card_le (noThreeOnLine_of_nonTrilinear gp.1) hcap ha ha' haa
  rw [h37] at this
  omega


/-- The 4-subsets of X on the rectangular conic (A,B,D,E,F) that contain a pair of points
symmetric about its centre. -/
noncomputable def symQuads (X : Finset ℝ²) (A B D E F : ℝ) : Finset (Finset ℝ²) :=
  open scoped Classical in
  ((X.filter (fun p => A * (p 0 ^ 2 - p 1 ^ 2) + 2 * B * (p 0 * p 1) + D * p 0 + E * p 1 + F = 0)).powersetCard 4).filter
    (fun Q => ∃ p ∈ Q, ∃ q ∈ Q, p ≠ q ∧ IsRefl A B D E F p q)

/-- Under the conic cap, a rectangular conic carries at most 24 points of X. -/
theorem conic_card_le_24 {X : Finset ℝ²} (hcap : ConicCap X) {A B D E F : ℝ} (hAB : A ≠ 0 ∨ B ≠ 0) :
    (X.filter (fun p => A * (p 0 ^ 2 - p 1 ^ 2) + 2 * B * (p 0 * p 1) + D * p 0 + E * p 1 + F = 0)).card ≤ 24 := by
  classical
  set S := X.filter (fun p => A * (p 0 ^ 2 - p 1 ^ 2) + 2 * B * (p 0 * p 1) + D * p 0 + E * p 1 + F = 0) with hS
  have hN : A ^ 2 + B ^ 2 ≠ 0 := sq_add_sq_ne_zero_of hAB
  set s : ℝ² := !₂[-(A * D + B * E) / (A ^ 2 + B ^ 2), (A * E - B * D) / (A ^ 2 + B ^ 2)] with hs
  obtain ⟨W, hWS, hWfree, hcardW⟩ := half_free S s
  have hW : W.card ≤ 12 := by
    apply hcap A B D E F hAB W (hWS.trans (filter_subset _ _)) (fun p hp => (mem_filter.mp (hWS hp)).2)
    intro p hp q hq hpq
    by_contra hcon
    push Not at hcon
    apply hWfree p hp q hq hpq
    apply ext2
    · simp [hs]; field_simp; linarith [hcon.1]
    · simp [hs]; field_simp; linarith [hcon.2]
  omega

/-- **One conic contributes at most 2772** (= 12·C(22,2), attained by prover 7's cs3450 conic). -/
theorem symQuads_card_le {X : Finset ℝ²} (hcap : ConicCap X) {A B D E F : ℝ} (hAB : A ≠ 0 ∨ B ≠ 0) :
    (symQuads X A B D E F).card ≤ 2772 := by
  classical
  set S := X.filter (fun p => A * (p 0 ^ 2 - p 1 ^ 2) + 2 * B * (p 0 * p 1) + D * p 0 + E * p 1 + F = 0) with hS
  have hN : A ^ 2 + B ^ 2 ≠ 0 := sq_add_sq_ne_zero_of hAB
  have hS24 : S.card ≤ 24 := conic_card_le_24 hcap hAB
  set C := symQuads X A B D E F with hC
  let P : ℝ² → Finset ℝ² → Prop := fun p Q => p ∈ Q ∧ ∃ q ∈ Q, q ≠ p ∧ IsRefl A B D E F p q
  -- each p lies in at most C(22,2) of them
  have hdeg : ∀ p ∈ S, (C.filter (fun Q => P p Q)).card ≤ 231 := by
    intro p hpS
    by_cases hex : ∃ q ∈ S, q ≠ p ∧ IsRefl A B D E F p q
    · obtain ⟨q, hqS, hqp, hrefl⟩ := hex
      have hsub : C.filter (fun Q => P p Q) ⊆
          (((S.erase p).erase q).powersetCard 2).image (fun T => insert p (insert q T)) := by
        intro Q hQ
        have hQ' := mem_filter.mp hQ
        have hQC := mem_filter.mp hQ'.1
        have hQS : Q ⊆ S := (mem_powersetCard.mp hQC.1).1
        have hQ4 : Q.card = 4 := (mem_powersetCard.mp hQC.1).2
        obtain ⟨hpQ, q', hq'Q, hq'p, hrefl'⟩ := hQ'.2
        have hqq : q' = q := isRefl_unique hN hrefl' hrefl
        subst hqq
        refine mem_image.mpr ⟨(Q.erase p).erase q', ?_, ?_⟩
        · refine mem_powersetCard.mpr ⟨?_, ?_⟩
          · intro x hx
            simp only [mem_erase] at hx ⊢
            exact ⟨hx.1, hx.2.1, hQS hx.2.2⟩
          · rw [card_erase_of_mem (mem_erase.mpr ⟨hq'p, hq'Q⟩), card_erase_of_mem hpQ, hQ4]
        · rw [insert_erase (mem_erase.mpr ⟨hq'p, hq'Q⟩), insert_erase hpQ]
      calc (C.filter (fun Q => P p Q)).card
          ≤ ((((S.erase p).erase q).powersetCard 2).image (fun T => insert p (insert q T))).card :=
            card_le_card hsub
        _ ≤ (((S.erase p).erase q).powersetCard 2).card := card_image_le
        _ = Nat.choose ((S.erase p).erase q).card 2 := card_powersetCard _ _
        _ ≤ Nat.choose 22 2 := by
            apply Nat.choose_le_choose
            rw [card_erase_of_mem (mem_erase.mpr ⟨hqp, hqS⟩), card_erase_of_mem hpS]
            omega
        _ = 231 := by decide
    · have : C.filter (fun Q => P p Q) = ∅ := by
        apply filter_eq_empty_iff.mpr
        intro Q hQ hPQ
        obtain ⟨_, q, hqQ, hqp, hrefl⟩ := hPQ
        have hQS : Q ⊆ S := (mem_powersetCard.mp (mem_filter.mp hQ).1).1
        exact hex ⟨q, hQS hqQ, hqp, hrefl⟩
      rw [this]; simp
  -- each Q is counted at least twice
  have htwo : ∀ Q ∈ C, 2 ≤ (S.filter (fun p => P p Q)).card := by
    intro Q hQ
    have hQC := mem_filter.mp hQ
    have hQS : Q ⊆ S := (mem_powersetCard.mp hQC.1).1
    obtain ⟨p, hpQ, q, hqQ, hpq, hrefl⟩ := hQC.2
    have hsub : ({p, q} : Finset ℝ²) ⊆ S.filter (fun p => P p Q) := by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact mem_filter.mpr ⟨hQS hpQ, hpQ, q, hqQ, fun h => hpq h.symm, hrefl⟩
      · exact mem_filter.mpr ⟨hQS hqQ, hqQ, p, hpQ, hpq, isRefl_symm hrefl⟩
    calc 2 = ({p, q} : Finset ℝ²).card := (card_pair hpq).symm
      _ ≤ _ := card_le_card hsub
  have hdc : ∑ p ∈ S, (C.filter (fun Q => P p Q)).card = ∑ Q ∈ C, (S.filter (fun p => P p Q)).card := by
    simp only [card_filter]
    exact sum_comm
  have h1 : 2 * C.card ≤ ∑ Q ∈ C, (S.filter (fun p => P p Q)).card := by
    calc 2 * C.card = ∑ Q ∈ C, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ _ := sum_le_sum htwo
  have h2 : ∑ p ∈ S, (C.filter (fun Q => P p Q)).card ≤ S.card * 231 := by
    calc _ ≤ ∑ p ∈ S, 231 := sum_le_sum hdeg
      _ = S.card * 231 := by rw [sum_const, smul_eq_mul]
  have : S.card * 231 ≤ 24 * 231 := Nat.mul_le_mul_right _ hS24
  omega

/-! ### Tight per-pair bound: 309 = C(22,2) + C(13,2) (attained by cs3450) -/

lemma det_trans {b c d : ℝ²} {a a' : ℝ²} (hb : V0 a a' b ≠ 0 ∨ V1 a a' b ≠ 0)
    (hc : V0 a a' b * V1 a a' c - V1 a a' b * V0 a a' c = 0)
    (hd : V0 a a' b * V1 a a' d - V1 a a' b * V0 a a' d = 0) :
    V0 a a' c * V1 a a' d - V1 a a' c * V0 a a' d = 0 := by
  have g0 : V0 a a' b * (V0 a a' c * V1 a a' d - V1 a a' c * V0 a a' d) = 0 := by
    linear_combination V0 a a' c * hd - V0 a a' d * hc
  have g1 : V1 a a' b * (V0 a a' c * V1 a a' d - V1 a a' c * V0 a a' d) = 0 := by
    linear_combination V1 a a' c * hd - V1 a a' d * hc
  rcases hb with h | h
  · exact (mul_eq_zero.mp g0).resolve_left h
  · exact (mul_eq_zero.mp g1).resolve_left h

lemma V_ne {a a' b : ℝ²} (hba : b ≠ a) (hba' : b ≠ a') : V0 a a' b ≠ 0 ∨ V1 a a' b ≠ 0 := by
  by_contra h; push Not at h
  rcases V_zero h.1 h.2 with h' | h'
  · exact hba h'
  · exact hba' h'

/-- The class of b: b together with its partners. -/
noncomputable def cls (X : Finset ℝ²) (a a' b : ℝ²) : Finset ℝ² := insert b (partners X a a' b)

lemma mem_partners {X : Finset ℝ²} {a a' b c : ℝ²} :
    c ∈ partners X a a' b ↔ c ∈ X ∧ c ≠ a ∧ c ≠ a' ∧ c ≠ b ∧
      V0 a a' b * V1 a a' c - V1 a a' b * V0 a a' c = 0 := by
  classical
  unfold partners; rw [mem_filter]

lemma det_symm {a a' b c : ℝ²} (h : V0 a a' b * V1 a a' c - V1 a a' b * V0 a a' c = 0) :
    V0 a a' c * V1 a a' b - V1 a a' c * V0 a a' b = 0 := by linarith

lemma cls_eq {X : Finset ℝ²} {a a' b c : ℝ²} (hbX : b ∈ X) (hba : b ≠ a) (hba' : b ≠ a')
    (hc : c ∈ cls X a a' b) : cls X a a' c = cls X a a' b := by
  classical
  unfold cls at hc
  rcases mem_insert.mp hc with rfl | hc
  · rfl
  obtain ⟨hcX, hca, hca', hcb, hdet⟩ := mem_partners.mp hc
  have hvb := V_ne hba hba'
  have hvc := V_ne hca hca'
  ext x
  unfold cls
  simp only [mem_insert, mem_partners]
  constructor
  · rintro (rfl | ⟨hxX, hxa, hxa', hxc, hx⟩)
    · exact Or.inr ⟨hcX, hca, hca', hcb, hdet⟩
    · by_cases hxb : x = b
      · exact Or.inl hxb
      · exact Or.inr ⟨hxX, hxa, hxa', hxb, det_trans hvc (det_symm hdet) hx⟩
  · rintro (rfl | ⟨hxX, hxa, hxa', hxb, hx⟩)
    · exact Or.inr ⟨hbX, hba, hba', fun h => hcb h.symm, det_symm hdet⟩
    · by_cases hxc : x = c
      · exact Or.inl hxc
      · exact Or.inr ⟨hxX, hxa, hxa', hxc, det_trans hvb hdet hx⟩

lemma cls_card {X : Finset ℝ²} {a a' b : ℝ²} : (cls X a a' b).card = (partners X a a' b).card + 1 := by
  classical
  unfold cls
  rw [card_insert_of_notMem]
  intro h; exact (mem_partners.mp h).2.2.2.1 rfl

lemma cls_sub {X : Finset ℝ²} {a a' b : ℝ²} (hbX : b ∈ X) (hba : b ≠ a) (hba' : b ≠ a') :
    cls X a a' b ⊆ X \ {a, a'} := by
  classical
  intro x hx
  unfold cls at hx
  rcases mem_insert.mp hx with rfl | hx
  · simp [hbX, hba, hba']
  · obtain ⟨hxX, hxa, hxa', _, _⟩ := mem_partners.mp hx
    simp [hxX, hxa, hxa']

/-- Sum of partner counts over Y = X \ {a,a'} is at most 618 when |X| = 37. -/
theorem sum_partners_le {X : Finset ℝ²} (hX : NoThreeOnLine X) (hcap : ConicCap X) (h37 : X.card = 37)
    {a a' : ℝ²} (ha : a ∈ X) (ha' : a' ∈ X) (haa : a ≠ a') :
    ∑ b ∈ X \ {a, a'}, (partners X a a' b).card ≤ 618 := by
  classical
  set Y := X \ {a, a'} with hY
  have hYcard : Y.card = 35 := by
    rw [hY, card_sdiff_of_subset (by intro p hp; simp at hp; rcases hp with rfl | rfl <;> assumption),
      card_pair haa, h37]
  have hmemY : ∀ b ∈ Y, b ∈ X ∧ b ≠ a ∧ b ≠ a' := by
    intro b hb; simp [hY] at hb; exact ⟨hb.1, hb.2.1, hb.2.2⟩
  have hYne : Y.Nonempty := by rw [← card_pos, hYcard]; norm_num
  obtain ⟨b0, hb0Y, hmax⟩ := exists_max_image Y (fun b => (cls X a a' b).card) hYne
  obtain ⟨hb0X, hb0a, hb0a'⟩ := hmemY b0 hb0Y
  set L := cls X a a' b0 with hL
  set K := L.card with hK
  have hLY : L ⊆ Y := cls_sub hb0X hb0a hb0a'
  have hK22 : K ≤ 22 := by
    rw [hK, hL, cls_card]
    have := partners_card_le hX hcap ha ha' hb0X haa hb0a hb0a'
    omega
  have hKpos : 1 ≤ K := by rw [hK, hL, cls_card]; omega
  have hKY : K ≤ 35 := by rw [← hYcard]; exact card_le_card hLY
  -- inside L every class is L
  have hin : ∀ b ∈ L, (partners X a a' b).card = K - 1 := by
    intro b hb
    obtain ⟨hbX, hba, hba'⟩ := hmemY b (hLY hb)
    have := cls_eq hb0X hb0a hb0a' hb
    have hc := cls_card (X := X) (a := a) (a' := a') (b := b)
    rw [this, ← hL, ← hK] at hc; omega
  -- outside L classes avoid L
  have hout : ∀ b ∈ Y \ L, (partners X a a' b).card + 1 ≤ min K (35 - K) := by
    intro b hb
    obtain ⟨hbY, hbL⟩ := mem_sdiff.mp hb
    obtain ⟨hbX, hba, hba'⟩ := hmemY b hbY
    have hdisj : Disjoint (cls X a a' b) L := by
      rw [disjoint_left]
      intro x hxb hxL
      have e1 := cls_eq hbX hba hba' hxb
      obtain ⟨hxX, hxa, hxa'⟩ := hmemY x (hLY hxL)
      have e2 := cls_eq hb0X hb0a hb0a' hxL
      apply hbL
      rw [hL, ← e2, e1]
      unfold cls; exact mem_insert_self _ _
    have hsub : cls X a a' b ⊆ Y \ L := by
      intro x hx
      exact mem_sdiff.mpr ⟨cls_sub hbX hba hba' hx, disjoint_left.mp hdisj hx⟩
    have h1 : (cls X a a' b).card ≤ 35 - K := by
      have := card_le_card hsub
      rw [card_sdiff_of_subset hLY, hYcard] at this; exact this
    have h2 : (cls X a a' b).card ≤ K := hmax b hbY
    rw [← cls_card]; exact le_min h2 h1
  have hsplit : ∑ b ∈ Y, (partners X a a' b).card =
      ∑ b ∈ L, (partners X a a' b).card + ∑ b ∈ Y \ L, (partners X a a' b).card := by
    rw [← sum_union disjoint_sdiff, union_sdiff_of_subset hLY]
  have hA : ∑ b ∈ L, (partners X a a' b).card = K * (K - 1) := by
    rw [sum_congr rfl hin, sum_const, smul_eq_mul]
  have hB : ∑ b ∈ Y \ L, (partners X a a' b).card ≤ (35 - K) * (min K (35 - K) - 1) := by
    calc _ ≤ ∑ b ∈ Y \ L, (min K (35 - K) - 1) := sum_le_sum (fun b hb => by have := hout b hb; omega)
      _ = (35 - K) * (min K (35 - K) - 1) := by
        rw [sum_const, smul_eq_mul, card_sdiff_of_subset hLY, hYcard]
  rw [hsplit, hA]
  have : K * (K - 1) + (35 - K) * (min K (35 - K) - 1) ≤ 618 := by
    interval_cases K <;> norm_num
  omega

/-- **Tight per-pair bound.** For 37 points in general position with the conic cap, each pair lies
in at most 309 RectPairs 4-sets; prover 7's cs3450 attains 309. -/
theorem fibre_card_le_309 {X : Finset ℝ²} (gp : InGeneralPosition (X : Set ℝ²)) (h37 : X.card = 37)
    (hcap : ConicCap X) {a a' : ℝ²} (ha : a ∈ X) (ha' : a' ∈ X) (haa : a ≠ a') :
    (fibre X a a').card ≤ 309 := by
  classical
  have hX := noThreeOnLine_of_nonTrilinear gp.1
  set Y := X \ {a, a'} with hY
  have hinter : ∀ Q ∈ fibre X a a', (Y.filter (fun b => b ∈ Q)).card = 2 := by
    intro Q hQ
    have hQ' := mem_filter.mp hQ
    have hQX : Q ⊆ X := (mem_powersetCard.mp hQ'.1).1
    have hQ4 : Q.card = 4 := (mem_powersetCard.mp hQ'.1).2
    have e : Y.filter (fun b => b ∈ Q) = Q \ {a, a'} := by
      ext p; simp only [hY, mem_filter, mem_sdiff]
      constructor
      · rintro ⟨⟨_, h⟩, hq⟩; exact ⟨hq, h⟩
      · rintro ⟨hq, h⟩; exact ⟨⟨hQX hq, h⟩, hq⟩
    rw [e, card_sdiff_of_subset hQ'.2.1, card_pair haa, hQ4]
  have hdeg : ∀ b ∈ Y, ((fibre X a a').filter (fun Q => b ∈ Q)).card ≤ (partners X a a' b).card := by
    intro b hbY
    have hbY' := mem_sdiff.mp hbY
    have hbX := hbY'.1
    have hba : b ≠ a := fun h => hbY'.2 (by simp [h])
    have hba' : b ≠ a' := fun h => hbY'.2 (by simp [h])
    have hsub : (fibre X a a').filter (fun Q => b ∈ Q) ⊆
        (partners X a a' b).image (fun c => ({a, a', b, c} : Finset ℝ²)) := by
      intro Q hQ
      have hQf := mem_filter.mp hQ
      have hQ' := mem_filter.mp hQf.1
      have hQX : Q ⊆ X := (mem_powersetCard.mp hQ'.1).1
      have hQ4 : Q.card = 4 := (mem_powersetCard.mp hQ'.1).2
      have haQ : a ∈ Q := hQ'.2.1 (by simp)
      have ha'Q : a' ∈ Q := hQ'.2.1 (by simp)
      have hbQ : b ∈ Q := hQf.2
      have h3 : ({a, a', b} : Finset ℝ²) ⊆ Q := by
        intro p hp; simp at hp; rcases hp with rfl | rfl | rfl <;> assumption
      have h3c : ({a, a', b} : Finset ℝ²).card = 3 := by
        rw [card_insert_of_notMem (by simp; exact ⟨haa, fun h => hba h.symm⟩),
          card_pair (fun h => hba' h.symm)]
      have h1 : (Q \ {a, a', b}).card = 1 := by
        rw [card_sdiff_of_subset h3, h3c, hQ4]
      obtain ⟨c, hc⟩ := card_eq_one.mp h1
      have hcQ : c ∈ Q \ {a, a', b} := by rw [hc]; simp
      have hcQ' := mem_sdiff.mp hcQ
      have hca : c ≠ a := fun h => hcQ'.2 (by simp [h])
      have hca' : c ≠ a' := fun h => hcQ'.2 (by simp [h])
      have hcb : c ≠ b := fun h => hcQ'.2 (by simp [h])
      have hQeq : ({a, a', b, c} : Finset ℝ²) = Q := by
        apply eq_of_subset_of_card_le
        · intro p hp; simp at hp; rcases hp with rfl | rfl | rfl | rfl
          · exact haQ
          · exact ha'Q
          · exact hbQ
          · exact hcQ'.1
        · have h4 : ({a, a', b, c} : Finset ℝ²).card = 4 := by
            rw [card_insert_of_notMem (by simp; exact ⟨haa, fun h => hba h.symm, fun h => hca h.symm⟩),
              card_insert_of_notMem (by simp; exact ⟨fun h => hba' h.symm, fun h => hca' h.symm⟩),
              card_pair (fun h => hcb h.symm)]
          rw [hQ4, h4]
      refine mem_image.mpr ⟨c, ?_, hQeq⟩
      refine mem_partners.mpr ⟨hQX hcQ'.1, hca, hca', hcb, ?_⟩
      obtain ⟨A, B, D, E, F, hAB, hon, hsym⟩ := hQ'.2.2
      have hAB2 : A ^ 2 + B ^ 2 ≠ 0 := sq_add_sq_ne_zero_of hAB
      obtain ⟨h1, h2⟩ := hsym a (by simp) a' (by simp) haa
      have vb := rc_V (p := b) hAB2 h1 h2 (hon a haQ) (hon b hbQ)
      have vc := rc_V (p := c) hAB2 h1 h2 (hon a haQ) (hon c hcQ'.1)
      have gA : A * (V0 a a' b * V1 a a' c - V1 a a' b * V0 a a' c) = 0 := by
        linear_combination V1 a a' c * vb - V1 a a' b * vc
      have gB : B * (V0 a a' b * V1 a a' c - V1 a a' b * V0 a a' c) = 0 := by
        linear_combination V0 a a' b * vc - V0 a a' c * vb
      rcases hAB with h | h
      · exact (mul_eq_zero.mp gA).resolve_left h
      · exact (mul_eq_zero.mp gB).resolve_left h
    exact (card_le_card hsub).trans card_image_le
  have hdc : ∑ b ∈ Y, ((fibre X a a').filter (fun Q => b ∈ Q)).card =
      ∑ Q ∈ fibre X a a', (Y.filter (fun b => b ∈ Q)).card := by
    simp only [card_filter]
    exact sum_comm
  have h2 : ∑ Q ∈ fibre X a a', (Y.filter (fun b => b ∈ Q)).card = 2 * (fibre X a a').card := by
    rw [sum_congr rfl hinter, sum_const, smul_eq_mul, mul_comm]
  have h3 := sum_le_sum hdeg
  have h4 := sum_partners_le hX hcap h37 ha ha' haa
  rw [← hY] at h4
  rw [hdc, h2] at h3
  omega

end OMA.Erdos827P35

#print axioms OMA.Erdos827P35.partners_card_le
#print axioms OMA.Erdos827P35.fibre_card_le
#print axioms OMA.Erdos827P35.fibre_card_le_37
#print axioms OMA.Erdos827P35.conic_card_le_24
#print axioms OMA.Erdos827P35.symQuads_card_le
#print axioms OMA.Erdos827P35.fibre_card_le_309


/- # Prover 38: midpoint concentration of the per-pair classes

For a pair Z = {a,a'} with s = a + a', let R_s = #{p ∈ X : s - p ∈ X} (= 2·#pairs with midpoint s/2).
* The class of b (rectangular conic centred at s/2 through a, a', b) is closed under p ↦ s - p
  (V is invariant: V(s - p) = V(p)).
* Refined cap: a set S ⊆ X on a conic centred at s/2 has 2|S| ≤ 2|W| + R_s for a centre-free W ⊆ S,
  so 2·(#partners(b) + 3) ≤ 24 + R_s: a class of size k forces R_s ≥ 2(k - 10), i.e. at least
  k - 10 pairs (Z included) with midpoint mid(Z).
* Hence 2·#fibre(Z) ≤ (|X| - 2)·⌊(18 + R_s)/2⌋; an isolated pair (R_s = 2) has fibre ≤ 175 (n = 37).
-/

namespace OMA.Erdos827P38
open Finset EuclideanGeometry OMA.Erdos827P27 OMA.Erdos827P29 OMA.Erdos827P35

lemma V0_mirror (a a' c : ℝ²) : V0 a a' (a + a' - c) = V0 a a' c := by
  unfold V0; simp; ring

lemma V1_mirror (a a' c : ℝ²) : V1 a a' (a + a' - c) = V1 a a' c := by
  unfold V1; simp; ring

/-- Classes are closed under the point reflection in mid(a,a'). -/
theorem mirror_mem_cls {X : Finset ℝ²} {a a' b c : ℝ²} (hc : c ∈ cls X a a' b)
    (hca : c ≠ a) (hca' : c ≠ a') (hm : a + a' - c ∈ X) : a + a' - c ∈ cls X a a' b := by
  classical
  unfold cls at hc ⊢
  by_cases hmb : a + a' - c = b
  · rw [hmb]; exact mem_insert_self _ _
  apply mem_insert_of_mem
  refine mem_partners.mpr ⟨hm, ?_, ?_, hmb, ?_⟩
  · intro h; apply hca'
    have : c = a + a' - (a + a' - c) := by abel
    rw [this, h]; abel
  · intro h; apply hca
    have : c = a + a' - (a + a' - c) := by abel
    rw [this, h]; abel
  · rw [V0_mirror, V1_mirror]
    rcases mem_insert.mp hc with rfl | hc
    · ring
    · exact (mem_partners.mp hc).2.2.2.2

/-- Refined centre-free half: the non-free excess is paid by the pairs of X symmetric about s/2. -/
lemma free_bound (S X : Finset ℝ²) (s : ℝ²) (hSX : S ⊆ X) :
    ∃ W ⊆ S, (∀ p ∈ W, ∀ q ∈ W, p ≠ q → p + q ≠ s) ∧
      2 * S.card ≤ 2 * W.card + (X.filter (fun p => s - p ∈ X)).card := by
  classical
  let ord : ℝ² → Prop := fun p => 2 * p 0 < s 0 ∨ (2 * p 0 = s 0 ∧ 2 * p 1 ≤ s 1)
  let W := S.filter (fun p => ord p ∨ ∀ q ∈ S, p + q ≠ s)
  let T := X.filter (fun p => s - p ∈ X ∧ ¬ ord p)
  refine ⟨W, filter_subset _ _, ?_, ?_⟩
  · intro p hp q hq hne hpq
    have hp' := (mem_filter.mp hp)
    have hq' := (mem_filter.mp hq)
    have e0 : p 0 + q 0 = s 0 := by
      have := congrArg (fun v : ℝ² => v 0) hpq; simpa using this
    have e1 : p 1 + q 1 = s 1 := by
      have := congrArg (fun v : ℝ² => v 1) hpq; simpa using this
    rcases hp'.2 with hpo | hpn
    · rcases hq'.2 with hqo | hqn
      · rcases hpo with h | ⟨h, h'⟩ <;> rcases hqo with g | ⟨g, g'⟩
        · linarith
        · linarith
        · linarith
        · exact hne (ext2 (by linarith) (by linarith))
      · exact hqn p hp'.1 (by rw [add_comm]; exact hpq)
    · exact hpn q hq'.1 hpq
  · have h1 : S ⊆ W ∪ T := by
      intro p hp
      by_cases hw : p ∈ W
      · exact mem_union_left _ hw
      · apply mem_union_right
        have hw' : ¬ (ord p ∨ ∀ q ∈ S, p + q ≠ s) := fun h => hw (mem_filter.mpr ⟨hp, h⟩)
        have hno : ¬ ord p := fun h => hw' (Or.inl h)
        have hex : ∃ q ∈ S, p + q = s := by
          by_contra hc
          apply hw'; right
          intro q hq hpq; exact hc ⟨q, hq, hpq⟩
        obtain ⟨q, hqS, hpq⟩ := hex
        have hqeq : s - p = q := by rw [← hpq]; abel
        exact mem_filter.mpr ⟨hSX hp, by rw [hqeq]; exact hSX hqS, hno⟩
    have h2 : Disjoint T (T.image (fun p => s - p)) := by
      rw [disjoint_left]
      intro p hpT hpI
      obtain ⟨q, hqT, hqp⟩ := mem_image.mp hpI
      have hp' : ¬ (2 * p 0 < s 0 ∨ (2 * p 0 = s 0 ∧ 2 * p 1 ≤ s 1)) := (mem_filter.mp hpT).2.2
      have hq' : ¬ (2 * q 0 < s 0 ∨ (2 * q 0 = s 0 ∧ 2 * q 1 ≤ s 1)) := (mem_filter.mp hqT).2.2
      have e0 : s 0 - q 0 = p 0 := by
        have := congrArg (fun v : ℝ² => v 0) hqp; simpa using this
      have e1 : s 1 - q 1 = p 1 := by
        have := congrArg (fun v : ℝ² => v 1) hqp; simpa using this
      have a1 : s 0 ≤ 2 * p 0 := by by_contra h; push_neg at h; exact hp' (Or.inl h)
      have a2 : s 0 ≤ 2 * q 0 := by by_contra h; push_neg at h; exact hq' (Or.inl h)
      have a3 : 2 * p 0 = s 0 := by linarith
      have a4 : 2 * q 0 = s 0 := by linarith
      have b1 : s 1 < 2 * p 1 := by by_contra h; push_neg at h; exact hp' (Or.inr ⟨a3, h⟩)
      have b2 : s 1 < 2 * q 1 := by by_contra h; push_neg at h; exact hq' (Or.inr ⟨a4, h⟩)
      linarith
    have h3 : T ∪ T.image (fun p => s - p) ⊆ X.filter (fun p => s - p ∈ X) := by
      intro p hp
      rcases mem_union.mp hp with hp | hp
      · have := mem_filter.mp hp; exact mem_filter.mpr ⟨this.1, this.2.1⟩
      · obtain ⟨q, hqT, rfl⟩ := mem_image.mp hp
        have hq := mem_filter.mp hqT
        refine mem_filter.mpr ⟨hq.2.1, ?_⟩
        have : s - (s - q) = q := by abel
        rw [this]; exact hq.1
    have h4 : (T.image (fun p => s - p)).card = T.card :=
      card_image_of_injective _ (sub_right_injective)
    have h5 := card_le_card h3
    rw [card_union_of_disjoint h2, h4] at h5
    have h6 := (card_le_card h1).trans (card_union_le W T)
    omega

/-- **Midpoint concentration.** 2·(#partners(b) + 3) ≤ 24 + R_s, s = a + a'. -/
theorem partners_card_le_mid {X : Finset ℝ²} (hcap : ConicCap X)
    {a a' b : ℝ²} (ha : a ∈ X) (ha' : a' ∈ X) (hb : b ∈ X) (haa : a ≠ a') (hba : b ≠ a)
    (hba' : b ≠ a') :
    2 * ((partners X a a' b).card + 3) ≤ 24 + (X.filter (fun p => a + a' - p ∈ X)).card := by
  classical
  set A := V1 a a' b with hA
  set B := -V0 a a' b with hB
  have hAB : A ≠ 0 ∨ B ≠ 0 := by
    by_contra h; push_neg at h
    have h0 : V0 a a' b = 0 := by linarith [h.2]
    rcases V_zero h0 h.1 with h' | h'
    · exact hba h'
    · exact hba' h'
  set D := -(A * (a 0 + a' 0) + B * (a 1 + a' 1)) with hD
  set E := A * (a 1 + a' 1) - B * (a 0 + a' 0) with hE
  set F := -(A * (a 0 ^ 2 - a 1 ^ 2) + 2 * B * (a 0 * a 1) + D * a 0 + E * a 1) with hF
  set P := partners X a a' b with hP
  set S := insert a (insert a' (insert b P)) with hS
  have hPmem : ∀ c ∈ P, c ∈ X ∧ c ≠ a ∧ c ≠ a' ∧ c ≠ b ∧
      V0 a a' b * V1 a a' c - V1 a a' b * V0 a a' c = 0 := by
    intro c hc
    exact mem_partners.mp hc
  have hSX : S ⊆ X := by
    intro p hp
    rw [hS, mem_insert, mem_insert, mem_insert] at hp
    rcases hp with rfl | rfl | rfl | hp
    · exact ha
    · exact ha'
    · exact hb
    · exact (hPmem p hp).1
  have hScard : S.card = P.card + 3 := by
    have h1 : b ∉ P := fun h => (hPmem b h).2.2.2.1 rfl
    have h2 : a' ∉ insert b P := by
      rw [mem_insert]; rintro (h | h)
      · exact hba' h.symm
      · exact (hPmem a' h).2.2.1 rfl
    have h3 : a ∉ insert a' (insert b P) := by
      rw [mem_insert, mem_insert]; rintro (h | h | h)
      · exact haa h
      · exact hba h.symm
      · exact (hPmem a h).2.1 rfl
    rw [hS, card_insert_of_notMem h3, card_insert_of_notMem h2, card_insert_of_notMem h1]
  have hVS : ∀ p ∈ S, A * V0 a a' p + B * V1 a a' p = 0 := by
    intro p hp
    rw [hS, mem_insert, mem_insert, mem_insert] at hp
    rcases hp with rfl | rfl | rfl | hp
    · obtain ⟨h0, h1⟩ := V_self_left p a'; rw [h0, h1]; ring
    · obtain ⟨h0, h1⟩ := V_self_right a p; rw [h0, h1]; ring
    · rw [hA, hB]; ring
    · have := (hPmem p hp).2.2.2.2; rw [hA, hB]; linarith
  have hon : ∀ p ∈ S, A * (p 0 ^ 2 - p 1 ^ 2) + 2 * B * (p 0 * p 1) + D * p 0 + E * p 1 + F = 0 := by
    intro p hp
    have := V_rc (a := a) (a' := a') (p := p) (hVS p hp)
    rw [hD, hE, hF]; linarith
  obtain ⟨W, hWS, hWfree, hcardW⟩ := free_bound S X (a + a') hSX
  have hW12 : W.card ≤ 12 := by
    apply hcap A B D E F hAB W (hWS.trans hSX) (fun p hp => hon p (hWS hp))
    intro p hp q hq hpq
    by_contra hcon
    push_neg at hcon
    have hAB2 : A ^ 2 + B ^ 2 ≠ 0 := sq_add_sq_ne_zero_of hAB
    have g0 : (A ^ 2 + B ^ 2) * (p 0 + q 0 - (a 0 + a' 0)) = 0 := by
      rw [hD, hE] at hcon; linear_combination hcon.1
    have g1 : (A ^ 2 + B ^ 2) * (p 1 + q 1 - (a 1 + a' 1)) = 0 := by
      rw [hD, hE] at hcon; linear_combination hcon.2
    have k0 := (mul_eq_zero.mp g0).resolve_left hAB2
    have k1 := (mul_eq_zero.mp g1).resolve_left hAB2
    apply hWfree p hp q hq hpq
    apply ext2
    · simp; linarith
    · simp; linarith
  omega

/-- A class of size k forces R_s ≥ 2(k - 10): at least k - 10 pairs share the midpoint of Z. -/
theorem cls_forces_mid {X : Finset ℝ²} (hcap : ConicCap X)
    {a a' b : ℝ²} (ha : a ∈ X) (ha' : a' ∈ X) (hb : b ∈ X) (haa : a ≠ a') (hba : b ≠ a)
    (hba' : b ≠ a') :
    2 * (cls X a a' b).card ≤ 20 + (X.filter (fun p => a + a' - p ∈ X)).card := by
  have h := partners_card_le_mid hcap ha ha' hb haa hba hba'
  rw [cls_card]; omega

/-- Per-pair fibre bound in terms of the midpoint multiplicity R_s. -/
theorem fibre_card_le_mid {X : Finset ℝ²} (hcap : ConicCap X)
    {a a' : ℝ²} (ha : a ∈ X) (ha' : a' ∈ X) (haa : a ≠ a') :
    2 * (fibre X a a').card ≤ (X.card - 2) * ((18 + (X.filter (fun p => a + a' - p ∈ X)).card) / 2) := by
  classical
  set R := (X.filter (fun p => a + a' - p ∈ X)).card with hR
  set Y := X \ {a, a'} with hY
  have hYcard : Y.card = X.card - 2 := by
    rw [hY, card_sdiff_of_subset (by intro p hp; simp at hp; rcases hp with rfl | rfl <;> assumption),
      card_pair haa]
  have hinter : ∀ Q ∈ fibre X a a', (Y ∩ Q).card = 2 := by
    intro Q hQ
    have hQ' := mem_filter.mp hQ
    have hQX : Q ⊆ X := (mem_powersetCard.mp hQ'.1).1
    have hQ4 : Q.card = 4 := (mem_powersetCard.mp hQ'.1).2
    have e : Y ∩ Q = Q \ {a, a'} := by
      ext p; simp only [hY, mem_inter, mem_sdiff]
      constructor
      · rintro ⟨⟨_, h⟩, hq⟩; exact ⟨hq, h⟩
      · rintro ⟨hq, h⟩; exact ⟨⟨hQX hq, h⟩, hq⟩
    rw [e, card_sdiff_of_subset hQ'.2.1, card_pair haa, hQ4]
  have hdeg : ∀ b ∈ Y, ((fibre X a a').filter (fun Q => b ∈ Q)).card ≤ (18 + R) / 2 := by
    intro b hbY
    have hbY' := mem_sdiff.mp hbY
    have hbX := hbY'.1
    have hba : b ≠ a := fun h => hbY'.2 (by simp [h])
    have hba' : b ≠ a' := fun h => hbY'.2 (by simp [h])
    have hPb := partners_card_le_mid hcap ha ha' hbX haa hba hba'
    rw [← hR] at hPb
    have hPb' : (partners X a a' b).card ≤ (18 + R) / 2 := by omega
    refine le_trans ?_ hPb'
    have hsub : (fibre X a a').filter (fun Q => b ∈ Q) ⊆
        (partners X a a' b).image (fun c => ({a, a', b, c} : Finset ℝ²)) := by
      intro Q hQ
      have hQf := mem_filter.mp hQ
      have hQ' := mem_filter.mp hQf.1
      have hQX : Q ⊆ X := (mem_powersetCard.mp hQ'.1).1
      have hQ4 : Q.card = 4 := (mem_powersetCard.mp hQ'.1).2
      have haQ : a ∈ Q := hQ'.2.1 (by simp)
      have ha'Q : a' ∈ Q := hQ'.2.1 (by simp)
      have hbQ : b ∈ Q := hQf.2
      have h3 : ({a, a', b} : Finset ℝ²) ⊆ Q := by
        intro p hp; simp at hp; rcases hp with rfl | rfl | rfl <;> assumption
      have h3c : ({a, a', b} : Finset ℝ²).card = 3 := by
        rw [card_insert_of_notMem (by simp; exact ⟨haa, fun h => hba h.symm⟩),
          card_pair (fun h => hba' h.symm)]
      have h1 : (Q \ {a, a', b}).card = 1 := by
        rw [card_sdiff_of_subset h3, h3c, hQ4]
      obtain ⟨c, hc⟩ := card_eq_one.mp h1
      have hcQ : c ∈ Q \ {a, a', b} := by rw [hc]; simp
      have hcQ' := mem_sdiff.mp hcQ
      have hca : c ≠ a := fun h => hcQ'.2 (by simp [h])
      have hca' : c ≠ a' := fun h => hcQ'.2 (by simp [h])
      have hcb : c ≠ b := fun h => hcQ'.2 (by simp [h])
      have hQeq : ({a, a', b, c} : Finset ℝ²) = Q := by
        apply eq_of_subset_of_card_le
        · intro p hp; simp at hp; rcases hp with rfl | rfl | rfl | rfl
          · exact haQ
          · exact ha'Q
          · exact hbQ
          · exact hcQ'.1
        · have h4 : ({a, a', b, c} : Finset ℝ²).card = 4 := by
            rw [card_insert_of_notMem (by simp; exact ⟨haa, fun h => hba h.symm, fun h => hca h.symm⟩),
              card_insert_of_notMem (by simp; exact ⟨fun h => hba' h.symm, fun h => hca' h.symm⟩),
              card_pair (fun h => hcb h.symm)]
          rw [hQ4, h4]
      refine mem_image.mpr ⟨c, ?_, hQeq⟩
      refine mem_filter.mpr ⟨hQX hcQ'.1, hca, hca', hcb, ?_⟩
      obtain ⟨A, B, D, E, F, hAB, hon, hsym⟩ := hQ'.2.2
      have hAB2 : A ^ 2 + B ^ 2 ≠ 0 := sq_add_sq_ne_zero_of hAB
      obtain ⟨h1, h2⟩ := hsym a (by simp) a' (by simp) haa
      have vb := rc_V (p := b) hAB2 h1 h2 (hon a haQ) (hon b hbQ)
      have vc := rc_V (p := c) hAB2 h1 h2 (hon a haQ) (hon c hcQ'.1)
      have gA : A * (V0 a a' b * V1 a a' c - V1 a a' b * V0 a a' c) = 0 := by
        linear_combination V1 a a' c * vb - V1 a a' b * vc
      have gB : B * (V0 a a' b * V1 a a' c - V1 a a' b * V0 a a' c) = 0 := by
        linear_combination V0 a a' b * vc - V0 a a' c * vb
      rcases hAB with h | h
      · exact (mul_eq_zero.mp gA).resolve_left h
      · exact (mul_eq_zero.mp gB).resolve_left h
    exact (card_le_card hsub).trans card_image_le
  have hsum := sum_card_inter_le (s := Y) (B := fibre X a a') (n := (18 + R) / 2) hdeg
  have hsum2 : ∑ t ∈ fibre X a a', (Y ∩ t).card = 2 * (fibre X a a').card := by
    rw [sum_congr rfl hinter, sum_const, smul_eq_mul, mul_comm]
  rw [hsum2, hYcard] at hsum
  linarith

/-- An isolated pair (no other pair of X shares its midpoint): fibre ≤ 175 for |X| = 37. -/
theorem fibre_isolated_le_175 {X : Finset ℝ²} (hcap : ConicCap X) (h37 : X.card = 37)
    {a a' : ℝ²} (ha : a ∈ X) (ha' : a' ∈ X) (haa : a ≠ a')
    (hiso : (X.filter (fun p => a + a' - p ∈ X)).card = 2) :
    (fibre X a a').card ≤ 175 := by
  have h := fibre_card_le_mid hcap ha ha' haa
  rw [hiso, h37] at h
  omega

end OMA.Erdos827P38

#print axioms OMA.Erdos827P38.mirror_mem_cls
#print axioms OMA.Erdos827P38.free_bound
#print axioms OMA.Erdos827P38.partners_card_le_mid
#print axioms OMA.Erdos827P38.cls_forces_mid
#print axioms OMA.Erdos827P38.fibre_card_le_mid
#print axioms OMA.Erdos827P38.fibre_isolated_le_175
