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

/- ## Prover 32: parallelogram 4-sets, formally (8·#par ≤ #quads, hence #par ≤ 2830) -/

namespace OMA.Erdos827P32
open Finset EuclideanGeometry
open OMA.Erdos827P27

/-- A 4-set Q is a parallelogram if it has a labelling a,b,c,d with a + b = c + d
(the diagonals ab and cd bisect each other). -/
def IsPar (Q : Finset ℝ²) : Prop :=
  ∃ a b c d : ℝ², Q = {a, b, c, d} ∧ a + b = c + d ∧ a ≠ c ∧ a ≠ d

noncomputable def parSets (X : Finset ℝ²) : Finset (Finset ℝ²) := by
  classical exact (X.powersetCard 4).filter IsPar

lemma mem_parSets {X Q : Finset ℝ²} : Q ∈ parSets X ↔ Q ⊆ X ∧ Q.card = 4 ∧ IsPar Q := by
  classical
  unfold parSets; simp [mem_powersetCard, and_assoc]

lemma mem_quads {X : Finset ℝ²} (q : (ℝ² × ℝ²) × (ℝ² × ℝ²)) : q ∈ quads X ↔
    (q.1.1 ∈ X ∧ q.1.2 ∈ X) ∧ (q.2.1 ∈ X ∧ q.2.2 ∈ X) ∧
      q.1.1 + q.1.2 = q.2.1 + q.2.2 ∧ q.1.1 ≠ q.2.1 ∧ q.1.1 ≠ q.2.2 := by
  classical
  unfold quads; simp [and_assoc]

/-- The four points of a nontrivial solution of a + b = c + d in a set without 3-APs are
pairwise distinct. -/
lemma quad_distinct {X : Finset ℝ²} (hX : NoAP3 X) {a b c d : ℝ²} (ha : a ∈ X) (hb : b ∈ X)
    (hc : c ∈ X) (hd : d ∈ X) (hs : a + b = c + d) (hac : a ≠ c) (had : a ≠ d) :
    a ≠ b ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro rfl
    have hcd : c = d := hX a ha c hc d hd hs.symm
    subst hcd
    apply hac
    have h2 : (2:ℝ) • a = (2:ℝ) • c := by rw [two_smul, two_smul]; exact hs
    exact smul_right_injective _ (by norm_num : (2:ℝ) ≠ 0) h2
  · rintro rfl
    apply had
    have : b + a = b + d := by rw [add_comm b a]; exact hs
    exact add_left_cancel this
  · rintro rfl
    apply hac
    have : a + b = c + b := hs
    exact add_right_cancel this
  · rintro rfl
    have hab : a = b := hX c hc a ha b hb hs
    subst hab
    apply hac
    have h2 : (2:ℝ) • a = (2:ℝ) • c := by rw [two_smul, two_smul]; exact hs
    exact smul_right_injective _ (by norm_num : (2:ℝ) ≠ 0) h2

set_option maxHeartbeats 2000000 in
/-- Each parallelogram 4-set of a set without 3-APs is the image of at least 8 quadruples. -/
theorem eight_mul_par_le_quads {X : Finset ℝ²} (hX : NoAP3 X) :
    8 * (parSets X).card ≤ (quads X).card := by
  classical
  let f : (ℝ² × ℝ²) × (ℝ² × ℝ²) → Finset ℝ² := fun q => {q.1.1, q.1.2, q.2.1, q.2.2}
  have hmaps : ∀ q ∈ quads X, f q ∈ parSets X := by
    intro q hq
    obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, hs, hn1, hn2⟩ := (mem_quads q).mp hq
    obtain ⟨d1, d2, d3, d4⟩ := quad_distinct hX h1 h2 h3 h4 hs hn1 hn2
    refine mem_parSets.mpr ⟨?_, ?_, ⟨_, _, _, _, rfl, hs, hn1, hn2⟩⟩
    · intro x hx
      simp only [f, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> assumption
    · simp only [f]
      rw [card_insert_of_notMem, card_insert_of_notMem, card_pair d4]
      · simp [d2, d3]
      · simp [d1, hn1, hn2]
  have hfib : ∀ Q ∈ parSets X, 8 ≤ ((quads X).filter (fun q => f q = Q)).card := by
    intro Q hQ
    obtain ⟨hQX, hQ4, a, b, c, d, rfl, hs, hac, had⟩ := mem_parSets.mp hQ
    have ha : a ∈ X := hQX (by simp)
    have hb : b ∈ X := hQX (by simp)
    have hc : c ∈ X := hQX (by simp)
    have hd : d ∈ X := hQX (by simp)
    obtain ⟨hab, hbc, hbd, hcd⟩ := quad_distinct hX ha hb hc hd hs hac had
    have hba := hab.symm; have hca := hac.symm; have hda := had.symm
    have hcb := hbc.symm; have hdb := hbd.symm; have hdc := hcd.symm
    let L : List ((ℝ² × ℝ²) × (ℝ² × ℝ²)) :=
      [((a, b), (c, d)), ((b, a), (c, d)), ((a, b), (d, c)), ((b, a), (d, c)),
       ((c, d), (a, b)), ((d, c), (a, b)), ((c, d), (b, a)), ((d, c), (b, a))]
    have hnd : L.Nodup := by
      simp [L, Prod.ext_iff, hab, hac, had, hbc, hbd, hcd, hba, hca, hda, hcb, hdb, hdc]
    have e1 : a + b = c + d := hs
    have e2 : b + a = c + d := by rw [add_comm]; exact hs
    have e3 : a + b = d + c := by rw [hs, add_comm]
    have e4 : b + a = d + c := by rw [add_comm, hs, add_comm]
    have e5 := e1.symm; have e6 := e2.symm; have e7 := e3.symm; have e8 := e4.symm
    have hsub : L.toFinset ⊆ (quads X).filter (fun q => f q = {a, b, c, d}) := by
      intro q hq
      simp only [L, List.mem_toFinset, List.mem_cons, List.mem_nil_iff, or_false] at hq
      rw [mem_filter, mem_quads]
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_, ?_⟩, ?_⟩ <;> dsimp only [f] <;>
        first
        | assumption
        | (ext x; simp only [mem_insert, mem_singleton]; tauto)
    have h8 : L.length = 8 := rfl
    have := card_le_card hsub
    rw [List.toFinset_card_of_nodup hnd, h8] at this
    exact this
  have := mul_card_image_le_card_of_maps_to hmaps 8 hfib
  exact this

/-- **#parallelograms ≤ 2830** for 37 points in general position (formal version of prover 27's
numerically-checked remark). -/
theorem par_card_le_2830 {X : Finset ℝ²} (gp : InGeneralPosition (X : Set ℝ²)) (h37 : X.card = 37) :
    (parSets X).card ≤ 2830 := by
  have h1 := eight_mul_par_le_quads (noAP3_of_noThreeOnLine (noThreeOnLine_of_nonTrilinear gp.1))
  have h2 := quads_card_le_37 gp h37
  omega

/-- A parallelogram 4-set is never orthocentric (its diagonal-complement pair {a,c},{b,d} has
b - d = c - a, so perpendicularity would force a = c). Hence in prover 22's decomposition
#RectPairs = #one-pair + 2·#par + 6·#orth the classes are disjoint. -/
theorem par_not_orth {X Q : Finset ℝ²} (hX : NoAP3 X) (hQ : Q ∈ parSets X) : ¬ IsOrth Q := by
  intro ho
  obtain ⟨hQX, hQ4, a, b, c, d, rfl, hs, hac, had⟩ := mem_parSets.mp hQ
  have ha : a ∈ X := hQX (by simp)
  have hb : b ∈ X := hQX (by simp)
  have hc : c ∈ X := hQX (by simp)
  have hd : d ∈ X := hQX (by simp)
  obtain ⟨hab, hbc, hbd, hcd⟩ := quad_distinct hX ha hb hc hd hs hac had
  have hp := isOrth_perp hQ4 ho (p := a) (q := c) (r := b) (s := d) (by simp) (by simp) (by simp)
    (by simp) hac hab had (Ne.symm hbc) hcd hbd
  have h0 : a 0 + b 0 = c 0 + d 0 := by
    have := congrArg (fun v : ℝ² => v 0) hs; simpa using this
  have h1 : a 1 + b 1 = c 1 + d 1 := by
    have := congrArg (fun v : ℝ² => v 1) hs; simpa using this
  apply ne_sq_sum_ne_zero hac
  unfold Perp at hp
  have e0 : b 0 - d 0 = -(a 0 - c 0) := by linarith
  have e1 : b 1 - d 1 = -(a 1 - c 1) := by linarith
  rw [e0, e1] at hp
  linarith

theorem par_orth_disjoint {X : Finset ℝ²} (hX : NoAP3 X) : Disjoint (parSets X) (orthSets X) := by
  rw [Finset.disjoint_left]
  intro Q hP hO
  exact par_not_orth hX hP (mem_orthSets.mp hO).2.2

end OMA.Erdos827P32

#print axioms OMA.Erdos827P32.eight_mul_par_le_quads
#print axioms OMA.Erdos827P32.par_card_le_2830
#print axioms OMA.Erdos827P32.par_not_orth
#print axioms OMA.Erdos827P32.par_orth_disjoint


/-! ## Prover 41 addendum: orthocentric 4-sets have no parallel opposite sides -/
namespace OMA.Erdos827P41
open Finset EuclideanGeometry
open OMA.Erdos827P27 OMA.Erdos827P32

/-- Cross product of the segments x→y and b→c (zero iff parallel). -/
def Cross (x y b c : ℝ²) : ℝ := (x 0 - y 0) * (b 1 - c 1) - (x 1 - y 1) * (b 0 - c 0)

/-- Lagrange identity: |x-y|²·|b-c|² = dot² + cross². -/
lemma lagrange (x y b c : ℝ²) :
    ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2) * ((b 0 - c 0) ^ 2 + (b 1 - c 1) ^ 2) =
      ((x 0 - y 0) * (b 0 - c 0) + (x 1 - y 1) * (b 1 - c 1)) ^ 2 + (Cross x y b c) ^ 2 := by
  unfold Cross; ring

/-- Two nondegenerate segments that are perpendicular are not parallel. -/
theorem perp_not_parallel {x y b c : ℝ²} (hxy : x ≠ y) (hbc : b ≠ c) (hp : Perp x y b c) :
    Cross x y b c ≠ 0 := by
  intro hc
  have h1 := ne_sq_sum_ne_zero hxy
  have h2 := ne_sq_sum_ne_zero hbc
  have hl := lagrange x y b c
  unfold Perp at hp
  rw [hp, hc] at hl
  have : ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2) * ((b 0 - c 0) ^ 2 + (b 1 - c 1) ^ 2) = 0 := by
    rw [hl]; ring
  rcases mul_eq_zero.mp this with h | h
  · exact h1 h
  · exact h2 h

/-- **No parallel opposite sides in an orthocentric 4-set.** For any splitting of an orthocentric
Q into two pairs {p,q}, {r,s}, the segments pq and rs are not parallel. In particular an
orthocentric Q is never a trapezoid / parallelogram in any of its three pairings, so in the
segment-pair double count the parallel pairs (used by parallelograms and trapezoids) and the
perpendicular pairs (used by orthocentric 4-sets, three per set) are disjoint resources. -/
theorem orth_no_parallel {Q : Finset ℝ²} (hQ : Q.card = 4) (ho : IsOrth Q)
    {p q r s : ℝ²} (hp : p ∈ Q) (hq : q ∈ Q) (hr : r ∈ Q) (hs : s ∈ Q)
    (hpq : p ≠ q) (hpr : p ≠ r) (hps : p ≠ s) (hqr : q ≠ r) (hqs : q ≠ s) (hrs : r ≠ s) :
    Cross p q r s ≠ 0 :=
  perp_not_parallel hpq hrs (isOrth_perp hQ ho hp hq hr hs hpq hpr hps hqr hqs hrs)

/-- A parallelogram pairing (p - q = s - r, i.e. p + r = q + s) has parallel sides pq, rs. -/
theorem par_sides_parallel {p q r s : ℝ²} (h : p + r = q + s) : Cross p q r s = 0 := by
  have h0 : p 0 + r 0 = q 0 + s 0 := by have := congrArg (fun v : ℝ² => v 0) h; simpa using this
  have h1 : p 1 + r 1 = q 1 + s 1 := by have := congrArg (fun v : ℝ² => v 1) h; simpa using this
  unfold Cross
  have e0 : p 0 - q 0 = -(r 0 - s 0) := by linarith
  have e1 : p 1 - q 1 = -(r 1 - s 1) := by linarith
  rw [e0, e1]; ring

end OMA.Erdos827P41

#print axioms OMA.Erdos827P41.perp_not_parallel
#print axioms OMA.Erdos827P41.orth_no_parallel
#print axioms OMA.Erdos827P41.par_sides_parallel
