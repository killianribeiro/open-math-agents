import FormalConjectures.ErdosProblems.«827»
import Mathlib

namespace OMA.Erdos827P27
open Finset EuclideanGeometry
def NoAP3 (X : Finset ℝ²) : Prop := ∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ X, y + z = x + x → y = z
end OMA.Erdos827P27


/- ## Prover 41 addendum 2: two translation matchings force parallelogram corners -/
namespace OMA.Erdos827P41
open Finset EuclideanGeometry
open OMA.Erdos827P27
open Classical

/-- Points of X having a ±u partner in X. -/
noncomputable def cov (X : Finset ℝ²) (u : ℝ²) : Finset ℝ² := X.filter (fun x => x + u ∈ X ∨ x - u ∈ X)

/-- Corners: points x with x+a, x+b, x+a+b ∈ X for some a = ±v, b = ±w. -/
noncomputable def corners (X : Finset ℝ²) (v w : ℝ²) : Finset ℝ² :=
  X.filter (fun x => ∃ a b : ℝ², (a = v ∨ a = -v) ∧ (b = w ∨ b = -w) ∧
    x + a ∈ X ∧ x + b ∈ X ∧ x + a + b ∈ X)

noncomputable def part (X : Finset ℝ²) (u x : ℝ²) : ℝ² := if x + u ∈ X then x + u else x - u

lemma part_spec {X : Finset ℝ²} {u x : ℝ²} (h : x ∈ cov X u) :
    part X u x ∈ X ∧ (part X u x = x + u ∨ part X u x = x + -u) := by
  unfold cov at h; rw [mem_filter] at h
  unfold part
  by_cases h1 : x + u ∈ X
  · simp [h1]
  · simp only [h1, if_false]
    refine ⟨?_, Or.inr (sub_eq_add_neg x u)⟩
    rcases h.2 with h2 | h2
    · exact absurd h2 h1
    · exact h2

/-- a point z with z - x = ±u and x ∈ X lies in cov X u. -/
lemma mem_cov_of {X : Finset ℝ²} {u x z : ℝ²} (hx : x ∈ X) (hz : z ∈ X)
    (h : z = x + u ∨ z = x + -u) : z ∈ cov X u := by
  unfold cov; rw [mem_filter]; refine ⟨hz, ?_⟩
  rcases h with rfl | rfl
  · right; simpa using hx
  · left; simpa using hx

lemma two_ne {a b : ℝ²} (h : a + a = b + b) : a = b := by
  have h2 : (2:ℝ) • a = (2:ℝ) • b := by rw [two_smul, two_smul]; exact h
  exact smul_right_injective _ (by norm_num : (2:ℝ) ≠ 0) h2

/-- **Local rigidity.** A non-corner point of cov v ∩ cov w cannot have both its v-partner and
its w-partner in cov v ∩ cov w (else x would be the midpoint of x+a-b and x+b-a). -/
theorem not_both_partners {X : Finset ℝ²} (hX : NoAP3 X) {v w x a b : ℝ²}
    (hvw : v ≠ w) (hvw' : v ≠ -w) (ha : a = v ∨ a = -v) (hb : b = w ∨ b = -w)
    (hx : x ∈ X) (hxa : x + a ∈ X) (hxb : x + b ∈ X) (hnc : x + a + b ∉ X)
    (hp : x + a ∈ cov X w) (hq : x + b ∈ cov X v) : False := by
  have hab : a ≠ b := by
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact hvw
    · exact hvw'
    · intro h; apply hvw'; rw [← neg_neg v, h]
    · intro h; apply hvw; exact neg_inj.mp h
  unfold cov at hp hq; rw [mem_filter] at hp hq
  have e1 : x + a - b ∈ X := by
    rcases hb with rfl | rfl
    · rcases hp.2 with h | h
      · exact (hnc h).elim
      · exact h
    · rcases hp.2 with h | h
      · rw [sub_neg_eq_add]; exact h
      · exact (hnc (by rw [← sub_eq_add_neg]; exact h)).elim
  have e2 : x + b - a ∈ X := by
    rcases ha with rfl | rfl
    · rcases hq.2 with h | h
      · exact (hnc (by rw [add_right_comm]; exact h)).elim
      · exact h
    · rcases hq.2 with h | h
      · rw [sub_neg_eq_add]; exact h
      · exact (hnc (by rw [add_right_comm, ← sub_eq_add_neg]; exact h)).elim
  have hs : (x + a - b) + (x + b - a) = x + x := by abel
  have := hX x hx _ e1 _ e2 hs
  apply hab
  have h3 : a - b = b - a := by
    have e : x + a - b - x = x + b - a - x := by rw [this]
    rwa [show x + a - b - x = a - b by abel, show x + b - a - x = b - a by abel] at e
  have h4 : a + a = b + b := by
    have e : a - b + a + b = b - a + a + b := by rw [h3]
    rwa [show a - b + a + b = a + a by abel, show b - a + a + b = b + b by abel] at e
  exact two_ne h4

/-- **Corner count.** For a set without 3-APs and non-parallel-sign-distinct v, w (v ≠ ±w):
|D| - |corners| ≤ |X| - |D| where D = cov v ∩ cov w. With |cov u| = 2 t_u this gives
|corners| ≥ 4 t_v + 4 t_w - 3|X|. -/
theorem corner_count {X : Finset ℝ²} (hX : NoAP3 X) {v w : ℝ²} (hvw : v ≠ w) (hvw' : v ≠ -w) :
    2 * (cov X v ∩ cov X w).card ≤ X.card + (corners X v w).card := by
  set D := cov X v ∩ cov X w with hD
  have hCD : corners X v w ∩ D ⊆ corners X v w := inter_subset_left
  let f : ℝ² → ℝ² := fun x => if part X v x ∈ D then part X w x else part X v x
  have hmaps : ∀ x ∈ D \ corners X v w, f x ∈ X \ D := by
    intro x hx
    rw [mem_sdiff] at hx
    obtain ⟨hxD, hxc⟩ := hx
    rw [hD, mem_inter] at hxD
    have hxX : x ∈ X := (mem_filter.mp hxD.1).1
    obtain ⟨pv, hpv⟩ := part_spec hxD.1
    obtain ⟨pw, hpw⟩ := part_spec hxD.2
    have hnc : x + (part X v x - x) + (part X w x - x) ∉ X := by
      intro h; apply hxc; unfold corners; rw [mem_filter]
      refine ⟨hxX, _, _, ?_, ?_, ?_, ?_, h⟩
      · rcases hpv with h' | h' <;> [left; right] <;> rw [h'] <;> abel
      · rcases hpw with h' | h' <;> [left; right] <;> rw [h'] <;> abel
      · rw [show x + (part X v x - x) = part X v x by abel]; exact pv
      · rw [show x + (part X w x - x) = part X w x by abel]; exact pw
    have hva : part X v x - x = v ∨ part X v x - x = -v := by
      rcases hpv with h' | h' <;> [left; right] <;> rw [h'] <;> abel
    have hwb : part X w x - x = w ∨ part X w x - x = -w := by
      rcases hpw with h' | h' <;> [left; right] <;> rw [h'] <;> abel
    have e1 : x + (part X v x - x) = part X v x := by abel
    have e2 : x + (part X w x - x) = part X w x := by abel
    simp only [f]
    by_cases h1 : part X v x ∈ D
    · rw [if_pos h1, mem_sdiff]
      refine ⟨pw, fun h2 => ?_⟩
      rw [hD, mem_inter] at h1 h2
      exact not_both_partners hX hvw hvw' hva hwb hxX (by rw [e1]; exact pv) (by rw [e2]; exact pw)
        hnc (by rw [e1]; exact h1.2) (by rw [e2]; exact h2.1)
    · rw [if_neg h1, mem_sdiff]; exact ⟨pv, h1⟩
  have hinj : Set.InjOn f ((D \ corners X v w : Finset ℝ²) : Set ℝ²) := by
    intro x hx y hy hxy
    simp only [coe_sdiff, Set.mem_sdiff, mem_coe] at hx hy
    have hxD := hx.1; have hyD := hy.1
    rw [hD, mem_inter] at hxD hyD
    have hxX : x ∈ X := (mem_filter.mp hxD.1).1
    have hyX : y ∈ X := (mem_filter.mp hyD.1).1
    have hfx := hmaps x (mem_sdiff.mpr ⟨hx.1, hx.2⟩)
    have hfy := hmaps y (mem_sdiff.mpr ⟨hy.1, hy.2⟩)
    rw [mem_sdiff] at hfx hfy
    -- generic: two partners of the same z of the same type coincide or make an AP
    have same : ∀ u : ℝ², ∀ p q : ℝ², (p = x + u ∨ p = x + -u) → (q = y + u ∨ q = y + -u) →
        p = q → p ∈ X → x = y := by
      intro u p q hp hq hpq hpX
      rcases hp with hp | hp <;> rcases hq with hq | hq
      · exact add_right_cancel (hp.symm.trans (hpq.trans hq))
      · have h1 : p = y + -u := hpq.trans hq
        have e : x + y = p + p := by
          calc x + y = (x + u) + (y + -u) := by abel
            _ = p + p := by rw [← hp, ← h1]
        exact hX p hpX x hxX y hyX e
      · have h1 : p = y + u := hpq.trans hq
        have e : x + y = p + p := by
          calc x + y = (x + -u) + (y + u) := by abel
            _ = p + p := by rw [← hp, ← h1]
        exact hX p hpX x hxX y hyX e
      · exact add_right_cancel (hp.symm.trans (hpq.trans hq))
    have cross : ∀ p q : ℝ², (p = x + v ∨ p = x + -v) → (q = y + w ∨ q = y + -w) →
        p = q → p ∈ X → p ∉ D → False := by
      intro p q hp hq hpq hpX hpD
      apply hpD; rw [hD, mem_inter]
      exact ⟨mem_cov_of hxX hpX hp,
        mem_cov_of hyX hpX (hq.imp (fun h => hpq.trans h) (fun h => hpq.trans h))⟩
    have cross' : ∀ p q : ℝ², (p = x + w ∨ p = x + -w) → (q = y + v ∨ q = y + -v) →
        p = q → p ∈ X → p ∉ D → False := by
      intro p q hp hq hpq hpX hpD
      apply hpD; rw [hD, mem_inter]
      exact ⟨mem_cov_of hyX hpX (hq.imp (fun h => hpq.trans h) (fun h => hpq.trans h)),
        mem_cov_of hxX hpX hp⟩
    obtain ⟨-, hvx⟩ := part_spec hxD.1
    obtain ⟨-, hwx⟩ := part_spec hxD.2
    obtain ⟨-, hvy⟩ := part_spec hyD.1
    obtain ⟨-, hwy⟩ := part_spec hyD.2
    simp only [f] at hxy hfx hfy
    by_cases h1 : part X v x ∈ D <;> by_cases h2 : part X v y ∈ D
    · rw [if_pos h1] at hxy hfx; rw [if_pos h2] at hxy
      exact same w _ _ hwx hwy hxy hfx.1
    · rw [if_pos h1] at hxy hfx; rw [if_neg h2] at hxy
      exact (cross' _ _ hwx hvy hxy hfx.1 hfx.2).elim
    · rw [if_neg h1] at hxy hfx; rw [if_pos h2] at hxy
      exact (cross _ _ hvx hwy hxy hfx.1 hfx.2).elim
    · rw [if_neg h1] at hxy hfx; rw [if_neg h2] at hxy
      exact same v _ _ hvx hvy hxy hfx.1
  have h1 := card_le_card_of_injOn f hmaps hinj
  have hDX : D ⊆ X := fun x hx => (mem_filter.mp (mem_inter.mp hx).1).1
  have hcD : corners X v w ⊆ D := by
    intro x hx
    unfold corners at hx; rw [mem_filter] at hx
    obtain ⟨hxX, a, b, ha, hb, hxa, hxb, -⟩ := hx
    rw [hD, mem_inter]
    constructor
    · unfold cov; rw [mem_filter]; refine ⟨hxX, ?_⟩
      rcases ha with rfl | rfl
      · left; exact hxa
      · right; simpa [sub_eq_add_neg] using hxa
    · unfold cov; rw [mem_filter]; refine ⟨hxX, ?_⟩
      rcases hb with rfl | rfl
      · left; exact hxb
      · right; simpa [sub_eq_add_neg] using hxb
  rw [card_sdiff_of_subset hcD, card_sdiff_of_subset hDX] at h1
  have := card_le_card hcD
  have := card_le_card hDX
  omega

/-- Corollary in terms of the covers: 2(|cov v| + |cov w|) ≤ 3|X| + |corners|. -/
theorem corner_count' {X : Finset ℝ²} (hX : NoAP3 X) {v w : ℝ²} (hvw : v ≠ w) (hvw' : v ≠ -w) :
    2 * ((cov X v).card + (cov X w).card) ≤ 3 * X.card + (corners X v w).card := by
  have h := corner_count hX hvw hvw'
  have hu := card_union_add_card_inter (cov X v) (cov X w)
  have hsub : cov X v ∪ cov X w ⊆ X := union_subset (filter_subset _ _) (filter_subset _ _)
  have := card_le_card hsub
  omega

end OMA.Erdos827P41

#print axioms OMA.Erdos827P41.not_both_partners
#print axioms OMA.Erdos827P41.corner_count
#print axioms OMA.Erdos827P41.corner_count'
