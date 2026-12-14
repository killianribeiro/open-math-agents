import OMAReductions.R_Erdos827_erdos_827_variants_n_five_le_R1_H3_R3_H1_R1_H2_R1_H3_R2_H2_R2
import Mathlib

/-! Prover 16 (reusing prover 3): proof of H1 (edge fibre) of reduction n_five_le.R1.H3.R3.H1.R1.H2.R1.H3.R2.H2.R2.
The geometric helpers are copied from the merged R1.H1 proof (wip assembled file). -/

open Erdos827 EuclideanGeometry Finset

namespace OMA.Prover3H1

private theorem two_distances {a b c d e : ℝ²} {r s : ℝ}
    (hab : a ≠ b) (hcd : c ≠ d)
    (ha : dist c a = r) (hb : dist d a = r) (he : dist e a = r)
    (ha' : dist c b = s) (hb' : dist d b = s) (he' : dist e b = s) :
    e = c ∨ e = d :=
  eq_of_dist_eq_of_dist_eq_of_finrank_eq_two (by simp) hab hcd ha hb he ha' hb' he'

private theorem radius_unique_at_insert {E : Finset ℝ²} (hE : E.card = 2)
    {x : ℝ²} (hx : x ∉ E) {r s : ℝ}
    (h₁ : OnCircleOfRadius (insert x E) r) (h₂ : OnCircleOfRadius (insert x E) s) :
    r = s := by
  classical
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hE
  obtain ⟨c, hc⟩ := h₁
  obtain ⟨d, hd⟩ := h₂
  have hax : a ∈ (insert x {a, b} : Finset ℝ²) := by simp
  have hbx : b ∈ (insert x {a, b} : Finset ℝ²) := by simp
  have hxx : x ∈ (insert x {a, b} : Finset ℝ²) := by simp
  by_cases he : c = d
  · exact (hc x hxx).symm.trans (he ▸ hd x hxx)
  · exact False.elim (hx (by
      rcases two_distances he hab (hc a hax) (hc b hbx) (hc x hxx)
        (hd a hax) (hd b hbx) (hd x hxx) with h | h <;> simp [h]))

private theorem three_insert_impossible {X E : Finset ℝ²}
    (hX : NoFourConcyclic (X : Set ℝ²)) (hEX : E ⊆ X) (hE : E.card = 2)
    {x y z : ℝ²} (hxX : x ∈ X) (hyX : y ∈ X) (hzX : z ∈ X)
    (hx : x ∉ E) (hy : y ∉ E) (hz : z ∉ E)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) {r : ℝ}
    (h₁ : OnCircleOfRadius (insert x E) r) (h₂ : OnCircleOfRadius (insert y E) r)
    (h₃ : OnCircleOfRadius (insert z E) r) : False := by
  classical
  have centers_ne {u v c : ℝ²} (huX : u ∈ X) (hvX : v ∈ X)
      (hu : u ∉ E) (hv : v ∉ E) (huv : u ≠ v)
      (huc : ∀ w ∈ insert u E, dist w c = r)
      (hvc : ∀ w ∈ insert v E, dist w c = r) : False := by
    apply hX (↑(insert u (insert v E)) : Set ℝ²)
    · intro w hw
      obtain rfl | hw := Finset.mem_insert.mp (Finset.mem_coe.mp hw)
      · exact huX
      · obtain rfl | hw := Finset.mem_insert.mp hw
        · exact hvX
        · exact hEX hw
    · rw [Set.ncard_coe_finset, Finset.card_insert_of_notMem (by simp [huv, hu]),
        Finset.card_insert_of_notMem hv, hE]
    · refine ⟨c, r, ?_⟩
      intro w hw
      obtain rfl | hw := Finset.mem_insert.mp (Finset.mem_coe.mp hw)
      · exact huc _ (Finset.mem_insert_self ..)
      · exact hvc w hw
  obtain ⟨c, hc⟩ := h₁
  obtain ⟨d, hd⟩ := h₂
  obtain ⟨e, he⟩ := h₃
  have hcd : c ≠ d := fun hh => centers_ne hxX hyX hx hy hxy hc (hh ▸ hd)
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hE
  have ha (w : ℝ²) : a ∈ (insert w {a, b} : Finset ℝ²) := by simp
  have hb (w : ℝ²) : b ∈ (insert w {a, b} : Finset ℝ²) := by simp
  obtain h | h := two_distances hab hcd
    ((dist_comm _ _).trans (hc a (ha x))) ((dist_comm _ _).trans (hd a (ha y)))
    ((dist_comm _ _).trans (he a (ha z))) ((dist_comm _ _).trans (hc b (hb x)))
    ((dist_comm _ _).trans (hd b (hb y))) ((dist_comm _ _).trans (he b (hb z)))
  · exact centers_ne hxX hzX hx hz hxz hc (h ▸ he)
  · exact centers_ne hyX hzX hy hz hyz hd (h ▸ he)

private theorem radius_unique {T : Finset ℝ²} (hT : T.card = 3) {r s : ℝ}
    (hr : OnCircleOfRadius T r) (hs : OnCircleOfRadius T s) : r = s := by
  classical
  obtain ⟨p, hp⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
  have hE : (T.erase p).card = 2 := by
    have := Finset.card_erase_add_one hp
    omega
  exact radius_unique_at_insert hE (notMem_erase p T)
    (by simpa [insert_erase hp] using hr) (by simpa [insert_erase hp] using hs)


lemma tri_eq {T B : Finset ℝ²} (hT : T.card = 3) (hB : B.card = 2) (hBT : B ⊆ T) :
    ∃ x, x ∈ T ∧ x ∉ B ∧ T = insert x B := by
  classical
  have h1 : (T \ B).card = 1 := by
    have := card_sdiff_add_card_eq_card hBT; omega
  obtain ⟨x, hx⟩ := card_eq_one.mp h1
  have hxT : x ∈ T \ B := by rw [hx]; exact mem_singleton_self x
  refine ⟨x, (mem_sdiff.mp hxT).1, (mem_sdiff.mp hxT).2, ?_⟩
  rw [insert_eq, ← hx, sdiff_union_of_subset hBT]

open scoped Classical in
theorem H1_edge : ∀ (X : Finset ℝ²), X.card = 37 → InGeneralPosition (X : Set ℝ²) →
    ∀ B ∈ X.powersetCard 2, ((((X.powersetCard 3).filter (B ⊆ ·)) ×ˢ
      ((X.powersetCard 3).filter (B ⊆ ·))).filter (fun x => x.2 ≠ x.1 ∧
      ∃ r, OnCircleOfRadius x.1 r ∧ OnCircleOfRadius x.2 r)).card ≤ 34 := by
  intro X hX gp B hB
  obtain ⟨hBX, hB2⟩ := mem_powersetCard.mp hB
  set F := (X.powersetCard 3).filter (B ⊆ ·) with hFdef
  set S := ((F ×ˢ F).filter (fun x => x.2 ≠ x.1 ∧
      ∃ r, OnCircleOfRadius x.1 r ∧ OnCircleOfRadius x.2 r)) with hSdef
  have hF : F.card ≤ 35 := by
    have hsub : F ⊆ (X \ B).image (fun x => insert x B) := by
      intro T hT
      obtain ⟨hT3, hBT⟩ := mem_filter.mp hT
      obtain ⟨hTX, hTc⟩ := mem_powersetCard.mp hT3
      obtain ⟨x, hxT, hxB, rfl⟩ := tri_eq hTc hB2 hBT
      exact mem_image.mpr ⟨x, mem_sdiff.mpr ⟨hTX hxT, hxB⟩, rfl⟩
    have h2 : (X \ B).card = 35 := by
      have := card_sdiff_add_card_eq_card hBX; omega
    exact (card_le_card hsub).trans (card_image_le.trans h2.le)
  have hone : ∀ T ∈ F, (S.filter (fun x => x.1 = T)).card ≤ 1 := by
    intro T hT
    refine card_le_one.mpr ?_
    rintro ⟨T1, U⟩ hU ⟨T2, V⟩ hV
    simp only [hSdef, mem_filter, mem_product] at hU hV
    obtain ⟨⟨⟨-, hUF⟩, hUT, r, o1, o2⟩, hT1⟩ := hU
    obtain ⟨⟨⟨-, hVF⟩, hVT, s, p1, p2⟩, hT2⟩ := hV
    rw [hT1] at hUT o1
    rw [hT2] at hVT p1
    rw [hT1, hT2]
    by_contra hne
    have hUV : U ≠ V := fun h => hne (by rw [h])
    have mem3 : ∀ W ∈ F, W ⊆ X ∧ W.card = 3 ∧ B ⊆ W := fun W hW =>
      ⟨(mem_powersetCard.mp (mem_filter.mp hW).1).1, (mem_powersetCard.mp (mem_filter.mp hW).1).2,
        (mem_filter.mp hW).2⟩
    obtain ⟨tX, tc, tB⟩ := mem3 T hT
    obtain ⟨uX, uc, uB⟩ := mem3 U hUF
    obtain ⟨vX, vc, vB⟩ := mem3 V hVF
    have hrs : r = s := radius_unique tc o1 p1
    subst hrs
    obtain ⟨x, hxT, hxB, rfl⟩ := tri_eq tc hB2 tB
    obtain ⟨y, hyU, hyB, rfl⟩ := tri_eq uc hB2 uB
    obtain ⟨z, hzV, hzB, rfl⟩ := tri_eq vc hB2 vB
    exact three_insert_impossible gp.2 hBX hB2 (tX hxT) (uX hyU) (vX hzV) hxB hyB hzB
      (fun h => hUT (by rw [h])) (fun h => hVT (by rw [h])) (fun h => hUV (by rw [h])) o1 o2 p2
  have hS35 : S.card ≤ 35 := by
    have hmaps : ∀ x ∈ S, x.1 ∈ F := fun x hx => (mem_product.mp (mem_filter.mp hx).1).1
    rw [card_eq_sum_card_fiberwise hmaps]
    calc ∑ T ∈ F, (S.filter (fun x => x.1 = T)).card ≤ ∑ T ∈ F, 1 := sum_le_sum hone
      _ = F.card := by simp
      _ ≤ 35 := hF
  have heven : ((S.card : ℕ) : ZMod 2) = 0 := by
    rw [card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
    refine sum_involution (fun x _ => (x.2, x.1)) ?_ ?_ ?_ ?_
    · intro x _; decide
    · intro x hx _ h
      exact (mem_filter.mp hx).2.1 (congrArg Prod.snd h).symm |>.elim
    · intro x hx
      obtain ⟨hp, hne, r, o1, o2⟩ := mem_filter.mp hx
      obtain ⟨a1, a2⟩ := mem_product.mp hp
      exact mem_filter.mpr ⟨mem_product.mpr ⟨a2, a1⟩, Ne.symm hne, r, o2, o1⟩
    · intro x _; rfl
  rw [ZMod.natCast_eq_zero_iff_even] at heven
  obtain ⟨k, hk⟩ := heven
  omega

end OMA.Prover3H1


theorem OMA.solution : OMA.R_Erdos827_erdos_827_variants_n_five_le_R1_H3_R3_H1_R1_H2_R1_H3_R2_H2_R2.H1 := OMA.Prover3H1.H1_edge
