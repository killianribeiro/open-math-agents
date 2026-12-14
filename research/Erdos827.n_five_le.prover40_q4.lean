import FormalConjectures.ErdosProblems.«827»
import Mathlib

/-! # Prover 28. Built on a verbatim copy of prover 26's file (prover 21 skeleton + P26 integral bound), namespace renamed.
New material at the end: `EX_le_N19`, `N19_le_36_B19`, `H3_at_of_N19`, `H3_at_of_B19` (joint big-class/D bound),
and section `Kap` (centre-free class invariant, inverted tangent-line model). See research/p28/NOTES.md.

(Original header of prover 26:) Prover 26 (file built on a verbatim copy of prover 21 skeleton, renamed namespace; new material at the end)

Erdős 827 n_five_le, poor case, H3 of prover 16's split (prover 21): combinatorial skeleton

See research/p21/NOTES.md. Geometric helpers (radius uniqueness, the per-edge "at most one partner" bound)
are copied from the merged proof proofs/...R2.H2.R2.H1.lean (prover 3 / prover 16). -/

open Erdos827 EuclideanGeometry Finset

namespace OMA.Erdos827P40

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


open scoped Classical

/-- Ordered equal-radius pairs of distinct triples through the pair `B` (H3's summand). -/
noncomputable def pc (X B : Finset ℝ²) : ℕ := ((((X.powersetCard 3).filter (B ⊆ ·)) ×ˢ
    ((X.powersetCard 3).filter (B ⊆ ·))).filter (fun x => x.2 ≠ x.1 ∧
    ∃ r, OnCircleOfRadius x.1 r ∧ OnCircleOfRadius x.2 r)).card

/-- Class size `m_a(T)`: triples at `a` with the circumradius of `T` (T itself included). -/
noncomputable def cls (X : Finset ℝ²) (a : ℝ²) (T : Finset ℝ²) : Finset (Finset ℝ²) :=
  (X.powersetCard 3).filter (fun U => a ∈ U ∧ ∃ r, OnCircleOfRadius T r ∧ OnCircleOfRadius U r)

/-- Dense excess at a vertex (= ∑ over radius classes c at a of k_c (k_c - 12)^+). -/
noncomputable def EX (X : Finset ℝ²) (a : ℝ²) : ℕ :=
  ∑ T ∈ (X.powersetCard 3).filter (a ∈ ·), ((cls X a T).card - 12)

/-- Pair count at a vertex (= 2 D_a). -/
noncomputable def S (X : Finset ℝ²) (a : ℝ²) : ℕ := ∑ B ∈ (X.powersetCard 2).filter (a ∈ ·), pc X B

/-- Free ends at a vertex: ∑_{y ≠ a} (35 - pc {a,y}) = number of degree-1 incidences over all radius
classes at a (= 2 ∑_c P_c, P_c = number of path components of class c). -/
noncomputable def U (X : Finset ℝ²) (a : ℝ²) : ℕ :=
  ∑ B ∈ (X.powersetCard 2).filter (a ∈ ·), (35 - pc X B)

theorem pc_le_35_even (X : Finset ℝ²) (hX : X.card = 37) (gp : InGeneralPosition (X : Set ℝ²))
    (B : Finset ℝ²) (hB : B ∈ X.powersetCard 2) : pc X B ≤ 35 ∧ Even (pc X B) := by
  unfold pc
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
  exact ⟨hS35, heven⟩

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

/-- S_a + U_a = 1260 (each of the 36 pairs at a has pc ≤ 35). -/
theorem S_add_U (X : Finset ℝ²) (hX : X.card = 37) (gp : InGeneralPosition (X : Set ℝ²))
    (a : ℝ²) (ha : a ∈ X) : S X a + U X a = 1260 := by
  unfold S U
  rw [← Finset.sum_add_distrib,
    Finset.sum_congr rfl (fun B hB => Nat.add_sub_cancel' (pc_le_35_even X hX gp B (mem_filter.mp hB).1).1),
    Finset.sum_const, card_pairs_through X a ha, hX]
  rfl

/-- Parity: every pair at a has an odd number (≥ 1) of free ends, so U_a ≥ 36 (equivalently S_a ≤ 1224). -/
theorem U_ge_36 (X : Finset ℝ²) (hX : X.card = 37) (gp : InGeneralPosition (X : Set ℝ²))
    (a : ℝ²) (ha : a ∈ X) : 36 ≤ U X a := by
  unfold U
  calc 36 = ∑ B ∈ (X.powersetCard 2).filter (a ∈ ·), 1 := by
        rw [Finset.sum_const, card_pairs_through X a ha, hX]; rfl
    _ ≤ _ := Finset.sum_le_sum (fun B hB => by
        obtain ⟨h1, k, hk⟩ := pc_le_35_even X hX gp B (mem_filter.mp hB).1
        omega)

/-- H3's conclusion at a, exactly as in reductions/...R2.H2.R2.lean, is equivalent to
2·EX_a ≤ 503 + 21·U_a  (i.e. ∑_c k_c(k_c-12)^+ ≤ 251 + 21 ∑_c P_c). -/
theorem H3_at_iff (X : Finset ℝ²) (hX : X.card = 37) (gp : InGeneralPosition (X : Set ℝ²))
    (a : ℝ²) (ha : a ∈ X) :
    (2 * (∑ T ∈ (X.powersetCard 3).filter (a ∈ ·),
    (((X.powersetCard 3).filter (fun U => a ∈ U ∧
    ∃ r, OnCircleOfRadius T r ∧ OnCircleOfRadius U r)).card - 12)) +
    21 * (∑ B ∈ (X.powersetCard 2).filter (a ∈ ·), ((((X.powersetCard 3).filter (B ⊆ ·)) ×ˢ
    ((X.powersetCard 3).filter (B ⊆ ·))).filter (fun x => x.2 ≠ x.1 ∧
    ∃ r, OnCircleOfRadius x.1 r ∧ OnCircleOfRadius x.2 r)).card) ≤ 26963) ↔ 2 * EX X a ≤ 503 + 21 * U X a := by
  have h := S_add_U X hX gp a ha
  change 2 * EX X a + 21 * S X a ≤ 26963 ↔ _
  omega

theorem card_triples_at_le (X : Finset ℝ²) (hX : X.card = 37) (a : ℝ²) (ha : a ∈ X) :
    ((X.powersetCard 3).filter (a ∈ ·)).card ≤ 630 := by
  have hsub : (X.powersetCard 3).filter (a ∈ ·) ⊆ ((X.erase a).powersetCard 2).image (insert a) := by
    intro T hT
    obtain ⟨hT3, haT⟩ := mem_filter.mp hT
    obtain ⟨hTX, hTc⟩ := mem_powersetCard.mp hT3
    refine mem_image.mpr ⟨T.erase a, mem_powersetCard.mpr ⟨erase_subset_erase a hTX, ?_⟩, insert_erase haT⟩
    rw [card_erase_of_mem haT, hTc]
  calc _ ≤ _ := card_le_card hsub
    _ ≤ ((X.erase a).powersetCard 2).card := card_image_le
    _ = 630 := by rw [card_powersetCard, card_erase_of_mem ha, hX]; rfl

theorem cls_same {X : Finset ℝ²} {a : ℝ²} {T V W : Finset ℝ²} (hT : T.card = 3)
    (hV : V ∈ cls X a T) (hW : W ∈ cls X a T) :
    ∃ r, OnCircleOfRadius V r ∧ OnCircleOfRadius W r := by
  obtain ⟨-, -, r1, h1, hv⟩ := mem_filter.mp hV
  obtain ⟨-, -, r2, h2, hw⟩ := mem_filter.mp hW
  refine ⟨r1, hv, ?_⟩
  rw [radius_unique hT h1 h2]; exact hw

theorem pair_mem {X : Finset ℝ²} {a y : ℝ²} {V : Finset ℝ²} (hya : y ≠ a) (haV : a ∈ V) (hyV : y ∈ V)
    (hVX : V ⊆ X) : ({a, y} : Finset ℝ²) ∈ (X.powersetCard 2).filter (a ∈ ·) ∧ ({a, y} : Finset ℝ²) ⊆ V := by
  have hs : ({a, y} : Finset ℝ²) ⊆ V := by
    intro z hz
    rcases mem_insert.mp hz with h | h
    · rw [h]; exact haV
    · rw [mem_singleton.mp h]; exact hyV
  exact ⟨mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hs.trans hVX, card_pair (Ne.symm hya)⟩, by simp⟩, hs⟩

/-- (1) Matching-class bound. If no two equal-radius triples at a share an edge {a,y}
(every radius-class link at a is a matching), every class at a has at most 18 triples.
No general-position hypothesis is needed. -/
theorem cls_card_le_18 (X : Finset ℝ²) (hX : X.card = 37) (a : ℝ²) (ha : a ∈ X) (T : Finset ℝ²)
    (hT : T.card = 3) (hm : ∀ B ∈ (X.powersetCard 2).filter (a ∈ ·), pc X B = 0) :
    (cls X a T).card ≤ 18 := by
  set C := cls X a T with hC
  have mem3 : ∀ V ∈ C, V ∈ X.powersetCard 3 ∧ a ∈ V := fun V hV =>
    ⟨(mem_filter.mp hV).1, (mem_filter.mp hV).2.1⟩
  have hdisj : ∀ V ∈ C, ∀ W ∈ C, V ≠ W → Disjoint (V.erase a) (W.erase a) := by
    intro V hV W hW hVW
    rw [Finset.disjoint_left]
    intro y hyV hyW
    obtain ⟨hya, hyV'⟩ := mem_erase.mp hyV
    have hyW' := (mem_erase.mp hyW).2
    obtain ⟨hV3, haV⟩ := mem3 V hV
    obtain ⟨hW3, haW⟩ := mem3 W hW
    obtain ⟨hB, hsV⟩ := pair_mem hya haV hyV' (mem_powersetCard.mp hV3).1
    have hsW := (pair_mem hya haW hyW' (mem_powersetCard.mp hW3).1).2
    have h0 := hm _ hB
    unfold pc at h0
    rw [card_eq_zero, filter_eq_empty_iff] at h0
    have hx : (V, W) ∈ ((X.powersetCard 3).filter (({a, y} : Finset ℝ²) ⊆ ·)) ×ˢ
        ((X.powersetCard 3).filter (({a, y} : Finset ℝ²) ⊆ ·)) :=
      mem_product.mpr ⟨mem_filter.mpr ⟨hV3, hsV⟩, mem_filter.mpr ⟨hW3, hsW⟩⟩
    exact h0 hx ⟨Ne.symm hVW, cls_same (X := X) (a := a) (V := V) (W := W) hT hV hW⟩
  have hcard : ∀ V ∈ C, (V.erase a).card = 2 := fun V hV => by
    obtain ⟨hV3, haV⟩ := mem3 V hV
    rw [card_erase_of_mem haV, (mem_powersetCard.mp hV3).2]
  have hsub : C.biUnion (fun V => V.erase a) ⊆ X.erase a := by
    intro y hy
    obtain ⟨V, hV, hyV⟩ := mem_biUnion.mp hy
    exact erase_subset_erase a (mem_powersetCard.mp (mem3 V hV).1).1 hyV
  have h1 := card_biUnion hdisj
  have h2 := card_le_card hsub
  rw [card_erase_of_mem ha, hX, h1, sum_congr rfl hcard, sum_const, smul_eq_mul] at h2
  omega

/-- (3a) H3 holds at every vertex all of whose radius-class links are matchings
(2·EX_a ≤ 2·630·6 = 7560 and S_a = 0). -/
theorem H3_at_of_matching (X : Finset ℝ²) (hX : X.card = 37) (a : ℝ²) (ha : a ∈ X)
    (hm : ∀ B ∈ (X.powersetCard 2).filter (a ∈ ·), pc X B = 0) :
    2 * (∑ T ∈ (X.powersetCard 3).filter (a ∈ ·),
    (((X.powersetCard 3).filter (fun U => a ∈ U ∧
    ∃ r, OnCircleOfRadius T r ∧ OnCircleOfRadius U r)).card - 12)) +
    21 * (∑ B ∈ (X.powersetCard 2).filter (a ∈ ·), ((((X.powersetCard 3).filter (B ⊆ ·)) ×ˢ
    ((X.powersetCard 3).filter (B ⊆ ·))).filter (fun x => x.2 ≠ x.1 ∧
    ∃ r, OnCircleOfRadius x.1 r ∧ OnCircleOfRadius x.2 r)).card) ≤ 26963 := by
  change 2 * EX X a + 21 * S X a ≤ 26963
  have hS : S X a = 0 := Finset.sum_eq_zero hm
  have hE : EX X a ≤ 3780 := by
    unfold EX
    calc _ ≤ ∑ T ∈ (X.powersetCard 3).filter (a ∈ ·), 6 := Finset.sum_le_sum (fun T hT => by
          have := cls_card_le_18 X hX a ha T (mem_powersetCard.mp (mem_filter.mp hT).1).2 hm
          omega)
      _ ≤ 630 * 6 := by
          rw [sum_const, smul_eq_mul]; exact Nat.mul_le_mul_right _ (card_triples_at_le X hX a ha)
  omega

theorem pairs_at_eq (X : Finset ℝ²) (a : ℝ²) (ha : a ∈ X) :
    (X.powersetCard 2).filter (a ∈ ·) = (X.erase a).image (fun y => ({a, y} : Finset ℝ²)) := by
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

theorem pair_inj (a : ℝ²) : Set.InjOn (fun y => ({a, y} : Finset ℝ²)) {y | y ≠ a} := by
  intro y hy z hz hyz
  have hy' : y ≠ a := hy
  have hmem : y ∈ ({a, z} : Finset ℝ²) := by
    have h0 : y ∈ ({a, y} : Finset ℝ²) := by simp
    simpa [hyz] using h0
  rcases Finset.mem_insert.mp hmem with h | h
  · exact absurd h hy'
  · exact Finset.mem_singleton.mp h

/-- S_a = ∑_{y ≠ a} pc {a,y}. -/
theorem S_eq_sum_y (X : Finset ℝ²) (a : ℝ²) (ha : a ∈ X) :
    S X a = ∑ y ∈ X.erase a, pc X {a, y} := by
  unfold S
  rw [pairs_at_eq X a ha, sum_image]
  intro y hy z hz hyz
  exact pair_inj a (mem_erase.mp hy).1 (mem_erase.mp hz).1 hyz

/-- (1') Incidence bound for one class. For any triple T at a with class C = cls X a T:
4·|C| ≤ S_a + 72, i.e. the class alone forces ≥ 2|C| - 36 mirror incidences (D_a ≥ 2k - 36).
No general-position hypothesis is needed. -/
theorem four_cls_le_S (X : Finset ℝ²) (hX : X.card = 37) (a : ℝ²) (ha : a ∈ X) (T : Finset ℝ²)
    (hT : T.card = 3) : 4 * (cls X a T).card ≤ S X a + 72 := by
  set C := cls X a T with hC
  have mem3 : ∀ V ∈ C, V ∈ X.powersetCard 3 ∧ a ∈ V := fun V hV =>
    ⟨(mem_filter.mp hV).1, (mem_filter.mp hV).2.1⟩
  -- degree of y in the class link
  have hdeg : ∀ y ∈ X.erase a, (C.filter (y ∈ ·)).card * (C.filter (y ∈ ·)).card -
      (C.filter (y ∈ ·)).card ≤ pc X {a, y} := by
    intro y hy
    obtain ⟨hya, -⟩ := mem_erase.mp hy
    rw [← Finset.offDiag_card]
    unfold pc
    apply card_le_card
    intro x hx
    obtain ⟨h1, h2, h12⟩ := Finset.mem_offDiag.mp hx
    obtain ⟨h1C, hy1⟩ := mem_filter.mp h1
    obtain ⟨h2C, hy2⟩ := mem_filter.mp h2
    obtain ⟨h13, ha1⟩ := mem3 _ h1C
    obtain ⟨h23, ha2⟩ := mem3 _ h2C
    have s1 := (pair_mem hya ha1 hy1 (mem_powersetCard.mp h13).1).2
    have s2 := (pair_mem hya ha2 hy2 (mem_powersetCard.mp h23).1).2
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_filter.mpr ⟨h13, s1⟩, mem_filter.mpr ⟨h23, s2⟩⟩,
      Ne.symm h12, cls_same (X := X) (a := a) hT h1C h2C⟩
  have hsumdeg : ∑ y ∈ X.erase a, (C.filter (y ∈ ·)).card = 2 * C.card := by
    simp_rw [card_eq_sum_ones, sum_filter]
    rw [sum_comm, mul_sum]
    refine sum_congr rfl (fun V hV => ?_)
    obtain ⟨hV3, haV⟩ := mem3 V hV
    rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
    have : (X.erase a).filter (· ∈ V) = V.erase a := by
      ext z; simp only [mem_filter, mem_erase]
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, (mem_powersetCard.mp hV3).1 h.2⟩, h.2⟩⟩
    rw [this, card_erase_of_mem haV, (mem_powersetCard.mp hV3).2]
    norm_num
  have hpt : ∀ y ∈ X.erase a, 2 * (C.filter (y ∈ ·)).card ≤ pc X {a, y} + 2 := by
    intro y hy
    have h := hdeg y hy
    generalize (C.filter (y ∈ ·)).card = d at h ⊢
    rcases Nat.lt_or_ge d 3 with hd | hd
    · interval_cases d <;> omega
    · have : 3 * d ≤ d * d := Nat.mul_le_mul_right d hd
      omega
  have hsum := Finset.sum_le_sum hpt
  rw [← mul_sum, hsumdeg, sum_add_distrib, ← S_eq_sum_y X a ha, sum_const, card_erase_of_mem ha, hX,
    smul_eq_mul] at hsum
  omega

/-- Number of class-mates of T sharing an edge {a,y} with T (y ∈ T \ {a}); = degree data of the class link. -/
noncomputable def nbr (X : Finset ℝ²) (a : ℝ²) (T : Finset ℝ²) : ℕ :=
  ∑ y ∈ T.erase a, ((X.powersetCard 3).filter (fun V => ({a, y} : Finset ℝ²) ⊆ V ∧ V ≠ T ∧
    ∃ r, OnCircleOfRadius T r ∧ OnCircleOfRadius V r)).card

theorem card_filter_prod {α : Type*} (s t : Finset α) (p : α × α → Prop) [DecidablePred p] :
    ((s ×ˢ t).filter p).card = ∑ x ∈ s, (t.filter (fun y => p (x, y))).card := by
  rw [card_eq_sum_ones, sum_filter, sum_product]
  refine sum_congr rfl (fun x _ => ?_)
  rw [card_eq_sum_ones, sum_filter]

/-- S_a = ∑_{T ∋ a} nbr(T): the pair count at a, regrouped by triples (hence by radius classes). -/
theorem S_eq_sum_nbr (X : Finset ℝ²) (a : ℝ²) (ha : a ∈ X) :
    S X a = ∑ T ∈ (X.powersetCard 3).filter (a ∈ ·), nbr X a T := by
  rw [S_eq_sum_y X a ha]
  unfold pc nbr
  simp only [card_filter_prod]
  set g : ℝ² → Finset ℝ² → ℕ := fun y T => ((X.powersetCard 3).filter (fun V => ({a, y} : Finset ℝ²) ⊆ V ∧
    V ≠ T ∧ ∃ r, OnCircleOfRadius T r ∧ OnCircleOfRadius V r)).card with hg
  have lhs : ∀ y ∈ X.erase a, (∑ T ∈ (X.powersetCard 3).filter (({a, y} : Finset ℝ²) ⊆ ·),
      (((X.powersetCard 3).filter (({a, y} : Finset ℝ²) ⊆ ·)).filter (fun V => (T, V).2 ≠ (T, V).1 ∧
      ∃ r, OnCircleOfRadius (T, V).1 r ∧ OnCircleOfRadius (T, V).2 r)).card) =
      ∑ T ∈ X.powersetCard 3, if ({a, y} : Finset ℝ²) ⊆ T then g y T else 0 := by
    intro y _
    rw [sum_filter]
    refine sum_congr rfl (fun T _ => ?_)
    split_ifs
    · rw [hg, filter_filter]
    · rfl
  rw [sum_congr rfl lhs, sum_comm, sum_filter]
  refine sum_congr rfl (fun T hT => ?_)
  have hTX := (mem_powersetCard.mp hT).1
  split_ifs with haT
  · rw [← sum_filter]
    have : (X.erase a).filter (fun y => ({a, y} : Finset ℝ²) ⊆ T) = T.erase a := by
      ext z
      simp only [mem_filter, mem_erase, insert_subset_iff, singleton_subset_iff]
      exact ⟨fun h => ⟨h.1.1, h.2.2⟩, fun h => ⟨⟨h.1, hTX h.2⟩, haT, h.2⟩⟩
    rw [this]
  · refine sum_eq_zero (fun y _ => ?_)
    rw [if_neg]
    intro h; exact haT (h (by simp))

/-- In general position every triple at a has at most one equal-radius class-mate across each of its two
edges through a, so nbr(T) ≤ 2 (the class links have maximum degree ≤ 2). -/
theorem nbr_le_two (X : Finset ℝ²) (gp : InGeneralPosition (X : Set ℝ²)) (a : ℝ²) (T : Finset ℝ²)
    (hT : T ∈ X.powersetCard 3) (haT : a ∈ T) : nbr X a T ≤ 2 := by
  obtain ⟨hTX, hT3⟩ := mem_powersetCard.mp hT
  have hone : ∀ y ∈ T.erase a, ((X.powersetCard 3).filter (fun V => ({a, y} : Finset ℝ²) ⊆ V ∧ V ≠ T ∧
      ∃ r, OnCircleOfRadius T r ∧ OnCircleOfRadius V r)).card ≤ 1 := by
    intro y hy
    obtain ⟨hya, hyT⟩ := mem_erase.mp hy
    have hB2 : ({a, y} : Finset ℝ²).card = 2 := card_pair (Ne.symm hya)
    have hBT : ({a, y} : Finset ℝ²) ⊆ T := (pair_mem hya haT hyT hTX).2
    have hBX : ({a, y} : Finset ℝ²) ⊆ X := hBT.trans hTX
    refine card_le_one.mpr (fun V hV W hW => ?_)
    obtain ⟨hV3, hBV, hVT, r, o1, o2⟩ := mem_filter.mp hV
    obtain ⟨hW3, hBW, hWT, s, p1, p2⟩ := mem_filter.mp hW
    by_contra hVW
    have hrs : r = s := radius_unique hT3 o1 p1
    subst hrs
    obtain ⟨vX, vc⟩ := mem_powersetCard.mp hV3
    obtain ⟨wX, wc⟩ := mem_powersetCard.mp hW3
    obtain ⟨x, hxT, hxB, rfl⟩ := tri_eq hT3 hB2 hBT
    obtain ⟨z, hzV, hzB, rfl⟩ := tri_eq vc hB2 hBV
    obtain ⟨w, hwW, hwB, rfl⟩ := tri_eq wc hB2 hBW
    exact three_insert_impossible gp.2 hBX hB2 (hTX hxT) (vX hzV) (wX hwW) hxB hzB hwB
      (fun h => hVT (by rw [h])) (fun h => hWT (by rw [h])) (fun h => hVW (by rw [h])) o1 o2 p2
  unfold nbr
  calc _ ≤ ∑ y ∈ T.erase a, 1 := sum_le_sum hone
    _ = 2 := by rw [sum_const, card_erase_of_mem haT, hT3]; rfl

/-- (2) Class-local form of H3. H3's conclusion at a (verbatim) is equivalent to
∑_{T ∋ a} (2·(m_a(T) - 12) + 21·nbr(T)) ≤ 26963. Grouping by radius classes c (size k_c, path count P_c):
∑_{T∈c} nbr(T) = 2(k_c - P_c) by nbr_le_two, so this is ∑_c [k_c(k_c-12)^+ - 21 P_c] ≤ 251 (P19's form). -/
theorem H3_at_iff_triples (X : Finset ℝ²) (a : ℝ²) (ha : a ∈ X) :
    (2 * (∑ T ∈ (X.powersetCard 3).filter (a ∈ ·),
    (((X.powersetCard 3).filter (fun U => a ∈ U ∧
    ∃ r, OnCircleOfRadius T r ∧ OnCircleOfRadius U r)).card - 12)) +
    21 * (∑ B ∈ (X.powersetCard 2).filter (a ∈ ·), ((((X.powersetCard 3).filter (B ⊆ ·)) ×ˢ
    ((X.powersetCard 3).filter (B ⊆ ·))).filter (fun x => x.2 ≠ x.1 ∧
    ∃ r, OnCircleOfRadius x.1 r ∧ OnCircleOfRadius x.2 r)).card) ≤ 26963) ↔ ∑ T ∈ (X.powersetCard 3).filter (a ∈ ·), (2 * ((cls X a T).card - 12) + 21 * nbr X a T)
      ≤ 26963 := by
  change 2 * EX X a + 21 * S X a ≤ 26963 ↔ _
  rw [S_eq_sum_nbr X a ha, sum_add_distrib, ← mul_sum, ← mul_sum]
  rfl

/-- (1, class-local) A radius class at a whose link is a matching (no member shares an edge {a,y} with a
class-mate) has at most 18 triples. -/
theorem cls_card_le_18_of_nbr (X : Finset ℝ²) (hX : X.card = 37) (a : ℝ²) (ha : a ∈ X) (T : Finset ℝ²)
    (hT : T.card = 3) (hm : ∀ V ∈ cls X a T, nbr X a V = 0) : (cls X a T).card ≤ 18 := by
  set C := cls X a T with hC
  have mem3 : ∀ V ∈ C, V ∈ X.powersetCard 3 ∧ a ∈ V := fun V hV =>
    ⟨(mem_filter.mp hV).1, (mem_filter.mp hV).2.1⟩
  have hdisj : ∀ V ∈ C, ∀ W ∈ C, V ≠ W → Disjoint (V.erase a) (W.erase a) := by
    intro V hV W hW hVW
    rw [Finset.disjoint_left]
    intro y hyV hyW
    have hyW' := (mem_erase.mp hyW).2
    obtain ⟨hW3, haW⟩ := mem3 W hW
    have hsW := (pair_mem (mem_erase.mp hyV).1 haW hyW' (mem_powersetCard.mp hW3).1).2
    have h0 := hm V hV
    unfold nbr at h0
    rw [sum_eq_zero_iff] at h0
    have h1 := h0 y hyV
    rw [card_eq_zero, filter_eq_empty_iff] at h1
    exact h1 hW3 ⟨hsW, hVW.symm, cls_same (X := X) (a := a) (V := V) (W := W) hT hV hW⟩
  have hcard : ∀ V ∈ C, (V.erase a).card = 2 := fun V hV => by
    obtain ⟨hV3, haV⟩ := mem3 V hV
    rw [card_erase_of_mem haV, (mem_powersetCard.mp hV3).2]
  have hsub : C.biUnion (fun V => V.erase a) ⊆ X.erase a := by
    intro y hy
    obtain ⟨V, hV, hyV⟩ := mem_biUnion.mp hy
    exact erase_subset_erase a (mem_powersetCard.mp (mem3 V hV).1).1 hyV
  have h1 := card_biUnion hdisj
  have h2 := card_le_card hsub
  rw [card_erase_of_mem ha, hX, h1, sum_congr rfl hcard, sum_const, smul_eq_mul] at h2
  omega

/-- A triple at a is "harmless" if its class is sparse (≤ 12) or its class link is a matching. -/
def Harmless (X : Finset ℝ²) (a : ℝ²) (T : Finset ℝ²) : Prop :=
  (cls X a T).card ≤ 12 ∨ ∀ V ∈ cls X a T, nbr X a V = 0

/-- (3) H3 at a holds as soon as the dense NON-matching classes at a carry little excess:
∑ over triples T at a in such classes of 2·(m_a(T) - 12) ≤ 503, i.e. ∑_{bad classes c} k_c(k_c - 12) ≤ 251.
In particular H3 holds at a if every dense (≥13) class at a is a matching; or if at most one dense class is
not a matching and it has ≤ 22 triples; or at most two, each ≤ 18; or at most three, each ≤ 16. -/
theorem H3_at_of_bad_excess_le (X : Finset ℝ²) (hX : X.card = 37) (gp : InGeneralPosition (X : Set ℝ²))
    (a : ℝ²) (ha : a ∈ X)
    (h : ∑ T ∈ ((X.powersetCard 3).filter (a ∈ ·)).filter (fun T => ¬ Harmless X a T),
      2 * ((cls X a T).card - 12) ≤ 503) :
    2 * (∑ T ∈ (X.powersetCard 3).filter (a ∈ ·),
    (((X.powersetCard 3).filter (fun U => a ∈ U ∧
    ∃ r, OnCircleOfRadius T r ∧ OnCircleOfRadius U r)).card - 12)) +
    21 * (∑ B ∈ (X.powersetCard 2).filter (a ∈ ·), ((((X.powersetCard 3).filter (B ⊆ ·)) ×ˢ
    ((X.powersetCard 3).filter (B ⊆ ·))).filter (fun x => x.2 ≠ x.1 ∧
    ∃ r, OnCircleOfRadius x.1 r ∧ OnCircleOfRadius x.2 r)).card) ≤ 26963 := by
  rw [H3_at_iff_triples X a ha]
  set A := (X.powersetCard 3).filter (a ∈ ·) with hA
  have hgood : ∀ T ∈ A.filter (fun T => Harmless X a T),
      2 * ((cls X a T).card - 12) + 21 * nbr X a T ≤ 42 := by
    intro T hT
    obtain ⟨hTA, hH⟩ := mem_filter.mp hT
    obtain ⟨hT3, haT⟩ := mem_filter.mp hTA
    have hnb := nbr_le_two X gp a T hT3 haT
    have hT3c := (mem_powersetCard.mp hT3).2
    rcases hH with h12 | hm
    · omega
    · have h18 := cls_card_le_18_of_nbr X hX a ha T hT3c hm
      by_cases hTC : T ∈ cls X a T
      · have := hm T hTC
        omega
      · have hempty : cls X a T = ∅ := by
          refine eq_empty_of_forall_notMem (fun V hV => hTC ?_)
          obtain ⟨-, -, r, h1, -⟩ := mem_filter.mp hV
          exact mem_filter.mpr ⟨hT3, haT, r, h1, h1⟩
        rw [hempty, card_empty]
        omega
  have hbad : ∀ T ∈ A.filter (fun T => ¬ Harmless X a T),
      2 * ((cls X a T).card - 12) + 21 * nbr X a T ≤ 2 * ((cls X a T).card - 12) + 42 := by
    intro T hT
    obtain ⟨hTA, -⟩ := mem_filter.mp hT
    obtain ⟨hT3, haT⟩ := mem_filter.mp hTA
    have := nbr_le_two X gp a T hT3 haT
    omega
  rw [← sum_filter_add_sum_filter_not A (fun T => Harmless X a T)]
  have e1 := sum_le_sum hgood
  have e2 : ∑ T ∈ A.filter (fun T => ¬ Harmless X a T), (2 * ((cls X a T).card - 12) + 21 * nbr X a T) ≤
      ∑ T ∈ A.filter (fun T => ¬ Harmless X a T), 2 * ((cls X a T).card - 12) +
      (A.filter (fun T => ¬ Harmless X a T)).card * 42 := by
    calc _ ≤ _ := sum_le_sum hbad
      _ = _ := by rw [sum_add_distrib, sum_const, smul_eq_mul]
  rw [sum_const, smul_eq_mul] at e1
  have hc := card_triples_at_le X hX a ha
  rw [← hA] at hc
  have hsplit : (A.filter (fun T => Harmless X a T)).card + (A.filter (fun T => ¬ Harmless X a T)).card
      = A.card := by
    rw [card_eq_sum_ones (A.filter _), card_eq_sum_ones (A.filter _), card_eq_sum_ones A]
    exact sum_filter_add_sum_filter_not A _ _
  omega

theorem cls_eq {X : Finset ℝ²} {a : ℝ²} {T V : Finset ℝ²} (hT : T.card = 3) (hV3 : V.card = 3)
    (hV : V ∈ cls X a T) : cls X a V = cls X a T := by
  obtain ⟨-, -, r1, h1, hv⟩ := mem_filter.mp hV
  ext U
  simp only [cls, mem_filter]
  constructor
  · rintro ⟨hU, haU, r, hr, hu⟩
    have := radius_unique hV3 hv hr
    subst this
    exact ⟨hU, haU, r1, h1, hu⟩
  · rintro ⟨hU, haU, r, hr, hu⟩
    have := radius_unique hT h1 hr
    subst this
    exact ⟨hU, haU, r1, hv, hu⟩

theorem fiber_eq {X : Finset ℝ²} {a : ℝ²} {T0 : Finset ℝ²} (hT0 : T0.card = 3)
    (hne : (cls X a T0).Nonempty) :
    ((X.powersetCard 3).filter (a ∈ ·)).filter (fun T => cls X a T = cls X a T0) = cls X a T0 := by
  ext T
  simp only [mem_filter]
  constructor
  · rintro ⟨⟨hT3, haT⟩, hTC⟩
    obtain ⟨V, hV⟩ := hne
    rw [← hTC] at hV
    obtain ⟨-, -, r, h1, -⟩ := mem_filter.mp hV
    have : T ∈ cls X a T := mem_filter.mpr ⟨hT3, haT, r, h1, h1⟩
    rw [hTC] at this
    exact this
  · intro hT
    obtain ⟨hT3, haT, -⟩ := mem_filter.mp hT
    exact ⟨⟨hT3, haT⟩, cls_eq hT0 (mem_powersetCard.mp hT3).2 hT⟩

theorem deg_le_two {X : Finset ℝ²} (gp : InGeneralPosition (X : Set ℝ²)) {a y : ℝ²} {T0 : Finset ℝ²}
    (hT0 : T0.card = 3) (hya : y ≠ a) :
    ((cls X a T0).filter (y ∈ ·)).card ≤ 2 := by
  by_contra hlt
  push Not at hlt
  obtain ⟨V1, h1, V2, h2, V3, h3, h12, h13, h23⟩ := Finset.two_lt_card.mp hlt
  have hB2 : ({a, y} : Finset ℝ²).card = 2 := card_pair (Ne.symm hya)
  obtain ⟨c1, y1⟩ := mem_filter.mp h1
  obtain ⟨c2, y2⟩ := mem_filter.mp h2
  obtain ⟨c3, y3⟩ := mem_filter.mp h3
  obtain ⟨m1, a1, r1, t1, o1⟩ := mem_filter.mp c1
  obtain ⟨m2, a2, r2, t2, o2⟩ := mem_filter.mp c2
  obtain ⟨m3, a3, r3, t3, o3⟩ := mem_filter.mp c3
  have e2 := radius_unique hT0 t1 t2
  have e3 := radius_unique hT0 t1 t3
  subst e2; subst e3
  obtain ⟨v1X, v1c⟩ := mem_powersetCard.mp m1
  obtain ⟨v2X, v2c⟩ := mem_powersetCard.mp m2
  obtain ⟨v3X, v3c⟩ := mem_powersetCard.mp m3
  have s1 := (pair_mem hya a1 y1 v1X).2
  have s2 := (pair_mem hya a2 y2 v2X).2
  have s3 := (pair_mem hya a3 y3 v3X).2
  have hBX : ({a, y} : Finset ℝ²) ⊆ X := s1.trans v1X
  obtain ⟨x, hx1, hxB, rfl⟩ := tri_eq v1c hB2 s1
  obtain ⟨z, hz2, hzB, rfl⟩ := tri_eq v2c hB2 s2
  obtain ⟨w, hw3, hwB, rfl⟩ := tri_eq v3c hB2 s3
  exact three_insert_impossible gp.2 hBX hB2 (v1X hx1) (v2X hz2) (v3X hw3) hxB hzB hwB
    (fun h => h12 (by rw [h])) (fun h => h13 (by rw [h])) (fun h => h23 (by rw [h])) o1 o2 o3

theorem sum_deg_cls (X : Finset ℝ²) (a : ℝ²) (T0 : Finset ℝ²) :
    ∑ y ∈ X.erase a, ((cls X a T0).filter (y ∈ ·)).card = 2 * (cls X a T0).card := by
  set C := cls X a T0
  have mem3 : ∀ V ∈ C, V ∈ X.powersetCard 3 ∧ a ∈ V := fun V hV =>
    ⟨(mem_filter.mp hV).1, (mem_filter.mp hV).2.1⟩
  simp_rw [card_eq_sum_ones, sum_filter]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl (fun V hV => ?_)
  obtain ⟨hV3, haV⟩ := mem3 V hV
  rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
  have : (X.erase a).filter (· ∈ V) = V.erase a := by
    ext z; simp only [mem_filter, mem_erase]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, (mem_powersetCard.mp hV3).1 h.2⟩, h.2⟩⟩
  rw [this, card_erase_of_mem haV, (mem_powersetCard.mp hV3).2]
  norm_num

/-- In general position every radius class at a has at most 36 triples. -/
theorem cls_card_le_36 (X : Finset ℝ²) (gp : InGeneralPosition (X : Set ℝ²)) (a : ℝ²) (ha : a ∈ X)
    (hX : X.card = 37) (T0 : Finset ℝ²) (hT0 : T0.card = 3) : (cls X a T0).card ≤ 36 := by
  have h := sum_deg_cls X a T0
  have h2 : ∑ y ∈ X.erase a, ((cls X a T0).filter (y ∈ ·)).card ≤ ∑ y ∈ X.erase a, 2 :=
    sum_le_sum (fun y hy => deg_le_two gp hT0 (mem_erase.mp hy).1)
  rw [sum_const, card_erase_of_mem ha, hX, smul_eq_mul] at h2
  omega

/-- Class-local incidence bound: the members of one class C have ∑_{T∈C} nbr(T) ≥ 4|C| - 72. -/
theorem cls_nbr_ge (X : Finset ℝ²) (hX : X.card = 37) (a : ℝ²) (ha : a ∈ X) (T0 : Finset ℝ²)
    (hT0 : T0.card = 3) : 4 * (cls X a T0).card ≤ (∑ T ∈ cls X a T0, nbr X a T) + 72 := by
  set C := cls X a T0 with hC
  set d : ℝ² → ℕ := fun y => (C.filter (y ∈ ·)).card with hd
  have mem3 : ∀ V ∈ C, V ∈ X.powersetCard 3 ∧ a ∈ V := fun V hV =>
    ⟨(mem_filter.mp hV).1, (mem_filter.mp hV).2.1⟩
  -- nbr(T) ≥ ∑_{y ∈ T \ a} (d y - 1)
  have hloc : ∀ T ∈ C, ∑ y ∈ X.erase a, (if y ∈ T then d y - 1 else 0) ≤ nbr X a T := by
    intro T hT
    obtain ⟨hT3, haT⟩ := mem3 T hT
    have hTX := (mem_powersetCard.mp hT3).1
    rw [← sum_filter]
    have : (X.erase a).filter (· ∈ T) = T.erase a := by
      ext z; simp only [mem_filter, mem_erase]
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, hTX h.2⟩, h.2⟩⟩
    rw [this]
    unfold nbr
    refine sum_le_sum (fun y hy => ?_)
    obtain ⟨hya, hyT⟩ := mem_erase.mp hy
    have hTd : T ∈ C.filter (y ∈ ·) := mem_filter.mpr ⟨hT, hyT⟩
    rw [hd]
    simp only
    rw [← card_erase_of_mem hTd]
    apply card_le_card
    intro V hV
    obtain ⟨hVT, hV'⟩ := mem_erase.mp hV
    obtain ⟨hVC, hyV⟩ := mem_filter.mp hV'
    obtain ⟨hV3, haV⟩ := mem3 V hVC
    exact mem_filter.mpr ⟨hV3, (pair_mem hya haV hyV (mem_powersetCard.mp hV3).1).2, hVT,
      cls_same (X := X) (a := a) hT0 hT hVC⟩
  have hswap : ∑ T ∈ C, ∑ y ∈ X.erase a, (if y ∈ T then d y - 1 else 0) =
      ∑ y ∈ X.erase a, d y * (d y - 1) := by
    rw [sum_comm]
    refine sum_congr rfl (fun y _ => ?_)
    rw [← sum_filter, sum_const, smul_eq_mul]
  have hpt : ∀ y ∈ X.erase a, 2 * d y ≤ d y * (d y - 1) + 2 := by
    intro y _
    generalize d y = e
    rcases Nat.lt_or_ge e 3 with he | he
    · interval_cases e <;> omega
    · have : 3 * e ≤ e * e := Nat.mul_le_mul_right e he
      have : e * (e - 1) = e * e - e := by rw [Nat.mul_sub, mul_one]
      omega
  have hsum := sum_le_sum hpt
  rw [← mul_sum, sum_deg_cls X a T0, sum_add_distrib, sum_const, card_erase_of_mem ha, hX,
    smul_eq_mul] at hsum
  have := sum_le_sum hloc
  rw [hswap] at this
  have hcC : (cls X a T0).card = C.card := by rw [hC]
  omega

theorem arith_k (k s : ℕ) (hk : k ≤ 36) (hs : 4 * k ≤ s + 72) : k * (k - 12) ≤ 6 * k + 9 * s := by
  rcases Nat.lt_or_ge k 12 with h | h
  · rw [Nat.sub_eq_zero_of_le h.le]; omega
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.add_sub_cancel_left]
    nlinarith

/-- EX_a ≤ 6·630 + 9·S_a in general position (Lagrangian bound: k(k-12)^+ ≤ 6k + 9(4k-72)^+ for k ≤ 36). -/
theorem EX_le_S (X : Finset ℝ²) (hX : X.card = 37) (gp : InGeneralPosition (X : Set ℝ²))
    (a : ℝ²) (ha : a ∈ X) : EX X a ≤ 3780 + 9 * S X a := by
  set A := (X.powersetCard 3).filter (a ∈ ·) with hA
  have key : ∑ T ∈ A, ((cls X a T).card - 12) ≤ ∑ T ∈ A, (6 + 9 * nbr X a T) := by
    rw [← sum_fiberwise_of_maps_to (s := A) (t := A.image (cls X a)) (g := fun T => cls X a T)
      (fun T hT => mem_image_of_mem _ hT),
      ← sum_fiberwise_of_maps_to (s := A) (t := A.image (cls X a)) (g := fun T => cls X a T)
      (fun T hT => mem_image_of_mem _ hT)]
    refine sum_le_sum (fun C hC => ?_)
    obtain ⟨T0, hT0A, rfl⟩ := mem_image.mp hC
    have hT03 := (mem_powersetCard.mp (mem_filter.mp hT0A).1).2
    rcases (cls X a T0).eq_empty_or_nonempty with he | hne
    · calc _ = ∑ T ∈ A.filter (fun T => cls X a T = cls X a T0), 0 := sum_congr rfl (fun T hT => by
            rw [(mem_filter.mp hT).2, he, card_empty])
        _ ≤ _ := by rw [sum_const_zero]; exact Nat.zero_le _
    · have hf := fiber_eq (X := X) (a := a) hT03 hne
      calc _ = ∑ T ∈ A.filter (fun T => cls X a T = cls X a T0), ((cls X a T0).card - 12) :=
            sum_congr rfl (fun T hT => by rw [(mem_filter.mp hT).2])
        _ = (cls X a T0).card * ((cls X a T0).card - 12) := by
            rw [sum_const, smul_eq_mul, hA, hf]
        _ ≤ 6 * (cls X a T0).card + 9 * ∑ T ∈ cls X a T0, nbr X a T :=
            arith_k _ _ (cls_card_le_36 X gp a ha hX T0 hT03) (cls_nbr_ge X hX a ha T0 hT03)
        _ = _ := by rw [hA, hf, sum_add_distrib, sum_const, smul_eq_mul, mul_sum]; ring
  have hc := card_triples_at_le X hX a ha
  rw [← hA] at hc
  rw [sum_add_distrib, sum_const, smul_eq_mul, ← mul_sum, ← S_eq_sum_nbr X a ha] at key
  change EX X a ≤ _ at key
  omega

/-- (3') H3 holds at every vertex with S_a ≤ 497, i.e. D_a ≤ 248 degree-2 incidences
(2·EX_a + 21·S_a ≤ 7560 + 39·S_a ≤ 26943). -/
theorem H3_at_of_S_le (X : Finset ℝ²) (hX : X.card = 37) (gp : InGeneralPosition (X : Set ℝ²))
    (a : ℝ²) (ha : a ∈ X) (hS : S X a ≤ 497) :
    2 * (∑ T ∈ (X.powersetCard 3).filter (a ∈ ·),
    (((X.powersetCard 3).filter (fun U => a ∈ U ∧
    ∃ r, OnCircleOfRadius T r ∧ OnCircleOfRadius U r)).card - 12)) +
    21 * (∑ B ∈ (X.powersetCard 2).filter (a ∈ ·), ((((X.powersetCard 3).filter (B ⊆ ·)) ×ˢ
    ((X.powersetCard 3).filter (B ⊆ ·))).filter (fun x => x.2 ≠ x.1 ∧
    ∃ r, OnCircleOfRadius x.1 r ∧ OnCircleOfRadius x.2 r)).card) ≤ 26963 := by
  change 2 * EX X a + 21 * S X a ≤ 26963
  have := EX_le_S X hX gp a ha
  omega

/- ## Prover 26: integrality closes the boundary case S X a = 498 (D_a = 249)

Per class C with k = |C| ≤ 36 and s = ∑_{T∈C} nbr T ≥ 4k - 72 we prove the integer inequality
  12·k(k-12)^+ + 19·dl(s) ≤ 72k + 108s,      dl(s) = distance from s to 72ℤ,
(equality at the extremal classes (k,s) = (18,0) and (36,72)). Summing over classes and using that dl is
subadditive gives 12·EX + 19·dl(S) ≤ 72·630 + 108·S, which yields H3 at a for every S ≤ 498. -/

/-- Distance from s to the nearest multiple of 72. -/
def dl (s : ℕ) : ℕ := min (s % 72) (72 - s % 72)

theorem dl_le (s : ℕ) : dl s ≤ s := by unfold dl; omega

theorem dl_add (a b : ℕ) : dl (a + b) ≤ dl a + dl b := by unfold dl; omega

theorem dl_sum {ι : Type*} (s : Finset ι) (f : ι → ℕ) : dl (∑ i ∈ s, f i) ≤ ∑ i ∈ s, dl (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [dl]
  | insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi]
    exact (dl_add _ _).trans (Nat.add_le_add_left ih _)

/-- The per-class integer inequality (checked case by case over k ≤ 36). -/
theorem arith_k26 (k s : ℕ) (hk : k ≤ 36) (hs : 4 * k ≤ s + 72) :
    12 * (k * (k - 12)) + 19 * dl s ≤ 72 * k + 108 * s := by
  unfold dl
  interval_cases k <;> omega

/-- **Integral Lagrangian bound**: 12·EX_a + 19·dl(S_a) ≤ 45360 + 108·S_a. -/
theorem EX_dl_bound (X : Finset ℝ²) (hX : X.card = 37) (gp : InGeneralPosition (X : Set ℝ²))
    (a : ℝ²) (ha : a ∈ X) : 12 * EX X a + 19 * dl (S X a) ≤ 45360 + 108 * S X a := by
  set A := (X.powersetCard 3).filter (a ∈ ·) with hA
  set CC := A.image (cls X a) with hCC
  have hmaps : ∀ T ∈ A, cls X a T ∈ CC := fun T hT => mem_image_of_mem _ hT
  have key : ∀ C ∈ CC,
      12 * (∑ T ∈ A.filter (fun T => cls X a T = C), ((cls X a T).card - 12)) +
      19 * dl (∑ T ∈ A.filter (fun T => cls X a T = C), nbr X a T) ≤
      ∑ T ∈ A.filter (fun T => cls X a T = C), (72 + 108 * nbr X a T) := by
    intro C hC
    obtain ⟨T0, hT0A, rfl⟩ := mem_image.mp hC
    have hT03 := (mem_powersetCard.mp (mem_filter.mp hT0A).1).2
    rw [sum_add_distrib, ← mul_sum]
    rcases (cls X a T0).eq_empty_or_nonempty with he | hne
    · have h0 : ∑ T ∈ A.filter (fun T => cls X a T = cls X a T0), ((cls X a T).card - 12) = 0 := by
        refine sum_eq_zero (fun T hT => ?_)
        rw [(mem_filter.mp hT).2, he, card_empty]; rfl
      rw [h0]
      have := dl_le (∑ T ∈ A.filter (fun T => cls X a T = cls X a T0), nbr X a T)
      omega
    · have hf := fiber_eq (X := X) (a := a) hT03 hne
      have h1 : ∑ T ∈ A.filter (fun T => cls X a T = cls X a T0), ((cls X a T).card - 12) =
          (cls X a T0).card * ((cls X a T0).card - 12) := by
        rw [sum_congr rfl (fun T hT => by rw [(mem_filter.mp hT).2]), sum_const, smul_eq_mul, hA, hf]
      have h2 : ∑ T ∈ A.filter (fun T => cls X a T = cls X a T0), (72 : ℕ) =
          72 * (cls X a T0).card := by
        rw [sum_const, smul_eq_mul, hA, hf, mul_comm]
      rw [h1, h2, hA, hf]
      exact arith_k26 _ _ (cls_card_le_36 X gp a ha hX T0 hT03) (cls_nbr_ge X hX a ha T0 hT03)
  have hsum := sum_le_sum key
  rw [sum_add_distrib, ← mul_sum, ← mul_sum,
    sum_fiberwise_of_maps_to hmaps, sum_fiberwise_of_maps_to hmaps] at hsum
  have hdl : dl (∑ T ∈ A, nbr X a T) ≤
      ∑ C ∈ CC, dl (∑ T ∈ A.filter (fun T => cls X a T = C), nbr X a T) := by
    rw [← sum_fiberwise_of_maps_to hmaps]
    exact dl_sum _ _
  rw [sum_add_distrib, sum_const, smul_eq_mul, ← mul_sum] at hsum
  have hc := card_triples_at_le X hX a ha
  rw [← hA] at hc
  have hS : S X a = ∑ T ∈ A, nbr X a T := S_eq_sum_nbr X a ha
  have hE : EX X a = ∑ T ∈ A, ((cls X a T).card - 12) := rfl
  rw [hE, hS]
  omega

/-- **H3 at a for S_a ≤ 498** (D_a ≤ 249). This is the exact limit of class counting: with D = 250 the
class profile 6×(36-cycle) + (35-edge path) + 21×(perfect matching of 18) + 1 single triple decomposes K₃₆
and has EX + 21·D = 13507 > 13481 (research/p26/NOTES.md, k36_profile.py). -/
theorem H3_at_of_S_le_498 (X : Finset ℝ²) (hX : X.card = 37) (gp : InGeneralPosition (X : Set ℝ²))
    (a : ℝ²) (ha : a ∈ X) (hS : S X a ≤ 498) :
    2 * (∑ T ∈ (X.powersetCard 3).filter (a ∈ ·),
    (((X.powersetCard 3).filter (fun U => a ∈ U ∧
    ∃ r, OnCircleOfRadius T r ∧ OnCircleOfRadius U r)).card - 12)) +
    21 * (∑ B ∈ (X.powersetCard 2).filter (a ∈ ·), ((((X.powersetCard 3).filter (B ⊆ ·)) ×ˢ
    ((X.powersetCard 3).filter (B ⊆ ·))).filter (fun x => x.2 ≠ x.1 ∧
    ∃ r, OnCircleOfRadius x.1 r ∧ OnCircleOfRadius x.2 r)).card) ≤ 26963 := by
  change 2 * EX X a + 21 * S X a ≤ 26963
  have h := EX_dl_bound X hX gp a ha
  unfold dl at h
  omega


/-! ## Prover 28: joint bound on big classes and D_a

Per triple T at a with class size k = |cls T| ≤ 36:  (k - 12) ≤ 6 + 18·[k ≥ 19].  Summing over the ≤ 630 triples:
  EX_a ≤ 3780 + 18·N19_a,   N19_a = #triples at a whose class has ≥ 19 triples (= Σ_{c, k_c ≥ 19} k_c ≤ 36·B19_a).
Hence H3 at a holds whenever 18·N19_a + 21·D_a ≤ 9701, in particular whenever 648·B19_a + 21·D_a ≤ 9701
(B19 = number of radius classes at a with ≥ 19 triples). The thresholds coincide with P26's exact integer DP:
B19 ≤ 2 ∧ D ≤ 400, B19 ≤ 3 ∧ D ≤ 369, B19 ≤ 4 ∧ D ≤ 338, B19 ≤ 5 ∧ D ≤ 307 (research/p28/lp_cap2.log). -/

/-- Triples at a lying in a radius class with at least 19 triples. -/
noncomputable def big19 (X : Finset ℝ²) (a : ℝ²) : Finset (Finset ℝ²) :=
  ((X.powersetCard 3).filter (a ∈ ·)).filter (fun T => 19 ≤ (cls X a T).card)

noncomputable def N19 (X : Finset ℝ²) (a : ℝ²) : ℕ := (big19 X a).card

/-- Number of radius classes at a with at least 19 triples. -/
noncomputable def B19 (X : Finset ℝ²) (a : ℝ²) : ℕ := ((big19 X a).image (cls X a)).card

theorem EX_le_N19 (X : Finset ℝ²) (hX : X.card = 37) (gp : InGeneralPosition (X : Set ℝ²))
    (a : ℝ²) (ha : a ∈ X) : EX X a ≤ 3780 + 18 * N19 X a := by
  set A := (X.powersetCard 3).filter (a ∈ ·) with hA
  have h1 : ∀ T ∈ A, (cls X a T).card - 12 ≤
      6 + (if 19 ≤ (cls X a T).card then 18 else 0) := by
    intro T hT
    have := cls_card_le_36 X gp a ha hX T (mem_powersetCard.mp (mem_filter.mp hT).1).2
    split_ifs <;> omega
  have hE : EX X a = ∑ T ∈ A, ((cls X a T).card - 12) := rfl
  have h2 : ∑ T ∈ A, (if 19 ≤ (cls X a T).card then (18 : ℕ) else 0) = 18 * N19 X a := by
    rw [← Finset.sum_filter, sum_const, smul_eq_mul, mul_comm]; rfl
  have hc := card_triples_at_le X hX a ha
  rw [← hA] at hc
  calc EX X a ≤ ∑ T ∈ A, (6 + (if 19 ≤ (cls X a T).card then 18 else 0)) := hE ▸ sum_le_sum h1
    _ = 6 * A.card + 18 * N19 X a := by rw [sum_add_distrib, sum_const, smul_eq_mul, h2, mul_comm]
    _ ≤ 3780 + 18 * N19 X a := by omega

theorem N19_le_36_B19 (X : Finset ℝ²) (hX : X.card = 37) (gp : InGeneralPosition (X : Set ℝ²))
    (a : ℝ²) (ha : a ∈ X) : N19 X a ≤ 36 * B19 X a := by
  unfold N19 B19
  rw [card_eq_sum_card_fiberwise (f := cls X a) (t := (big19 X a).image (cls X a))
    (fun T hT => mem_image_of_mem _ hT)]
  calc _ ≤ ∑ C ∈ (big19 X a).image (cls X a), 36 := sum_le_sum (fun C hC => ?_)
    _ = 36 * ((big19 X a).image (cls X a)).card := by rw [sum_const, smul_eq_mul, mul_comm]
  obtain ⟨T0, hT0, rfl⟩ := mem_image.mp hC
  have hT0A := (mem_filter.mp hT0).1
  have hbig := (mem_filter.mp hT0).2
  have h3 := (mem_powersetCard.mp (mem_filter.mp hT0A).1).2
  have hne : (cls X a T0).Nonempty := card_pos.mp (by omega)
  calc _ ≤ (((X.powersetCard 3).filter (a ∈ ·)).filter (fun T => cls X a T = cls X a T0)).card :=
        card_le_card (fun T hT => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hT).1).1, (mem_filter.mp hT).2⟩)
    _ = (cls X a T0).card := by rw [fiber_eq h3 hne]
    _ ≤ 36 := cls_card_le_36 X gp a ha hX T0 h3

/-- **H3 at a from a joint bound** 18·N19 + 21·D ≤ 9701 (stated with S = 2D). -/
theorem H3_at_of_N19 (X : Finset ℝ²) (hX : X.card = 37) (gp : InGeneralPosition (X : Set ℝ²))
    (a : ℝ²) (ha : a ∈ X) (h : 36 * N19 X a + 21 * S X a ≤ 19403) :
    2 * (∑ T ∈ (X.powersetCard 3).filter (a ∈ ·),
    (((X.powersetCard 3).filter (fun U => a ∈ U ∧
    ∃ r, OnCircleOfRadius T r ∧ OnCircleOfRadius U r)).card - 12)) +
    21 * (∑ B ∈ (X.powersetCard 2).filter (a ∈ ·), ((((X.powersetCard 3).filter (B ⊆ ·)) ×ˢ
    ((X.powersetCard 3).filter (B ⊆ ·))).filter (fun x => x.2 ≠ x.1 ∧
    ∃ r, OnCircleOfRadius x.1 r ∧ OnCircleOfRadius x.2 r)).card) ≤ 26963 := by
  change 2 * EX X a + 21 * S X a ≤ 26963
  have := EX_le_N19 X hX gp a ha
  omega

/-- **H3 at a from a cap on big classes**: 648·B19 + 21·D ≤ 9701 (stated with S = 2D). E.g. B19 ≤ 3 and
D ≤ 369, or B19 ≤ 4 and D ≤ 338, or B19 ≤ 2 and D ≤ 400. -/
theorem H3_at_of_B19 (X : Finset ℝ²) (hX : X.card = 37) (gp : InGeneralPosition (X : Set ℝ²))
    (a : ℝ²) (ha : a ∈ X) (h : 1296 * B19 X a + 21 * S X a ≤ 19403) :
    2 * (∑ T ∈ (X.powersetCard 3).filter (a ∈ ·),
    (((X.powersetCard 3).filter (fun U => a ∈ U ∧
    ∃ r, OnCircleOfRadius T r ∧ OnCircleOfRadius U r)).card - 12)) +
    21 * (∑ B ∈ (X.powersetCard 2).filter (a ∈ ·), ((((X.powersetCard 3).filter (B ⊆ ·)) ×ˢ
    ((X.powersetCard 3).filter (B ⊆ ·))).filter (fun x => x.2 ≠ x.1 ∧
    ∃ r, OnCircleOfRadius x.1 r ∧ OnCircleOfRadius x.2 r)).card) ≤ 26963 := by
  apply H3_at_of_N19 X hX gp a ha
  have := N19_le_36_B19 X hX gp a ha
  omega



/-! ## Prover 34: sharper EX reduction (triples in classes of size >= 13 and >= 19), and EX <= 629 alone closes H3 -/

noncomputable def big13 (X : Finset ℝ²) (a : ℝ²) : Finset (Finset ℝ²) :=
  ((X.powersetCard 3).filter (a ∈ ·)).filter (fun T => 13 ≤ (cls X a T).card)

/-- Number of triples at a lying in a radius class of size at least 13. -/
noncomputable def N13 (X : Finset ℝ²) (a : ℝ²) : ℕ := (big13 X a).card

/-- **EX_le_N13_N19**: EX_a ≤ 6·N13_a + 18·N19_a (per triple, k-12 ≤ 6·[k ≥ 13] + 18·[k ≥ 19] as k ≤ 36). -/
theorem EX_le_N13_N19 (X : Finset ℝ²) (hX : X.card = 37) (gp : InGeneralPosition (X : Set ℝ²))
    (a : ℝ²) (ha : a ∈ X) : EX X a ≤ 6 * N13 X a + 18 * N19 X a := by
  set A := (X.powersetCard 3).filter (a ∈ ·) with hA
  have h1 : ∀ T ∈ A, (cls X a T).card - 12 ≤
      (if 13 ≤ (cls X a T).card then 6 else 0) + (if 19 ≤ (cls X a T).card then 18 else 0) := by
    intro T hT
    have := cls_card_le_36 X gp a ha hX T (mem_powersetCard.mp (mem_filter.mp hT).1).2
    split_ifs <;> omega
  have hE : EX X a = ∑ T ∈ A, ((cls X a T).card - 12) := rfl
  have h2 : ∑ T ∈ A, (if 19 ≤ (cls X a T).card then (18 : ℕ) else 0) = 18 * N19 X a := by
    rw [← Finset.sum_filter, sum_const, smul_eq_mul, mul_comm]; rfl
  have h3 : ∑ T ∈ A, (if 13 ≤ (cls X a T).card then (6 : ℕ) else 0) = 6 * N13 X a := by
    rw [← Finset.sum_filter, sum_const, smul_eq_mul, mul_comm]; rfl
  calc EX X a ≤ ∑ T ∈ A, ((if 13 ≤ (cls X a T).card then 6 else 0) +
        (if 19 ≤ (cls X a T).card then 18 else 0)) := hE ▸ sum_le_sum h1
    _ = 6 * N13 X a + 18 * N19 X a := by rw [sum_add_distrib, h3, h2]

/-- S_a ≤ 1224 (D_a ≤ 612), from S + U = 1260 and U ≥ 36. -/
theorem S_le_1224 (X : Finset ℝ²) (hX : X.card = 37) (gp : InGeneralPosition (X : Set ℝ²))
    (a : ℝ²) (ha : a ∈ X) : S X a ≤ 1224 := by
  have h1 := S_add_U X hX gp a ha
  have h2 := U_ge_36 X hX gp a ha
  omega

/-- **H3_at_of_EX_le_629**: EX_a ≤ 629 alone gives the H3 conclusion at a (no hypothesis on D). -/
theorem H3_at_of_EX_le_629 (X : Finset ℝ²) (hX : X.card = 37) (gp : InGeneralPosition (X : Set ℝ²))
    (a : ℝ²) (ha : a ∈ X) (h : EX X a ≤ 629) :
    2 * (∑ T ∈ (X.powersetCard 3).filter (a ∈ ·),
    (((X.powersetCard 3).filter (fun U => a ∈ U ∧
    ∃ r, OnCircleOfRadius T r ∧ OnCircleOfRadius U r)).card - 12)) +
    21 * (∑ B ∈ (X.powersetCard 2).filter (a ∈ ·), ((((X.powersetCard 3).filter (B ⊆ ·)) ×ˢ
    ((X.powersetCard 3).filter (B ⊆ ·))).filter (fun x => x.2 ≠ x.1 ∧
    ∃ r, OnCircleOfRadius x.1 r ∧ OnCircleOfRadius x.2 r)).card) ≤ 26963 := by
  change 2 * EX X a + 21 * S X a ≤ 26963
  have := S_le_1224 X hX gp a ha
  omega

/-- **H3_at_of_N13**: 6·N13 + 18·N19 + 21·D ≤ 13481 (stated with S = 2D) gives the H3 conclusion at a. -/
theorem H3_at_of_N13 (X : Finset ℝ²) (hX : X.card = 37) (gp : InGeneralPosition (X : Set ℝ²))
    (a : ℝ²) (ha : a ∈ X) (h : 12 * N13 X a + 36 * N19 X a + 21 * S X a ≤ 26963) :
    2 * (∑ T ∈ (X.powersetCard 3).filter (a ∈ ·),
    (((X.powersetCard 3).filter (fun U => a ∈ U ∧
    ∃ r, OnCircleOfRadius T r ∧ OnCircleOfRadius U r)).card - 12)) +
    21 * (∑ B ∈ (X.powersetCard 2).filter (a ∈ ·), ((((X.powersetCard 3).filter (B ⊆ ·)) ×ˢ
    ((X.powersetCard 3).filter (B ⊆ ·))).filter (fun x => x.2 ≠ x.1 ∧
    ∃ r, OnCircleOfRadius x.1 r ∧ OnCircleOfRadius x.2 r)).card) ≤ 26963 := by
  change 2 * EX X a + 21 * S X a ≤ 26963
  have := EX_le_N13_N19 X hX gp a ha
  omega

end OMA.Erdos827P40

#print axioms OMA.Erdos827P40.EX_le_N13_N19
#print axioms OMA.Erdos827P40.S_le_1224
#print axioms OMA.Erdos827P40.H3_at_of_EX_le_629
#print axioms OMA.Erdos827P40.H3_at_of_N13


/-! ## Prover 34: every 4-cycle of a radius class at a is a pair of symmetric pairs on one rectangular conic
(converse of P31's kap_four_cycle). Infrastructure below (dist_sq_coord ... mirror_rect_conic) is a verbatim copy of
research/Erdos827.n_five_le.prover11_bridge.lean lines 22-222 (prover 11), in a sub-namespace. -/

namespace OMA.Erdos827P40.Br
open Erdos827 EuclideanGeometry

lemma dist_sq_coord (p q : ℝ²) : dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two, Real.dist_eq, Real.dist_eq,
    sq_abs, sq_abs]

-- Copied verbatim from research/Erdos827.n_five_le.prover4_mirror.lean (prover 4).
/-- Two distinct centres of radius-r circles through b ≠ c are symmetric about the midpoint. -/
theorem centres_add {b c o₁ o₂ : ℝ²} {r : ℝ} (hbc : b ≠ c) (ho : o₁ ≠ o₂)
    (h1b : dist b o₁ = r) (h1c : dist c o₁ = r) (h2b : dist b o₂ = r) (h2c : dist c o₂ = r) :
    o₁ + o₂ = b + c := by
  have e1b := dist_sq_coord b o₁; have e1c := dist_sq_coord c o₁
  have e2b := dist_sq_coord b o₂; have e2c := dist_sq_coord c o₂
  rw [h1b] at e1b; rw [h1c] at e1c; rw [h2b] at e2b; rw [h2c] at e2c
  have hud : (c 0 - b 0) * (o₁ 0 - o₂ 0) + (c 1 - b 1) * (o₁ 1 - o₂ 1) = 0 := by
    linear_combination (-1/2 : ℝ) * (e1b - e1c - e2b + e2c)
  have hwu : (o₁ 0 + o₂ 0 - b 0 - c 0) * (c 0 - b 0) + (o₁ 1 + o₂ 1 - b 1 - c 1) * (c 1 - b 1) = 0 := by
    linear_combination (-1/2 : ℝ) * (e1b - e1c + e2b - e2c)
  have hwd : (o₁ 0 + o₂ 0 - b 0 - c 0) * (o₁ 0 - o₂ 0) + (o₁ 1 + o₂ 1 - b 1 - c 1) * (o₁ 1 - o₂ 1) = 0 := by
    linear_combination (-1/2 : ℝ) * (e1b - e2b + e1c - e2c)
  have hu : (c 0 - b 0) ^ 2 + (c 1 - b 1) ^ 2 ≠ 0 := by
    intro h
    have h0 : c 0 - b 0 = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp
      (by linarith only [h, sq_nonneg (c 0 - b 0), sq_nonneg (c 1 - b 1)])
    have h1 : c 1 - b 1 = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp
      (by linarith only [h, sq_nonneg (c 0 - b 0), sq_nonneg (c 1 - b 1)])
    apply hbc; ext i; fin_cases i
    · simp; linarith
    · simp; linarith
  have hd : (o₁ 0 - o₂ 0) ^ 2 + (o₁ 1 - o₂ 1) ^ 2 ≠ 0 := by
    intro h
    have h0 : o₁ 0 - o₂ 0 = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp
      (by linarith only [h, sq_nonneg (o₁ 0 - o₂ 0), sq_nonneg (o₁ 1 - o₂ 1)])
    have h1 : o₁ 1 - o₂ 1 = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp
      (by linarith only [h, sq_nonneg (o₁ 0 - o₂ 0), sq_nonneg (o₁ 1 - o₂ 1)])
    apply ho; ext i; fin_cases i
    · simp; linarith
    · simp; linarith
  set u0 := c 0 - b 0; set u1 := c 1 - b 1
  set d0 := o₁ 0 - o₂ 0; set d1 := o₁ 1 - o₂ 1
  set w0 := o₁ 0 + o₂ 0 - b 0 - c 0 with hw0d; set w1 := o₁ 1 + o₂ 1 - b 1 - c 1 with hw1d
  have hdet : u0 * d1 - u1 * d0 ≠ 0 := by
    intro h
    have : (u0 * d1 - u1 * d0) ^ 2 + (u0 * d0 + u1 * d1) ^ 2 = (u0 ^ 2 + u1 ^ 2) * (d0 ^ 2 + d1 ^ 2) := by ring
    rw [h, hud] at this
    exact mul_ne_zero hu hd (by linarith)
  have hw0 : w0 * (u0 * d1 - u1 * d0) = 0 := by linear_combination d1 * hwu - u1 * hwd
  have hw1 : w1 * (u0 * d1 - u1 * d0) = 0 := by linear_combination u0 * hwd - d0 * hwu
  have z0 : w0 = 0 := by simpa [hdet] using hw0
  have z1 : w1 = 0 := by simpa [hdet] using hw1
  ext i; fin_cases i
  · simp; linarith
  · simp; linarith

/-- Mirror-pair characterisation: equal circumradius on a shared chord {b, c} means either the
same circle, or the point reflection b + c - y of y through the midpoint of bc lies on the
circle (centre o₁, radius r) through b, c, x. -/
theorem mirror_or_same {b c x y o₁ o₂ : ℝ²} {r : ℝ} (hbc : b ≠ c)
    (h1b : dist b o₁ = r) (h1c : dist c o₁ = r) (_h1x : dist x o₁ = r)
    (h2b : dist b o₂ = r) (h2c : dist c o₂ = r) (h2y : dist y o₂ = r) :
    o₁ = o₂ ∨ (o₁ + o₂ = b + c ∧ dist (b + c - y) o₁ = r) := by
  by_cases ho : o₁ = o₂
  · exact Or.inl ho
  · right
    have hs := centres_add hbc ho h1b h1c h2b h2c
    refine ⟨hs, ?_⟩
    have : b + c - y - o₁ = -(y - o₂) := by
      rw [← sub_eq_zero]
      have : o₂ = b + c - o₁ := by rw [← hs]; abel
      rw [this]; abel
    rw [dist_eq_norm, this, norm_neg, ← dist_eq_norm, h2y]


/-- Im[(b-x)(b-y) · conj((c-x)(c-y))] in real coordinates. -/
def imCross (b0 b1 c0 c1 x0 x1 y0 y1 : ℝ) : ℝ :=
  ((b0 - x0) * (b1 - y1) + (b1 - x1) * (b0 - y0)) * ((c0 - x0) * (c0 - y0) - (c1 - x1) * (c1 - y1)) -
  ((b0 - x0) * (b0 - y0) - (b1 - x1) * (b1 - y1)) * ((c0 - x0) * (c1 - y1) + (c1 - x1) * (c0 - y0))

/-- The rectangular-conic determinant: rows (u₀² - u₁², 2u₀u₁, -1) for u = x - m, b - m, c - m,
m = (x + y)/2. b, c, x (and hence y = 2m - x) lie on one conic A(u₀²-u₁²) + 2Bu₀u₁ = G centred
at m iff it vanishes. -/
noncomputable def rectDet (b0 b1 c0 c1 x0 x1 y0 y1 : ℝ) : ℝ :=
  let m0 := (x0 + y0) / 2; let m1 := (x1 + y1) / 2
  let P := fun u0 u1 : ℝ => (u0 - m0) ^ 2 - (u1 - m1) ^ 2
  let Q := fun u0 u1 : ℝ => 2 * (u0 - m0) * (u1 - m1)
  Matrix.det !![P x0 x1, Q x0 x1, -1; P b0 b1, Q b0 b1, -1; P c0 c1, Q c0 c1, -1]

/-- The mirror-test expression IS the rectangular-conic determinant (exact polynomial identity). -/
theorem imCross_eq_rectDet (b0 b1 c0 c1 x0 x1 y0 y1 : ℝ) :
    imCross b0 b1 c0 c1 x0 x1 y0 y1 = rectDet b0 b1 c0 c1 x0 x1 y0 y1 := by
  simp only [imCross, rectDet, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.empty_val',
    Matrix.cons_val_fin_one, Matrix.head_cons, Matrix.tail_cons, Matrix.head_fin_const]
  ring

/-- Core algebra: if b, c, x and w = b + c - y lie on one circle (centre o, squared radius s),
then imCross b c x y = 0. Explicit certificate with degree-2 cofactors. -/
theorem imCross_zero_of_circle (b0 b1 c0 c1 x0 x1 y0 y1 o0 o1 s : ℝ)
    (hb : (b0 - o0) ^ 2 + (b1 - o1) ^ 2 = s) (hc : (c0 - o0) ^ 2 + (c1 - o1) ^ 2 = s)
    (hx : (x0 - o0) ^ 2 + (x1 - o1) ^ 2 = s)
    (hw : (b0 + c0 - y0 - o0) ^ 2 + (b1 + c1 - y1 - o1) ^ 2 = s) :
    imCross b0 b1 c0 c1 x0 x1 y0 y1 = 0 := by
  unfold imCross
  linear_combination
    (-(c0 - o0) * (b1 + c1 - y1 - o1) + (c0 - o0) * (x1 - o1) + (c1 - o1) * (b0 + c0 - y0 - o0)
      - (c1 - o1) * (x0 - o0) - (b0 + c0 - y0 - o0) * (x1 - o1) + (b1 + c1 - y1 - o1) * (x0 - o0)) * hb +
    ((b0 - o0) * (b1 + c1 - y1 - o1) - (b0 - o0) * (x1 - o1) - (b1 - o1) * (b0 + c0 - y0 - o0)
      + (b1 - o1) * (x0 - o0) + (b0 + c0 - y0 - o0) * (x1 - o1) - (b1 + c1 - y1 - o1) * (x0 - o0)) * hc +
    ((b0 - o0) * (c1 - o1) - (b0 - o0) * (b1 + c1 - y1 - o1) - (b1 - o1) * (c0 - o0)
      + (b1 - o1) * (b0 + c0 - y0 - o0) + (c0 - o0) * (b1 + c1 - y1 - o1) - (c1 - o1) * (b0 + c0 - y0 - o0)) * hx +
    (-(b0 - o0) * (c1 - o1) + (b0 - o0) * (x1 - o1) + (b1 - o1) * (c0 - o0) - (b1 - o1) * (x0 - o0)
      - (c0 - o0) * (x1 - o1) + (c1 - o1) * (x0 - o0)) * hw

lemma coord_mirror (b c y : ℝ²) (i : Fin 2) : (b + c - y) i = b i + c i - y i := by
  simp [PiLp.add_apply, PiLp.sub_apply]

/-- Mirror criterion, forward direction: R(bcx) = R(bcy) = r with b, c, x, y not on one circle of
radius r forces Im[(b-x)(b-y) · conj((c-x)(c-y))] = 0. -/
theorem imCross_zero_of_mirror {b c x y : ℝ²} {r : ℝ} (hbc : b ≠ c)
    (hx : OnCircleOfRadius {b, c, x} r) (hy : OnCircleOfRadius {b, c, y} r)
    (hnc : ¬ ∃ o : ℝ², dist b o = r ∧ dist c o = r ∧ dist x o = r ∧ dist y o = r) :
    imCross (b 0) (b 1) (c 0) (c 1) (x 0) (x 1) (y 0) (y 1) = 0 := by
  obtain ⟨o₁, h1⟩ := hx
  obtain ⟨o₂, h2⟩ := hy
  have h1b := h1 b (by simp); have h1c := h1 c (by simp); have h1x := h1 x (by simp)
  have h2b := h2 b (by simp); have h2c := h2 c (by simp); have h2y := h2 y (by simp)
  rcases mirror_or_same hbc h1b h1c h1x h2b h2c h2y with h | ⟨-, hm⟩
  · exact absurd ⟨o₁, h1b, h1c, h1x, h ▸ h2y⟩ hnc
  · have eb := dist_sq_coord b o₁; have ec := dist_sq_coord c o₁
    have ex := dist_sq_coord x o₁; have ew := dist_sq_coord (b + c - y) o₁
    rw [h1b] at eb; rw [h1c] at ec; rw [h1x] at ex; rw [hm, coord_mirror, coord_mirror] at ew
    exact imCross_zero_of_circle _ _ _ _ _ _ _ _ _ _ _ eb.symm ec.symm ex.symm ew.symm

/-- Two points u, v with the same image under z ↦ z² (as complex numbers) are equal or opposite. -/
lemma sq_eq_cases {u0 u1 v0 v1 : ℝ} (hP : u0 ^ 2 - u1 ^ 2 = v0 ^ 2 - v1 ^ 2)
    (hQ : 2 * u0 * u1 = 2 * v0 * v1) : (u0 = v0 ∧ u1 = v1) ∨ (u0 = -v0 ∧ u1 = -v1) := by
  have e0 : (u0 - v0) * ((u0 + v0) ^ 2 + (u1 + v1) ^ 2) = 0 := by
    linear_combination (u0 + v0) * hP + (u1 + v1) * hQ
  have e1 : (u1 - v1) * ((u0 + v0) ^ 2 + (u1 + v1) ^ 2) = 0 := by
    linear_combination (u0 + v0) * hQ - (u1 + v1) * hP
  by_cases hs : (u0 + v0) ^ 2 + (u1 + v1) ^ 2 = 0
  · right
    have a0 : u0 + v0 = 0 := by nlinarith [sq_nonneg (u0 + v0), sq_nonneg (u1 + v1)]
    have a1 : u1 + v1 = 0 := by nlinarith [sq_nonneg (u0 + v0), sq_nonneg (u1 + v1)]
    constructor <;> linarith
  · left
    have a0 := (mul_eq_zero.mp e0).resolve_right hs
    have a1 := (mul_eq_zero.mp e1).resolve_right hs
    constructor <;> linarith

lemma ext2 {p q : ℝ²} (h0 : p 0 = q 0) (h1 : p 1 = q 1) : p = q := by
  ext i; fin_cases i
  · exact h0
  · exact h1

/-- **Mirror ⇒ rectangular conic** (bridge to the leaf's no-rich-conic vocabulary). If R(bcx) =
R(bcy) = r, b, c, x, y are not on one circle of radius r, and b ∉ {c, x, y}, then b, c, x, y lie
on one rectangular conic for which x and y are symmetric about the centre, written exactly as in
the leaf hypothesis (both symmetry expressions vanish). -/
theorem mirror_rect_conic {b c x y : ℝ²} {r : ℝ} (hbc : b ≠ c) (hbx : b ≠ x) (hby : b ≠ y)
    (hx : OnCircleOfRadius {b, c, x} r) (hy : OnCircleOfRadius {b, c, y} r)
    (hnc : ¬ ∃ o : ℝ², dist b o = r ∧ dist c o = r ∧ dist x o = r ∧ dist y o = r) :
    ∃ A B D E F : ℝ, (A ≠ 0 ∨ B ≠ 0) ∧
      (∀ p ∈ ({b, c, x, y} : Finset ℝ²),
        A * (p 0 ^ 2 - p 1 ^ 2) + 2 * B * (p 0 * p 1) + D * p 0 + E * p 1 + F = 0) ∧
      (A ^ 2 + B ^ 2) * (x 0 + y 0) + (A * D + B * E) = 0 ∧
      (A ^ 2 + B ^ 2) * (x 1 + y 1) - (A * E - B * D) = 0 := by
  have him := imCross_zero_of_mirror hbc hx hy hnc
  set m0 := (x 0 + y 0) / 2 with hm0
  set m1 := (x 1 + y 1) / 2 with hm1
  set p := (x 0 - m0) ^ 2 - (x 1 - m1) ^ 2 with hp
  set q := 2 * (x 0 - m0) * (x 1 - m1) with hq
  set p' := (b 0 - m0) ^ 2 - (b 1 - m1) ^ 2 with hp'
  set q' := 2 * (b 0 - m0) * (b 1 - m1) with hq'
  set G := p * q' - q * p' with hG
  refine ⟨q' - q, p - p', -2 * (q' - q) * m0 - 2 * (p - p') * m1,
    2 * (q' - q) * m1 - 2 * (p - p') * m0,
    (q' - q) * (m0 ^ 2 - m1 ^ 2) + 2 * (p - p') * (m0 * m1) - G, ?_, ?_, ?_, ?_⟩
  · by_contra hAB
    push Not at hAB
    obtain ⟨hA, hB⟩ := hAB
    rcases sq_eq_cases (u0 := x 0 - m0) (u1 := x 1 - m1) (v0 := b 0 - m0) (v1 := b 1 - m1)
      (by linarith) (by linarith) with ⟨e0, e1⟩ | ⟨e0, e1⟩
    · exact hbx (ext2 (by linarith) (by linarith))
    · exact hby (ext2 (by rw [hm0] at e0; linarith) (by rw [hm1] at e1; linarith))
  · intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · rw [hG, hp, hq, hp', hq']; ring
    · have := imCross_eq_rectDet (b 0) (b 1) (z 0) (z 1) (x 0) (x 1) (y 0) (y 1)
      rw [him] at this
      simp only [rectDet, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.empty_val',
        Matrix.cons_val_fin_one, Matrix.head_cons, Matrix.tail_cons, Matrix.head_fin_const] at this
      rw [hG, hp, hq, hp', hq', hm0, hm1]
      linear_combination -this
    · rw [hG, hp, hq, hp', hq']; ring
    · rw [hG, hp, hq, hp', hq', hm0, hm1]; ring
  · rw [hm0]; ring
  · rw [hm1]; ring


/- ## The mirror criterion as a full iff -/


/-- **four_cycle_parallelogram_conic** (P34). Let x-y-x'-y'-x be a 4-cycle of one radius class at a, i.e. the
triangles a y x, a y x', a y' x', a y' x all have circumradius r, and no four of the relevant points lie on one circle of
radius r. Then x + x' = y + y' (parallelogram) and a, x, x', y, y' lie on ONE rectangular conic (A, B) ≠ 0 for which
both {x, x'} and {y, y'} are centre-symmetric pairs, written exactly as in the poor-case hypothesis. -/
theorem four_cycle_parallelogram_conic {a x x' y y' : ℝ²} {r : ℝ}
    (hay : a ≠ y) (hay' : a ≠ y') (hax : a ≠ x) (hax' : a ≠ x')
    (h1 : OnCircleOfRadius {a, y, x} r) (h2 : OnCircleOfRadius {a, y, x'} r)
    (h3 : OnCircleOfRadius {a, y', x'} r) (h4 : OnCircleOfRadius {a, y', x} r)
    (n1 : ¬ ∃ o : ℝ², dist a o = r ∧ dist y o = r ∧ dist x o = r ∧ dist x' o = r)
    (n2 : ¬ ∃ o : ℝ², dist a o = r ∧ dist x' o = r ∧ dist y o = r ∧ dist y' o = r)
    (n3 : ¬ ∃ o : ℝ², dist a o = r ∧ dist y' o = r ∧ dist x' o = r ∧ dist x o = r)
    (n4 : ¬ ∃ o : ℝ², dist a o = r ∧ dist x o = r ∧ dist y' o = r ∧ dist y o = r) :
    x + x' = y + y' ∧
    ∃ A B D E F : ℝ, (A ≠ 0 ∨ B ≠ 0) ∧
      (∀ p ∈ ({a, x, x', y, y'} : Finset ℝ²),
        A * (p 0 ^ 2 - p 1 ^ 2) + 2 * B * (p 0 * p 1) + D * p 0 + E * p 1 + F = 0) ∧
      (A ^ 2 + B ^ 2) * (x 0 + x' 0) + (A * D + B * E) = 0 ∧
      (A ^ 2 + B ^ 2) * (x 1 + x' 1) - (A * E - B * D) = 0 ∧
      (A ^ 2 + B ^ 2) * (y 0 + y' 0) + (A * D + B * E) = 0 ∧
      (A ^ 2 + B ^ 2) * (y 1 + y' 1) - (A * E - B * D) = 0 := by
  obtain ⟨o1, ho1⟩ := h1
  obtain ⟨o2, ho2⟩ := h2
  obtain ⟨o3, ho3⟩ := h3
  obtain ⟨o4, ho4⟩ := h4
  have m1a := ho1 a (by simp); have m1y := ho1 y (by simp); have m1x := ho1 x (by simp)
  have m2a := ho2 a (by simp); have m2y := ho2 y (by simp); have m2x := ho2 x' (by simp)
  have m3a := ho3 a (by simp); have m3y := ho3 y' (by simp); have m3x := ho3 x' (by simp)
  have m4a := ho4 a (by simp); have m4y := ho4 y' (by simp); have m4x := ho4 x (by simp)
  have d12 : o1 ≠ o2 := fun h => n1 ⟨o1, m1a, m1y, m1x, h ▸ m2x⟩
  have d23 : o2 ≠ o3 := fun h => n2 ⟨o2, m2a, m2x, m2y, h ▸ m3y⟩
  have d34 : o3 ≠ o4 := fun h => n3 ⟨o3, m3a, m3y, m3x, h ▸ m4x⟩
  have d41 : o4 ≠ o1 := fun h => n4 ⟨o4, m4a, m4x, m4y, h ▸ m1y⟩
  have e1 := centres_add hay d12 m1a m1y m2a m2y
  have e2 := centres_add hax' d23 m2a m2x m3a m3x
  have e3 := centres_add hay' d34 m3a m3y m4a m4y
  have e4 := centres_add hax d41 m4a m4x m1a m1x
  have c0 : ∀ {u v w z : ℝ²}, u + v = w + z → u 0 + v 0 = w 0 + z 0 := fun h => by
    have := congrArg (fun q : ℝ² => q 0) h; simpa using this
  have c1 : ∀ {u v w z : ℝ²}, u + v = w + z → u 1 + v 1 = w 1 + z 1 := fun h => by
    have := congrArg (fun q : ℝ² => q 1) h; simpa using this
  have hp0 : x 0 + x' 0 = y 0 + y' 0 := by
    have := c0 e1; have := c0 e2; have := c0 e3; have := c0 e4; linarith
  have hp1 : x 1 + x' 1 = y 1 + y' 1 := by
    have := c1 e1; have := c1 e2; have := c1 e3; have := c1 e4; linarith
  refine ⟨?_, ?_⟩
  · have := ext2 (p := x + x') (q := y + y') (by simpa using hp0) (by simpa using hp1)
    exact this
  obtain ⟨A, B, D, E, F, hAB, hon, s0, s1⟩ :=
    mirror_rect_conic (b := a) (c := y) (x := x) (y := x') (r := r) hay hax hax'
      ⟨o1, ho1⟩ ⟨o2, ho2⟩ n1
  have hK : 0 < A ^ 2 + B ^ 2 := by
    rcases hAB with h | h
    · have := pow_pos (abs_pos.mpr h) 2; nlinarith [sq_abs A, sq_nonneg B]
    · have := pow_pos (abs_pos.mpr h) 2; nlinarith [sq_abs B, sq_nonneg A]
  have qy := hon y (by simp)
  have hy'0 : y' 0 = x 0 + x' 0 - y 0 := by linarith
  have hy'1 : y' 1 = x 1 + x' 1 - y 1 := by linarith
  have qy' : A * (y' 0 ^ 2 - y' 1 ^ 2) + 2 * B * (y' 0 * y' 1) + D * y' 0 + E * y' 1 + F = 0 := by
    have key : (A ^ 2 + B ^ 2) * (A * (y' 0 ^ 2 - y' 1 ^ 2) + 2 * B * (y' 0 * y' 1) + D * y' 0 + E * y' 1 + F) = 0 := by
      rw [hy'0, hy'1]
      linear_combination (A ^ 2 + B ^ 2) * qy + (x 0 + x' 0 - 2 * y 0) * (A * s0 + B * s1) +
        (x 1 + x' 1 - 2 * y 1) * (B * s0 - A * s1)
    rcases mul_eq_zero.mp key with h | h
    · linarith
    · exact h
  refine ⟨A, B, D, E, F, hAB, ?_, s0, s1, by rw [← hp0]; exact s0, by rw [← hp1]; exact s1⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact hon p (by simp)
  · exact hon p (by simp)
  · exact hon p (by simp)
  · exact qy
  · exact qy'

end OMA.Erdos827P40.Br

#print axioms OMA.Erdos827P40.Br.four_cycle_parallelogram_conic


/- ## Prover 36 (appended; everything above is a verbatim copy of prover 34's file with the namespace
OMA.Erdos827P34 renamed to OMA.Erdos827P40).

(1) Centre identities for chains and cycles of a radius class at a (generalising P34's parallelogram law to
    cycles of any length): along a chain x_0 x_1 ... of a radius-r class at a with circumcentres o_i of {a, x_i, x_{i+1}},
    o_i + o_{i+1} = a + x_{i+1}; hence  Σ_{i<n} (-1)^i (x_{i+1} - a) = (o_0 - a) - (-1)^n (o_n - a);
    an even cycle has alternating vertex sum 0, an odd cycle determines its centres.
(2) Per-class arithmetic: a class with q four-cycle components and e further edges (k = 4q + e ≤ 36 vertices)
    has k (k-12) + 108 ≤ 108 (q + e)  (so its excess is ≤ 108 · (merges + non-4-cycle degree-2 vertices)).
(3) H3_at_of_rank_budget: EX ≤ 108 E, E + c ≤ 90, D ≤ 7 c  ⇒  H3 at a (the "rank law" form of the gap). -/

namespace OMA.Erdos827P40.Br
open Erdos827 EuclideanGeometry

/-- Telescoping along a chain: if o_i + o_{i+1} = a + x_{i+1} for all i < n, then
Σ_{i<n} (-1)^i (x_{i+1} - a) = (o_0 - a) - (-1)^n (o_n - a). -/
theorem alt_sum_of_steps {a : ℝ²} {x o : ℕ → ℝ²} (n : ℕ)
    (hs : ∀ i < n, o i + o (i+1) = a + x (i+1)) :
    ∑ i ∈ Finset.range n, ((-1 : ℝ) ^ i) • (x (i+1) - a) = (o 0 - a) - ((-1 : ℝ) ^ n) • (o n - a) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih (fun i hi => hs i (by omega))]
    have h := hs n (by omega)
    have hx : x (n+1) = o n + o (n+1) - a := by rw [h]; abel
    rw [hx, pow_succ]
    simp only [mul_neg, mul_one, neg_smul, smul_sub, smul_add]
    abel

/-- A cycle of a radius-r class at a: vertices x_0, ..., x_{n-1} (x_n = x_0), circumcentre o_i of {a, x_i, x_{i+1}}
(o_n = o_0), consecutive centres distinct and a ≠ x_i. Then o_i + o_{i+1} = a + x_{i+1} for every i < n. -/
theorem class_cycle_steps {a : ℝ²} {r : ℝ} {x o : ℕ → ℝ²} {n : ℕ}
    (hcx : x n = x 0) (hco : o n = o 0)
    (hA : ∀ i < n, dist a (o i) = r) (hL : ∀ i < n, dist (x i) (o i) = r)
    (hR : ∀ i < n, dist (x (i+1)) (o i) = r)
    (hd : ∀ i < n, o i ≠ o (i+1)) (hax : ∀ i < n, a ≠ x (i+1)) :
    ∀ i < n, o i + o (i+1) = a + x (i+1) := by
  intro i hi
  have h0 : 0 < n := by omega
  have h3 : dist a (o (i+1)) = r := by
    rcases Nat.lt_or_ge (i+1) n with h | h
    · exact hA _ h
    · have e : i + 1 = n := by omega
      rw [e, hco]; exact hA 0 h0
  have h4 : dist (x (i+1)) (o (i+1)) = r := by
    rcases Nat.lt_or_ge (i+1) n with h | h
    · exact hL _ h
    · have e : i + 1 = n := by omega
      rw [e, hco, hcx]; exact hL 0 h0
  exact centres_add (hax i hi) (hd i hi) (hA i hi) (hR i hi) h3 h4

/-- **even_cycle_alt_sum**: an even cycle of a radius class at a has alternating vertex sum zero:
Σ_{i<n} (-1)^i (x_{i+1} - a) = 0 (n = 4: P34's parallelogram law x + x' = y + y'). -/
theorem even_cycle_alt_sum {a : ℝ²} {r : ℝ} {x o : ℕ → ℝ²} {n : ℕ} (hn : Even n)
    (hcx : x n = x 0) (hco : o n = o 0)
    (hA : ∀ i < n, dist a (o i) = r) (hL : ∀ i < n, dist (x i) (o i) = r)
    (hR : ∀ i < n, dist (x (i+1)) (o i) = r)
    (hd : ∀ i < n, o i ≠ o (i+1)) (hax : ∀ i < n, a ≠ x (i+1)) :
    ∑ i ∈ Finset.range n, ((-1 : ℝ) ^ i) • (x (i+1) - a) = 0 := by
  rw [alt_sum_of_steps n (class_cycle_steps hcx hco hA hL hR hd hax), hco, hn.neg_one_pow, one_smul,
    sub_self]

/-- **odd_cycle_centre**: in an odd cycle of a radius class at a the centres are determined by the vertices:
2 (o_0 - a) = Σ_{i<n} (-1)^i (x_{i+1} - a). -/
theorem odd_cycle_centre {a : ℝ²} {r : ℝ} {x o : ℕ → ℝ²} {n : ℕ} (hn : Odd n)
    (hcx : x n = x 0) (hco : o n = o 0)
    (hA : ∀ i < n, dist a (o i) = r) (hL : ∀ i < n, dist (x i) (o i) = r)
    (hR : ∀ i < n, dist (x (i+1)) (o i) = r)
    (hd : ∀ i < n, o i ≠ o (i+1)) (hax : ∀ i < n, a ≠ x (i+1)) :
    ∑ i ∈ Finset.range n, ((-1 : ℝ) ^ i) • (x (i+1) - a) = (2 : ℝ) • (o 0 - a) := by
  rw [alt_sum_of_steps n (class_cycle_steps hcx hco hA hL hR hd hax), hco, hn.neg_one_pow, neg_one_smul,
    sub_neg_eq_add, two_smul]

end OMA.Erdos827P40.Br

namespace OMA.Erdos827P40
open Erdos827 EuclideanGeometry Finset
open scoped Classical

/-- **class_excess_le_108** (per-class arithmetic): k = 4q + e ≤ 36 with q + e ≥ 1 gives
k (k - 12) + 108 ≤ 108 (q + e). For a class with q four-cycle components, the other components having e edges
in total, E := (#components - 1) + #(degree-2 vertices outside 4-cycles) ≥ q + e - 1, so k(k-12)^+ ≤ 108 E. -/
theorem class_excess_le_108 (q e : ℕ) (hv : 4 * q + e ≤ 36) (h1 : 1 ≤ q + e) :
    (4 * q + e) * (4 * q + e - 12) + 108 ≤ 108 * (q + e) := by
  have hq : q ≤ 9 := by omega
  have he : e ≤ 36 := by omega
  interval_cases q <;> interval_cases e <;> omega

/-- **H3_at_of_rank_budget**: if EX ≤ 108·E, E + c ≤ 90 and D ≤ 7·c (stated with S = 2D: S ≤ 14 c), the H3
conclusion holds at a. (E = Σ over classes ≥ 13 of merges + non-4-cycle degree-2 vertices, bounded via
class_excess_le_108; c = rank of the D-incidence equations. Numerically E + c ≤ 73 and D/c ≤ 6.44, see p36/NOTES.md.) -/
theorem H3_at_of_rank_budget (X : Finset ℝ²) (hX : X.card = 37) (gp : InGeneralPosition (X : Set ℝ²))
    (a : ℝ²) (ha : a ∈ X) (E c : ℕ) (hEX : EX X a ≤ 108 * E) (hrank : E + c ≤ 90)
    (hcost : S X a ≤ 14 * c) :
    2 * (∑ T ∈ (X.powersetCard 3).filter (a ∈ ·),
    (((X.powersetCard 3).filter (fun U => a ∈ U ∧
    ∃ r, OnCircleOfRadius T r ∧ OnCircleOfRadius U r)).card - 12)) +
    21 * (∑ B ∈ (X.powersetCard 2).filter (a ∈ ·), ((((X.powersetCard 3).filter (B ⊆ ·)) ×ˢ
    ((X.powersetCard 3).filter (B ⊆ ·))).filter (fun x => x.2 ≠ x.1 ∧
    ∃ r, OnCircleOfRadius x.1 r ∧ OnCircleOfRadius x.2 r)).card) ≤ 26963 := by
  change 2 * EX X a + 21 * S X a ≤ 26963
  have := S_le_1224 X hX gp a ha
  omega

end OMA.Erdos827P40

#print axioms OMA.Erdos827P40.Br.alt_sum_of_steps
#print axioms OMA.Erdos827P40.Br.even_cycle_alt_sum
#print axioms OMA.Erdos827P40.Br.odd_cycle_centre
#print axioms OMA.Erdos827P40.class_excess_le_108
#print axioms OMA.Erdos827P40.H3_at_of_rank_budget

/- # Prover 37: the class → E link in Lean (Goal A), and the remaining budget (Goal B)

Cyc4 C a T: the triple T = {a,x,y} of class C is an edge of a 4-cycle x–y–x'–y'–x of the class graph
(vertices X \ {a}, edges = triples of the class). F4 C a = number of such edges, E4c C a = 4|C| - 4 - 3 F4
(= 4·(k - 1 - 3q), q = number of 4-cycle components, since each 4-cycle component has 4 edges), and
E4 X a = Σ over radius classes with ≥ 13 triples of E4c. P36's E_c (components - 1 + degree-2 vertices
outside 4-cycles) is ≥ E4c / 4 (it also counts non-4 cycles), so EX_le_27_E4 (EX ≤ 108 · (E4/4)) is the
P36 link EX ≤ 108·E, for real classes, in a stronger form. -/

namespace OMA.Erdos827P40
open Erdos827 EuclideanGeometry Finset
open scoped Classical

/-- T is an edge of a 4-cycle of the class graph of C at a. -/
def Cyc4 (C : Finset (Finset ℝ²)) (a : ℝ²) (T : Finset ℝ²) : Prop :=
  ∃ x y x' y' : ℝ², T = {a, x, y} ∧ ({a, x', y} : Finset ℝ²) ∈ C ∧ ({a, x', y'} : Finset ℝ²) ∈ C ∧
    ({a, x, y'} : Finset ℝ²) ∈ C ∧ x ≠ x' ∧ y ≠ y'

/-- Number of 4-cycle edges of the class C. -/
noncomputable def F4 (C : Finset (Finset ℝ²)) (a : ℝ²) : ℕ := (C.filter (Cyc4 C a)).card

/-- Four times the per-class merge budget: 4|C| - 4 - 3·F4 (= 4(k - 1 - 3q)). -/
noncomputable def E4c (C : Finset (Finset ℝ²)) (a : ℝ²) : ℕ := 4 * C.card - 4 - 3 * F4 C a

/-- The radius classes at a. -/
noncomputable def classes (X : Finset ℝ²) (a : ℝ²) : Finset (Finset (Finset ℝ²)) :=
  ((X.powersetCard 3).filter (a ∈ ·)).image (cls X a)

/-- Four times the total merge budget E over classes with ≥ 13 triples. -/
noncomputable def E4 (X : Finset ℝ²) (a : ℝ²) : ℕ :=
  ∑ C ∈ (classes X a).filter (fun C => 13 ≤ C.card), E4c C a

theorem F4_le_card (C : Finset (Finset ℝ²)) (a : ℝ²) : F4 C a ≤ C.card := card_filter_le _ _

/-- Dictionary with P36: a class with q four-cycle components (F4 = 4q) and e further edges has
E4c = 4 (q + e - 1). -/
theorem E4c_eq_of (C : Finset (Finset ℝ²)) (a : ℝ²) (q e : ℕ) (hF : F4 C a = 4 * q)
    (hk : C.card = 4 * q + e) (h1 : 1 ≤ q + e) : E4c C a = 4 * (q + e - 1) := by
  unfold E4c; rw [hF, hk]; omega

/-- Per-class arithmetic: for 13 ≤ k ≤ 36 and F ≤ k, k(k-12) ≤ 27 (4k - 4 - 3F). (Roots of k² - 39k + 108: 3, 36.) -/
theorem class_excess_le_27 (k F : ℕ) (hk : k ≤ 36) (hk13 : 13 ≤ k) (hF : F ≤ k) :
    k * (k - 12) ≤ 27 * (4 * k - 4 - 3 * F) := by
  interval_cases k <;> omega

/-- Per class: k (k - 12)^+ ≤ 27 · E4c for every actual radius class at a (k = |cls X a T0| ≤ 36). -/
theorem cls_excess_le_E4c (X : Finset ℝ²) (hX : X.card = 37) (gp : InGeneralPosition (X : Set ℝ²))
    (a : ℝ²) (ha : a ∈ X) (T0 : Finset ℝ²) (hT0 : T0.card = 3) (h13 : 13 ≤ (cls X a T0).card) :
    (cls X a T0).card * ((cls X a T0).card - 12) ≤ 27 * E4c (cls X a T0) a :=
  class_excess_le_27 _ _ (cls_card_le_36 X gp a ha hX T0 hT0) h13 (F4_le_card _ _)

theorem fiber_sum (X : Finset ℝ²) (a : ℝ²) (C : Finset (Finset ℝ²))
    (hC : C ∈ classes X a) :
    ∑ T ∈ ((X.powersetCard 3).filter (a ∈ ·)).filter (fun T => cls X a T = C), ((cls X a T).card - 12)
      = C.card * (C.card - 12) := by
  obtain ⟨T0, hT0A, rfl⟩ := mem_image.mp hC
  have hT03 := (mem_powersetCard.mp (mem_filter.mp hT0A).1).2
  rcases (cls X a T0).eq_empty_or_nonempty with he | hne
  · rw [he, card_empty, zero_mul]
    exact sum_eq_zero (fun T hT => by simp [(mem_filter.mp hT).2])
  · rw [sum_congr rfl (fun T hT => by rw [(mem_filter.mp hT).2]), sum_const, smul_eq_mul,
      fiber_eq hT03 hne]

/-- **EX_le_27_E4** (Goal A): EX X a ≤ 27 · E4 X a, i.e. EX ≤ 108 · E with E = E4/4 = Σ_{classes k ≥ 13} (k - 1 - 3q). -/
theorem EX_le_27_E4 (X : Finset ℝ²) (hX : X.card = 37) (gp : InGeneralPosition (X : Set ℝ²))
    (a : ℝ²) (ha : a ∈ X) : EX X a ≤ 27 * E4 X a := by
  have h1 : EX X a = ∑ C ∈ classes X a, C.card * (C.card - 12) := by
    unfold EX
    rw [← sum_fiberwise_of_maps_to (s := (X.powersetCard 3).filter (a ∈ ·)) (t := classes X a)
      (g := fun T => cls X a T) (fun T hT => mem_image_of_mem _ hT)]
    exact sum_congr rfl (fun C hC => fiber_sum X a C hC)
  rw [h1, ← sum_filter_add_sum_filter_not (classes X a) (fun C => 13 ≤ C.card)]
  have h2 : ∑ C ∈ (classes X a).filter (fun C => ¬ 13 ≤ C.card), C.card * (C.card - 12) = 0 :=
    sum_eq_zero (fun C hC => by
      have := (mem_filter.mp hC).2
      rw [Nat.sub_eq_zero_of_le (by omega), mul_zero])
  rw [h2, add_zero, E4, mul_sum]
  refine sum_le_sum (fun C hC => ?_)
  obtain ⟨hCc, h13⟩ := mem_filter.mp hC
  obtain ⟨T0, hT0A, rfl⟩ := mem_image.mp hCc
  exact cls_excess_le_E4c X hX gp a ha T0 (mem_powersetCard.mp (mem_filter.mp hT0A).1).2 h13

/-- H3 at a from the purely combinatorial budget 27·E4 + 21·D ≤ 13481 (stated as 54·E4 + 21·S ≤ 26963). -/
theorem H3_at_of_E4 (X : Finset ℝ²) (hX : X.card = 37) (gp : InGeneralPosition (X : Set ℝ²))
    (a : ℝ²) (ha : a ∈ X) (h : 54 * E4 X a + 21 * S X a ≤ 26963) :
    2 * (∑ T ∈ (X.powersetCard 3).filter (a ∈ ·),
    (((X.powersetCard 3).filter (fun U => a ∈ U ∧
    ∃ r, OnCircleOfRadius T r ∧ OnCircleOfRadius U r)).card - 12)) +
    21 * (∑ B ∈ (X.powersetCard 2).filter (a ∈ ·), ((((X.powersetCard 3).filter (B ⊆ ·)) ×ˢ
    ((X.powersetCard 3).filter (B ⊆ ·))).filter (fun x => x.2 ≠ x.1 ∧
    ∃ r, OnCircleOfRadius x.1 r ∧ OnCircleOfRadius x.2 r)).card) ≤ 26963 := by
  change 2 * EX X a + 21 * S X a ≤ 26963
  have := EX_le_27_E4 X hX gp a ha
  omega

/-- P36's rank-budget reduction with the EX ≤ 108·E hypothesis now discharged (E ≥ E4/4 any natural). -/
theorem H3_at_of_rank_budget' (X : Finset ℝ²) (hX : X.card = 37) (gp : InGeneralPosition (X : Set ℝ²))
    (a : ℝ²) (ha : a ∈ X) (E c : ℕ) (hE : E4 X a ≤ 4 * E) (hrank : E + c ≤ 90)
    (hcost : S X a ≤ 14 * c) :
    2 * (∑ T ∈ (X.powersetCard 3).filter (a ∈ ·),
    (((X.powersetCard 3).filter (fun U => a ∈ U ∧
    ∃ r, OnCircleOfRadius T r ∧ OnCircleOfRadius U r)).card - 12)) +
    21 * (∑ B ∈ (X.powersetCard 2).filter (a ∈ ·), ((((X.powersetCard 3).filter (B ⊆ ·)) ×ˢ
    ((X.powersetCard 3).filter (B ⊆ ·))).filter (fun x => x.2 ≠ x.1 ∧
    ∃ r, OnCircleOfRadius x.1 r ∧ OnCircleOfRadius x.2 r)).card) ≤ 26963 :=
  OMA.Erdos827P40.H3_at_of_rank_budget X hX gp a ha E c
    (le_trans (EX_le_27_E4 X hX gp a ha) (by omega)) hrank hcost

/-! ## Geometry of the 4-cycle edges (uses NoFourConcyclic and P34's four_cycle_parallelogram_conic) -/

lemma ne_of_card3 {a b c : ℝ²} (h : ({a, b, c} : Finset ℝ²).card = 3) : a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  refine ⟨?_, ?_, ?_⟩
  · rintro rfl
    rw [Finset.insert_eq_of_mem (show a ∈ ({a, c} : Finset ℝ²) by simp)] at h
    have := Finset.card_le_two (a := a) (b := c); omega
  · rintro rfl
    rw [Finset.insert_eq_of_mem (show a ∈ ({b, a} : Finset ℝ²) by simp)] at h
    have := Finset.card_le_two (a := b) (b := a); omega
  · rintro rfl
    rw [Finset.insert_eq_of_mem (Finset.mem_singleton_self b)] at h
    have := Finset.card_le_two (a := a) (b := b); omega

lemma no_four {X : Finset ℝ²} (gp : InGeneralPosition (X : Set ℝ²)) {p q s t o : ℝ²} {r : ℝ}
    (hp : p ∈ X) (hq : q ∈ X) (hs : s ∈ X) (ht : t ∈ X)
    (hpq : p ≠ q) (hps : p ≠ s) (hpt : p ≠ t) (hqs : q ≠ s) (hqt : q ≠ t) (hst : s ≠ t)
    (h1 : dist p o = r) (h2 : dist q o = r) (h3 : dist s o = r) (h4 : dist t o = r) : False := by
  apply gp.2 (↑({p, q, s, t} : Finset ℝ²) : Set ℝ²)
  · intro w hw
    simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    rcases hw with rfl | rfl | rfl | rfl <;> assumption
  · rw [Set.ncard_coe_finset, card_insert_of_notMem (by simp [hpq, hps, hpt]),
      card_insert_of_notMem (by simp [hqs, hqt]), card_pair hst]
  · refine ⟨o, r, ?_⟩
    intro w hw
    simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    rcases hw with rfl | rfl | rfl | rfl <;> assumption

/-- **cyc4_parallelogram_conic**: every 4-cycle edge {a,x,y} of an actual radius class at a closes a
parallelogram x + x' = y + y' with x, x', y, y', a on one rectangular conic on which {x,x'} and {y,y'} are
centre-symmetric pairs. -/
theorem cyc4_parallelogram_conic (X : Finset ℝ²) (gp : InGeneralPosition (X : Set ℝ²)) (a : ℝ²)
    (T0 : Finset ℝ²) (hT0 : T0.card = 3) (T : Finset ℝ²) (hT : T ∈ cls X a T0)
    (hc : Cyc4 (cls X a T0) a T) :
    ∃ x y x' y' : ℝ², T = {a, x, y} ∧ x ≠ x' ∧ y ≠ y' ∧ x + x' = y + y' ∧
    ∃ A B D E F : ℝ, (A ≠ 0 ∨ B ≠ 0) ∧
      (∀ p ∈ ({a, x, x', y, y'} : Finset ℝ²),
        A * (p 0 ^ 2 - p 1 ^ 2) + 2 * B * (p 0 * p 1) + D * p 0 + E * p 1 + F = 0) ∧
      (A ^ 2 + B ^ 2) * (x 0 + x' 0) + (A * D + B * E) = 0 ∧
      (A ^ 2 + B ^ 2) * (x 1 + x' 1) - (A * E - B * D) = 0 ∧
      (A ^ 2 + B ^ 2) * (y 0 + y' 0) + (A * D + B * E) = 0 ∧
      (A ^ 2 + B ^ 2) * (y 1 + y' 1) - (A * E - B * D) = 0 := by
  obtain ⟨x, y, x', y', rfl, m2, m3, m4, hxx, hyy⟩ := hc
  obtain ⟨p1, -, r, t1, o1⟩ := mem_filter.mp hT
  obtain ⟨p2, -, r2, t2, o2⟩ := mem_filter.mp m2
  obtain ⟨p3, -, r3, t3, o3⟩ := mem_filter.mp m3
  obtain ⟨p4, -, r4, t4, o4⟩ := mem_filter.mp m4
  have e2 := radius_unique hT0 t1 t2
  have e3 := radius_unique hT0 t1 t3
  have e4 := radius_unique hT0 t1 t4
  subst e2; subst e3; subst e4
  obtain ⟨s1, c1⟩ := mem_powersetCard.mp p1
  obtain ⟨s2, c2⟩ := mem_powersetCard.mp p2
  obtain ⟨s3, c3⟩ := mem_powersetCard.mp p3
  obtain ⟨s4, c4⟩ := mem_powersetCard.mp p4
  obtain ⟨hax, hay, hxy⟩ := ne_of_card3 c1
  obtain ⟨hax', -, hx'y⟩ := ne_of_card3 c2
  obtain ⟨-, hay', hx'y'⟩ := ne_of_card3 c3
  obtain ⟨-, -, hxy'⟩ := ne_of_card3 c4
  have aX : a ∈ X := s1 (by simp)
  have xX : x ∈ X := s1 (by simp)
  have yX : y ∈ X := s1 (by simp)
  have x'X : x' ∈ X := s2 (by simp)
  have y'X : y' ∈ X := s3 (by simp)
  have q1 : OnCircleOfRadius {a, y, x} r := by rw [Finset.pair_comm]; exact o1
  have q2 : OnCircleOfRadius {a, y, x'} r := by rw [Finset.pair_comm]; exact o2
  have q3 : OnCircleOfRadius {a, y', x'} r := by rw [Finset.pair_comm]; exact o3
  have q4 : OnCircleOfRadius {a, y', x} r := by rw [Finset.pair_comm]; exact o4
  refine ⟨x, y, x', y', rfl, hxx, hyy, ?_⟩
  exact OMA.Erdos827P40.Br.four_cycle_parallelogram_conic hay hay' hax hax' q1 q2 q3 q4
    (fun ⟨o, h1, h2, h3, h4⟩ => no_four gp aX yX xX x'X hay hax hax' (Ne.symm hxy) (Ne.symm hx'y) hxx h1 h2 h3 h4)
    (fun ⟨o, h1, h2, h3, h4⟩ => no_four gp aX x'X yX y'X hax' hay hay' hx'y hx'y' hyy h1 h2 h3 h4)
    (fun ⟨o, h1, h2, h3, h4⟩ => no_four gp aX y'X x'X xX hay' hax' hax (Ne.symm hx'y') (Ne.symm hxy') (Ne.symm hxx) h1 h2 h3 h4)
    (fun ⟨o, h1, h2, h3, h4⟩ => no_four gp aX xX y'X yX hax hay' hay hxy' hxy (Ne.symm hyy) h1 h2 h3 h4)

end OMA.Erdos827P40

#print axioms OMA.Erdos827P40.class_excess_le_27
#print axioms OMA.Erdos827P40.cls_excess_le_E4c
#print axioms OMA.Erdos827P40.EX_le_27_E4
#print axioms OMA.Erdos827P40.H3_at_of_E4
#print axioms OMA.Erdos827P40.H3_at_of_rank_budget'
#print axioms OMA.Erdos827P40.cyc4_parallelogram_conic


/- # Prover 40: formal "4·Q4 ≤ D" (every 4-cycle edge of a class has both class-neighbours), and E ≤ 5 ⇒ H3. -/

namespace OMA.Erdos827P40
open Erdos827 EuclideanGeometry Finset
open scoped Classical

private lemma card_three_ne {a x y : ℝ²} (h : ({a, x, y} : Finset ℝ²).card = 3) :
    a ≠ x ∧ a ≠ y ∧ x ≠ y := by
  refine ⟨?_, ?_, ?_⟩
  · rintro rfl
    have : ({a, a, y} : Finset ℝ²) = {a, y} := by simp
    rw [this] at h
    have := card_le_two (a := a) (b := y); omega
  · rintro rfl
    have : ({a, x, a} : Finset ℝ²) = {a, x} := by
      ext z; simp only [mem_insert, mem_singleton]; tauto
    rw [this] at h
    have := card_le_two (a := a) (b := x); omega
  · rintro rfl
    have : ({a, x, x} : Finset ℝ²) = {a, x} := by simp
    rw [this] at h
    have := card_le_two (a := a) (b := x); omega

/-- A 4-cycle edge T of a class has a class-mate across each of its two edges through a: nbr T ≥ 2
(hence = 2 by nbr_le_two). -/
theorem cyc4_nbr_ge_two {X : Finset ℝ²} {a : ℝ²} {T0 T : Finset ℝ²} (hT0 : T0.card = 3)
    (hT : T ∈ cls X a T0) (hc : Cyc4 (cls X a T0) a T) : 2 ≤ nbr X a T := by
  obtain ⟨x, y, x', y', rfl, h1, -, h3, hxx, hyy⟩ := hc
  have hT3 := (mem_powersetCard.mp (mem_filter.mp hT).1).2
  obtain ⟨hax, hay, hxy⟩ := card_three_ne hT3
  have hV1 := (mem_powersetCard.mp (mem_filter.mp h1).1).2
  have hV3 := (mem_powersetCard.mp (mem_filter.mp h3).1).2
  obtain ⟨hax', -, hx'y⟩ := card_three_ne hV1
  obtain ⟨-, hay', hxy'⟩ := card_three_ne hV3
  have herase : ({a, x, y} : Finset ℝ²).erase a = {x, y} := by
    ext z; simp only [mem_erase, mem_insert, mem_singleton]
    constructor
    · rintro ⟨hz, h | h | h⟩
      · exact absurd h hz
      · exact Or.inl h
      · exact Or.inr h
    · rintro (h | h)
      · exact ⟨by rw [h]; exact Ne.symm hax, Or.inr (Or.inl h)⟩
      · exact ⟨by rw [h]; exact Ne.symm hay, Or.inr (Or.inr h)⟩
  unfold nbr
  rw [herase, sum_pair hxy]
  have pos1 : 1 ≤ ((X.powersetCard 3).filter (fun V => ({a, y} : Finset ℝ²) ⊆ V ∧ V ≠ {a, x, y} ∧
      ∃ r, OnCircleOfRadius ({a, x, y} : Finset ℝ²) r ∧ OnCircleOfRadius V r)).card := by
    refine card_pos.mpr ⟨{a, x', y}, mem_filter.mpr ⟨(mem_filter.mp h1).1, ?_, ?_,
      cls_same hT0 hT h1⟩⟩
    · intro z hz; simp only [mem_insert, mem_singleton] at hz ⊢; tauto
    · intro hV
      have hm : x' ∈ ({a, x, y} : Finset ℝ²) := hV ▸ (by simp)
      simp only [mem_insert, mem_singleton] at hm
      rcases hm with h | h | h
      · exact hax' h.symm
      · exact hxx h.symm
      · exact hx'y h
  have pos2 : 1 ≤ ((X.powersetCard 3).filter (fun V => ({a, x} : Finset ℝ²) ⊆ V ∧ V ≠ {a, x, y} ∧
      ∃ r, OnCircleOfRadius ({a, x, y} : Finset ℝ²) r ∧ OnCircleOfRadius V r)).card := by
    refine card_pos.mpr ⟨{a, x, y'}, mem_filter.mpr ⟨(mem_filter.mp h3).1, ?_, ?_,
      cls_same hT0 hT h3⟩⟩
    · intro z hz; simp only [mem_insert, mem_singleton] at hz ⊢; tauto
    · intro hV
      have hm : y' ∈ ({a, x, y} : Finset ℝ²) := hV ▸ (by simp)
      simp only [mem_insert, mem_singleton] at hm
      rcases hm with h | h | h
      · exact hay' h.symm
      · exact hxy' h.symm
      · exact hyy h.symm
  omega

/-- Per class: 2·F4 ≤ Σ_{T ∈ C} nbr T. -/
theorem two_F4_le_nbr_sum {X : Finset ℝ²} {a : ℝ²} {T0 : Finset ℝ²} (hT0 : T0.card = 3) :
    2 * F4 (cls X a T0) a ≤ ∑ T ∈ cls X a T0, nbr X a T := by
  unfold F4
  calc 2 * ((cls X a T0).filter (Cyc4 (cls X a T0) a)).card
      = ∑ T ∈ (cls X a T0).filter (Cyc4 (cls X a T0) a), 2 := by rw [sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ T ∈ (cls X a T0).filter (Cyc4 (cls X a T0) a), nbr X a T :=
        sum_le_sum (fun T hT => cyc4_nbr_ge_two hT0 (mem_filter.mp hT).1 (mem_filter.mp hT).2)
    _ ≤ ∑ T ∈ cls X a T0, nbr X a T := sum_le_sum_of_subset (filter_subset _ _)

/-- **4·Q4 ≤ D** (formal): 2·Σ_{classes C at a} F4 C ≤ S X a (= 2 D_a). Since 4-cycle components of a class are
vertex-disjoint with 4 edges each, Σ F4 = 4·Q4, so Q4 ≤ D/4 ≤ 153. -/
theorem two_F4_sum_le_S (X : Finset ℝ²) (a : ℝ²) (ha : a ∈ X) :
    2 * ∑ C ∈ classes X a, F4 C a ≤ S X a := by
  set A := (X.powersetCard 3).filter (a ∈ ·) with hA
  have hmaps : ∀ T ∈ A, cls X a T ∈ classes X a := fun T hT => mem_image_of_mem _ hT
  rw [S_eq_sum_nbr X a ha, ← hA, ← sum_fiberwise_of_maps_to hmaps, mul_sum]
  refine sum_le_sum (fun C hC => ?_)
  obtain ⟨T0, hT0A, rfl⟩ := mem_image.mp hC
  have hT03 := (mem_powersetCard.mp (mem_filter.mp hT0A).1).2
  rcases (cls X a T0).eq_empty_or_nonempty with he | hne
  · have : F4 (cls X a T0) a = 0 := by unfold F4; rw [he]; rfl
    rw [this]; exact Nat.zero_le _
  · rw [hA, fiber_eq hT03 hne]
    exact two_F4_le_nbr_sum hT03

/-- **E ≤ 5 ⇒ H3** (no hypothesis on D): E4 ≤ 23 gives the verbatim H3 conclusion at a (uses S ≤ 1224). -/
theorem H3_at_of_E4_le_23 (X : Finset ℝ²) (hX : X.card = 37) (gp : InGeneralPosition (X : Set ℝ²))
    (a : ℝ²) (ha : a ∈ X) (h : E4 X a ≤ 23) :
    2 * (∑ T ∈ (X.powersetCard 3).filter (a ∈ ·),
    (((X.powersetCard 3).filter (fun U => a ∈ U ∧
    ∃ r, OnCircleOfRadius T r ∧ OnCircleOfRadius U r)).card - 12)) +
    21 * (∑ B ∈ (X.powersetCard 2).filter (a ∈ ·), ((((X.powersetCard 3).filter (B ⊆ ·)) ×ˢ
    ((X.powersetCard 3).filter (B ⊆ ·))).filter (fun x => x.2 ≠ x.1 ∧
    ∃ r, OnCircleOfRadius x.1 r ∧ OnCircleOfRadius x.2 r)).card) ≤ 26963 := by
  have hS := S_le_1224 X hX gp a ha
  exact H3_at_of_E4 X hX gp a ha (by omega)

/-- Threshold table (E = E4/4, D = S/2): (D ≤ 351 ∧ E ≤ 56), (D ≤ 400 ∧ E ≤ 47), (D ≤ 500 ∧ E ≤ 27),
(D ≤ 612 ∧ E ≤ 5) each give H3 at a; D ≤ 249 gives it unconditionally (H3_at_of_S_le_498). -/
theorem H3_at_of_table (X : Finset ℝ²) (hX : X.card = 37) (gp : InGeneralPosition (X : Set ℝ²))
    (a : ℝ²) (ha : a ∈ X)
    (h : S X a ≤ 498 ∨ (S X a ≤ 702 ∧ E4 X a ≤ 224) ∨ (S X a ≤ 800 ∧ E4 X a ≤ 188) ∨
      (S X a ≤ 1000 ∧ E4 X a ≤ 108) ∨ E4 X a ≤ 23) :
    2 * (∑ T ∈ (X.powersetCard 3).filter (a ∈ ·),
    (((X.powersetCard 3).filter (fun U => a ∈ U ∧
    ∃ r, OnCircleOfRadius T r ∧ OnCircleOfRadius U r)).card - 12)) +
    21 * (∑ B ∈ (X.powersetCard 2).filter (a ∈ ·), ((((X.powersetCard 3).filter (B ⊆ ·)) ×ˢ
    ((X.powersetCard 3).filter (B ⊆ ·))).filter (fun x => x.2 ≠ x.1 ∧
    ∃ r, OnCircleOfRadius x.1 r ∧ OnCircleOfRadius x.2 r)).card) ≤ 26963 := by
  rcases h with h | h | h | h | h
  · exact H3_at_of_S_le_498 X hX gp a ha h
  · exact H3_at_of_E4 X hX gp a ha (by omega)
  · exact H3_at_of_E4 X hX gp a ha (by omega)
  · exact H3_at_of_E4 X hX gp a ha (by omega)
  · exact H3_at_of_E4_le_23 X hX gp a ha h

end OMA.Erdos827P40

#print axioms OMA.Erdos827P40.cyc4_nbr_ge_two
#print axioms OMA.Erdos827P40.two_F4_le_nbr_sum
#print axioms OMA.Erdos827P40.two_F4_sum_le_S
#print axioms OMA.Erdos827P40.H3_at_of_E4_le_23
#print axioms OMA.Erdos827P40.H3_at_of_table


/- # Prover 40c: H3 reductions under a per-class bound on the number of disjoint 4-cycles.
NB: "q ≤ 6 per class" is FALSE (P39: poor_3big_30_30_22 has k = 30 classes with 7 disjoint 4-cycles, 4+3 and 5+2
over two conics, GP at 40 digits). q ≤ 8 / q ≤ 7 are open; these lemmas say what they would give. -/

namespace OMA.Erdos827P40
open Erdos827 EuclideanGeometry Finset
open scoped Classical

theorem class_excess_q8 (k F : ℕ) (hk : k ≤ 36) (hk13 : 13 ≤ k) (hF : F ≤ k) (hFq : F ≤ 32) :
    7 * (k * (k - 12)) ≤ 160 * (4 * k - 4 - 3 * F) := by
  interval_cases k <;> omega

/-- If every class with ≥ 13 triples has at most 8 four-cycles (F4 ≤ 32), then 7·EX ≤ 160·E4. -/
theorem EX_le_E4_q8 (X : Finset ℝ²) (hX : X.card = 37) (gp : InGeneralPosition (X : Set ℝ²))
    (a : ℝ²) (ha : a ∈ X) (hq : ∀ C ∈ classes X a, 13 ≤ C.card → F4 C a ≤ 32) :
    7 * EX X a ≤ 160 * E4 X a := by
  have h1 : EX X a = ∑ C ∈ classes X a, C.card * (C.card - 12) := by
    unfold EX
    rw [← sum_fiberwise_of_maps_to (s := (X.powersetCard 3).filter (a ∈ ·)) (t := classes X a)
      (g := fun T => cls X a T) (fun T hT => mem_image_of_mem _ hT)]
    exact sum_congr rfl (fun C hC => fiber_sum X a C hC)
  rw [h1, ← sum_filter_add_sum_filter_not (classes X a) (fun C => 13 ≤ C.card)]
  have h2 : ∑ C ∈ (classes X a).filter (fun C => ¬ 13 ≤ C.card), C.card * (C.card - 12) = 0 :=
    sum_eq_zero (fun C hC => by
      have := (mem_filter.mp hC).2
      rw [Nat.sub_eq_zero_of_le (by omega), mul_zero])
  rw [h2, add_zero, E4, mul_sum, mul_sum]
  refine sum_le_sum (fun C hC => ?_)
  obtain ⟨hCc, h13⟩ := mem_filter.mp hC
  have hqC := hq C hCc h13
  obtain ⟨T0, hT0A, rfl⟩ := mem_image.mp hCc
  have hT03 := (mem_powersetCard.mp (mem_filter.mp hT0A).1).2
  exact class_excess_q8 _ _ (cls_card_le_36 X gp a ha hX T0 hT03) h13 (F4_le_card _ _) hqC

theorem class_excess_q7 (k F : ℕ) (hk : k ≤ 36) (hk13 : 13 ≤ k) (hF : F ≤ k) (hFq : F ≤ 28) :
    3 * (k * (k - 12)) ≤ 56 * (4 * k - 4 - 3 * F) := by
  interval_cases k <;> omega

/-- If every class with ≥ 13 triples has at most 7 four-cycles (F4 ≤ 28), then 3·EX ≤ 56·E4. -/
theorem EX_le_E4_q7 (X : Finset ℝ²) (hX : X.card = 37) (gp : InGeneralPosition (X : Set ℝ²))
    (a : ℝ²) (ha : a ∈ X) (hq : ∀ C ∈ classes X a, 13 ≤ C.card → F4 C a ≤ 28) :
    3 * EX X a ≤ 56 * E4 X a := by
  have h1 : EX X a = ∑ C ∈ classes X a, C.card * (C.card - 12) := by
    unfold EX
    rw [← sum_fiberwise_of_maps_to (s := (X.powersetCard 3).filter (a ∈ ·)) (t := classes X a)
      (g := fun T => cls X a T) (fun T hT => mem_image_of_mem _ hT)]
    exact sum_congr rfl (fun C hC => fiber_sum X a C hC)
  rw [h1, ← sum_filter_add_sum_filter_not (classes X a) (fun C => 13 ≤ C.card)]
  have h2 : ∑ C ∈ (classes X a).filter (fun C => ¬ 13 ≤ C.card), C.card * (C.card - 12) = 0 :=
    sum_eq_zero (fun C hC => by
      have := (mem_filter.mp hC).2
      rw [Nat.sub_eq_zero_of_le (by omega), mul_zero])
  rw [h2, add_zero, E4, mul_sum, mul_sum]
  refine sum_le_sum (fun C hC => ?_)
  obtain ⟨hCc, h13⟩ := mem_filter.mp hC
  have hqC := hq C hCc h13
  obtain ⟨T0, hT0A, rfl⟩ := mem_image.mp hCc
  have hT03 := (mem_powersetCard.mp (mem_filter.mp hT0A).1).2
  exact class_excess_q7 _ _ (cls_card_le_36 X gp a ha hX T0 hT03) h13 (F4_le_card _ _) hqC

/-- q ≤ 8 per big class ⇒ (320·E4 + 147·S ≤ 188741 ⇒ H3). In D/E terms (E = E4/4, D = S/2): 1280·E + 294·D ≤ 188741. -/
theorem H3_at_of_q8 (X : Finset ℝ²) (hX : X.card = 37) (gp : InGeneralPosition (X : Set ℝ²))
    (a : ℝ²) (ha : a ∈ X) (hq : ∀ C ∈ classes X a, 13 ≤ C.card → F4 C a ≤ 32)
    (h : 320 * E4 X a + 147 * S X a ≤ 188741) :
    2 * (∑ T ∈ (X.powersetCard 3).filter (a ∈ ·),
    (((X.powersetCard 3).filter (fun U => a ∈ U ∧
    ∃ r, OnCircleOfRadius T r ∧ OnCircleOfRadius U r)).card - 12)) +
    21 * (∑ B ∈ (X.powersetCard 2).filter (a ∈ ·), ((((X.powersetCard 3).filter (B ⊆ ·)) ×ˢ
    ((X.powersetCard 3).filter (B ⊆ ·))).filter (fun x => x.2 ≠ x.1 ∧
    ∃ r, OnCircleOfRadius x.1 r ∧ OnCircleOfRadius x.2 r)).card) ≤ 26963 := by
  change 2 * EX X a + 21 * S X a ≤ 26963
  have := EX_le_E4_q8 X hX gp a ha hq
  omega

/-- q ≤ 8 per big class and E4 ≤ 27 (E ≤ 6) ⇒ H3, no hypothesis on D. -/
theorem H3_at_of_q8_E4_le_27 (X : Finset ℝ²) (hX : X.card = 37) (gp : InGeneralPosition (X : Set ℝ²))
    (a : ℝ²) (ha : a ∈ X) (hq : ∀ C ∈ classes X a, 13 ≤ C.card → F4 C a ≤ 32) (h : E4 X a ≤ 27) :
    2 * (∑ T ∈ (X.powersetCard 3).filter (a ∈ ·),
    (((X.powersetCard 3).filter (fun U => a ∈ U ∧
    ∃ r, OnCircleOfRadius T r ∧ OnCircleOfRadius U r)).card - 12)) +
    21 * (∑ B ∈ (X.powersetCard 2).filter (a ∈ ·), ((((X.powersetCard 3).filter (B ⊆ ·)) ×ˢ
    ((X.powersetCard 3).filter (B ⊆ ·))).filter (fun x => x.2 ≠ x.1 ∧
    ∃ r, OnCircleOfRadius x.1 r ∧ OnCircleOfRadius x.2 r)).card) ≤ 26963 := by
  have hS := S_le_1224 X hX gp a ha
  exact H3_at_of_q8 X hX gp a ha hq (by omega)

/-- q ≤ 7 per big class ⇒ (112·E4 + 63·S ≤ 80889 ⇒ H3). -/
theorem H3_at_of_q7 (X : Finset ℝ²) (hX : X.card = 37) (gp : InGeneralPosition (X : Set ℝ²))
    (a : ℝ²) (ha : a ∈ X) (hq : ∀ C ∈ classes X a, 13 ≤ C.card → F4 C a ≤ 28)
    (h : 112 * E4 X a + 63 * S X a ≤ 80889) :
    2 * (∑ T ∈ (X.powersetCard 3).filter (a ∈ ·),
    (((X.powersetCard 3).filter (fun U => a ∈ U ∧
    ∃ r, OnCircleOfRadius T r ∧ OnCircleOfRadius U r)).card - 12)) +
    21 * (∑ B ∈ (X.powersetCard 2).filter (a ∈ ·), ((((X.powersetCard 3).filter (B ⊆ ·)) ×ˢ
    ((X.powersetCard 3).filter (B ⊆ ·))).filter (fun x => x.2 ≠ x.1 ∧
    ∃ r, OnCircleOfRadius x.1 r ∧ OnCircleOfRadius x.2 r)).card) ≤ 26963 := by
  change 2 * EX X a + 21 * S X a ≤ 26963
  have := EX_le_E4_q7 X hX gp a ha hq
  omega

/-- q ≤ 7 per big class and E4 ≤ 33 (E ≤ 8) ⇒ H3, no hypothesis on D. -/
theorem H3_at_of_q7_E4_le_33 (X : Finset ℝ²) (hX : X.card = 37) (gp : InGeneralPosition (X : Set ℝ²))
    (a : ℝ²) (ha : a ∈ X) (hq : ∀ C ∈ classes X a, 13 ≤ C.card → F4 C a ≤ 28) (h : E4 X a ≤ 33) :
    2 * (∑ T ∈ (X.powersetCard 3).filter (a ∈ ·),
    (((X.powersetCard 3).filter (fun U => a ∈ U ∧
    ∃ r, OnCircleOfRadius T r ∧ OnCircleOfRadius U r)).card - 12)) +
    21 * (∑ B ∈ (X.powersetCard 2).filter (a ∈ ·), ((((X.powersetCard 3).filter (B ⊆ ·)) ×ˢ
    ((X.powersetCard 3).filter (B ⊆ ·))).filter (fun x => x.2 ≠ x.1 ∧
    ∃ r, OnCircleOfRadius x.1 r ∧ OnCircleOfRadius x.2 r)).card) ≤ 26963 := by
  have hS := S_le_1224 X hX gp a ha
  exact H3_at_of_q7 X hX gp a ha hq (by omega)

end OMA.Erdos827P40

#print axioms OMA.Erdos827P40.EX_le_E4_q8
#print axioms OMA.Erdos827P40.H3_at_of_q8
#print axioms OMA.Erdos827P40.H3_at_of_q8_E4_le_27
#print axioms OMA.Erdos827P40.EX_le_E4_q7
#print axioms OMA.Erdos827P40.H3_at_of_q7
#print axioms OMA.Erdos827P40.H3_at_of_q7_E4_le_33
