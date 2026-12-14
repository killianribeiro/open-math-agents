import FormalConjectures.ErdosProblems.«827»
import Mathlib

/-! # Erdős 827 n_five_le, poor case, H3 of prover 16's split (prover 21): combinatorial skeleton

See research/p21/NOTES.md. Geometric helpers (radius uniqueness, the per-edge "at most one partner" bound)
are copied from the merged proof proofs/...R2.H2.R2.H1.lean (prover 3 / prover 16). -/

open Erdos827 EuclideanGeometry Finset

namespace OMA.Erdos827P21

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

end OMA.Erdos827P21

