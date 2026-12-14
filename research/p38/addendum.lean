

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
