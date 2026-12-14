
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
