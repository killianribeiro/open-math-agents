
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
