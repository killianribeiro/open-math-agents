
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
