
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
