
/-- The leaf's "no rich rectangular conic" hypothesis (verbatim from R1.H2). -/
def ConicCap (X : Finset ℝ²) : Prop :=
  ∀ (A B D E F : ℝ), (A ≠ 0 ∨ B ≠ 0) → ∀ Z ⊆ X,
    (∀ p ∈ Z, A * (p 0 ^ 2 - p 1 ^ 2) + 2 * B * (p 0 * p 1) + D * p 0 + E * p 1 + F = 0) →
    (∀ p ∈ Z, ∀ q ∈ Z, p ≠ q →
      (A ^ 2 + B ^ 2) * (p 0 + q 0) + (A * D + B * E) ≠ 0 ∨
      (A ^ 2 + B ^ 2) * (p 1 + q 1) - (A * E - B * D) ≠ 0) →
    Z.card ≤ 12

/-- q is the reflection of p in the centre of the conic rc A B D E F (cleared form). -/
def IsRefl (A B D E F : ℝ) (p q : ℝ²) : Prop :=
  (A ^ 2 + B ^ 2) * (p 0 + q 0) + (A * D + B * E) = 0 ∧
  (A ^ 2 + B ^ 2) * (p 1 + q 1) - (A * E - B * D) = 0

/-- Concyclicity determinant of p, q, r, s (zero iff concyclic or collinear). -/
def cdet (p q r s : ℝ²) : ℝ :=
  ((s 0 - p 0) ^ 2 + (s 1 - p 1) ^ 2) * cross3 p q r
  + ((q 0 - p 0) ^ 2 + (q 1 - p 1) ^ 2) * cross3 p r s
  - ((r 0 - p 0) ^ 2 + (r 1 - p 1) ^ 2) * cross3 p q s

lemma dist_coord (x y : ℝ²) : dist x y = Real.sqrt ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]

/-- Explicit circumcentre: if pqr is non-degenerate and cdet p q r s = 0, the four points lie on
one circle. -/
theorem cospherical_of_cdet {p q r s : ℝ²} (hk : cross3 p q r ≠ 0) (h : cdet p q r s = 0) :
    Cospherical (({p, q, r, s} : Finset ℝ²) : Set ℝ²) := by
  set k := cross3 p q r with hkd
  have hk' : k = (q 0 - p 0) * (r 1 - p 1) - (q 1 - p 1) * (r 0 - p 0) := by rw [hkd]; rfl
  set N0 := ((q 0 - p 0) ^ 2 + (q 1 - p 1) ^ 2) * (r 1 - p 1)
    - ((r 0 - p 0) ^ 2 + (r 1 - p 1) ^ 2) * (q 1 - p 1) with hN0
  set N1 := ((r 0 - p 0) ^ 2 + (r 1 - p 1) ^ 2) * (q 0 - p 0)
    - ((q 0 - p 0) ^ 2 + (q 1 - p 1) ^ 2) * (r 0 - p 0) with hN1
  let o : ℝ² := !₂[p 0 + N0 / (2 * k), p 1 + N1 / (2 * k)]
  have e0 : o 0 = p 0 + N0 / (2 * k) := rfl
  have e1 : o 1 = p 1 + N1 / (2 * k) := rfl
  have key : ∀ z : ℝ², ((z 0 - o 0) ^ 2 + (z 1 - o 1) ^ 2) - ((p 0 - o 0) ^ 2 + (p 1 - o 1) ^ 2)
      = (((z 0 - p 0) ^ 2 + (z 1 - p 1) ^ 2) * k - (z 0 - p 0) * N0 - (z 1 - p 1) * N1) / k := by
    intro z; rw [e0, e1]; field_simp; ring
  have hq : ((q 0 - p 0) ^ 2 + (q 1 - p 1) ^ 2) * k - (q 0 - p 0) * N0 - (q 1 - p 1) * N1 = 0 := by
    rw [hk', hN0, hN1]; ring
  have hr : ((r 0 - p 0) ^ 2 + (r 1 - p 1) ^ 2) * k - (r 0 - p 0) * N0 - (r 1 - p 1) * N1 = 0 := by
    rw [hk', hN0, hN1]; ring
  have hs : ((s 0 - p 0) ^ 2 + (s 1 - p 1) ^ 2) * k - (s 0 - p 0) * N0 - (s 1 - p 1) * N1 = 0 := by
    have : ((s 0 - p 0) ^ 2 + (s 1 - p 1) ^ 2) * k - (s 0 - p 0) * N0 - (s 1 - p 1) * N1
        = cdet p q r s := by
      rw [hk', hN0, hN1]; unfold cdet cross3; ring
    rw [this, h]
  refine ⟨o, dist p o, ?_⟩
  intro z hz
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff] at hz
  rw [dist_coord, dist_coord]
  congr 1
  have hz' : ((z 0 - p 0) ^ 2 + (z 1 - p 1) ^ 2) * k - (z 0 - p 0) * N0 - (z 1 - p 1) * N1 = 0 := by
    rcases hz with rfl | rfl | rfl | rfl
    · ring
    · exact hq
    · exact hr
    · exact hs
  have := key z
  rw [hz', zero_div] at this
  linarith

/-- No four concyclic: cdet of four distinct points of X (first three non-collinear) is nonzero. -/
theorem cdet_ne_zero {X : Finset ℝ²} (hC : NoFourConcyclic (X : Set ℝ²)) {p q r s : ℝ²}
    (hp : p ∈ X) (hq : q ∈ X) (hr : r ∈ X) (hs : s ∈ X) (hpq : p ≠ q) (hpr : p ≠ r) (hps : p ≠ s)
    (hqr : q ≠ r) (hqs : q ≠ s) (hrs : r ≠ s) (hk : cross3 p q r ≠ 0) : cdet p q r s ≠ 0 := by
  intro h
  have hsub : ((({p, q, r, s} : Finset ℝ²)) : Set ℝ²) ⊆ (X : Set ℝ²) := by
    intro z hz
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> assumption
  have hcard : ((({p, q, r, s} : Finset ℝ²)) : Set ℝ²).ncard = 4 := by
    rw [Set.ncard_coe_finset, Finset.card_insert_of_notMem (by simp [hpq, hpr, hps]),
      Finset.card_insert_of_notMem (by simp [hqr, hqs]), Finset.card_pair hrs]
  exact hC _ hsub hcard (cospherical_of_cdet hk h)
