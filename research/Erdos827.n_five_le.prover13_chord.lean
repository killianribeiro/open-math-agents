import FormalConjectures.ErdosProblems.«827»
import Mathlib

/-! # Erdős 827 leaf H2: the chord model of a radius class (prover 13)

Fix a vertex a and a radius r. Every triangle {a, x, y} of circumradius r has its
circumcentre o on the circle Γ(a, r) = {o : dist a o = r}.

* centre_le_two: under no-four-concyclic, a centre o ∈ Γ(a, r) carries at most two points of
  X \ {a} at distance r; so each centre is the circumcentre of at most ONE triangle a x y.
* class_centres: if {a,x,y} and {a,x,z} (y ≠ z) both have circumradius r, with centres
  o, o', then o ≠ o' and o + o' = a + x (rhombus a o x o').

Hence the radius class at (a, r) is the chord graph of Γ(a, r): every point x ∈ X \ {a}
with dist a x < 2r is the chord {o, o'} of Γ with o + o' = a + x, a triangle a x y of
the class is a centre shared by the chords of x and y, every centre has chord-degree ≤ 2,
the class size is the number of centres of degree 2, and the class is a union of chord paths and
chord cycles. alt_sum_even_cycle: along a chord cycle of even length the points satisfy the
additive relation x₀ - x₁ + x₂ - ⋯ - x_{2m-1} = 0. -/

namespace OMA.Prover13_827
open Erdos827 EuclideanGeometry Finset

-- dist_sq_coord and centres_add copied verbatim from prover11_bridge (originally prover 4).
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


/-- A circle of radius r through a ∈ X contains at most two further points of X. -/
theorem centre_le_two {X : Finset ℝ²} (hX : NoFourConcyclic (X : Set ℝ²)) {a o : ℝ²} {r : ℝ}
    (ha : a ∈ X) (hao : dist a o = r) :
    ((X.erase a).filter (fun x => dist x o = r)).card ≤ 2 := by
  by_contra h
  rw [not_le] at h
  obtain ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz⟩ := Finset.two_lt_card.mp h
  simp only [Finset.mem_filter, Finset.mem_erase] at hx hy hz
  have hsub : ((({a, x, y, z} : Finset ℝ²)) : Set ℝ²) ⊆ (X : Set ℝ²) := by
    intro p hp
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact ha
    · exact hx.1.2
    · exact hy.1.2
    · exact hz.1.2
  have hcard : ((({a, x, y, z} : Finset ℝ²)) : Set ℝ²).ncard = 4 := by
    rw [Set.ncard_coe_finset]
    rw [Finset.card_insert_of_notMem (by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨Ne.symm hx.1.1, Ne.symm hy.1.1, Ne.symm hz.1.1⟩)]
    rw [Finset.card_insert_of_notMem (by simp [hxy, hxz])]
    rw [Finset.card_pair hyz]
  apply hX _ hsub hcard
  refine ⟨o, r, ?_⟩
  intro p hp
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact hao
  · exact hx.2
  · exact hy.2
  · exact hz.2

/-- Chord model. Two triangles of the same circumradius sharing the side a x with distinct
apexes y, z ∈ X have distinct circumcentres o, o', and o + o' = a + x. -/
theorem class_centres {X : Finset ℝ²} (hX : NoFourConcyclic (X : Set ℝ²)) {a x y z o o' : ℝ²}
    {r : ℝ} (ha : a ∈ X) (hx : x ∈ X) (hy : y ∈ X) (hz : z ∈ X)
    (hax : a ≠ x) (hay : a ≠ y) (haz : a ≠ z) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hoa : dist a o = r) (hox : dist x o = r) (hoy : dist y o = r)
    (ho'a : dist a o' = r) (ho'x : dist x o' = r) (ho'z : dist z o' = r) :
    o ≠ o' ∧ o + o' = a + x := by
  have hne : o ≠ o' := by
    rintro rfl
    have h := centre_le_two hX ha hoa
    have hsub : ({x, y, z} : Finset ℝ²) ⊆ (X.erase a).filter (fun p => dist p o = r) := by
      intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      simp only [Finset.mem_filter, Finset.mem_erase]
      rcases hp with rfl | rfl | rfl
      · exact ⟨⟨Ne.symm hax, hx⟩, hox⟩
      · exact ⟨⟨Ne.symm hay, hy⟩, hoy⟩
      · exact ⟨⟨Ne.symm haz, hz⟩, ho'z⟩
    have h3 : ({x, y, z} : Finset ℝ²).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hxy, hxz]), Finset.card_pair hyz]
    have := Finset.card_le_card hsub
    omega
  exact ⟨hne, centres_add hax hne hoa hox ho'a ho'x⟩

/-- Alternating sum along a chord walk: with x j = o j + o (j+1) - a, the alternating sum of
the first 2m points telescopes to o 0 - o (2m). -/
theorem alt_sum_walk (o : ℕ → ℝ²) (a : ℝ²) (m : ℕ) :
    ∑ j ∈ Finset.range (2 * m), ((-1 : ℝ) ^ j) • (o j + o (j + 1) - a) = o 0 - o (2 * m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih]
    have e1 : ((-1 : ℝ) ^ (2 * m)) = 1 := by rw [pow_mul]; norm_num
    have e2 : ((-1 : ℝ) ^ (2 * m + 1)) = -1 := by rw [pow_succ, e1]; norm_num
    rw [e1, e2]
    simp only [one_smul, neg_smul]
    abel

/-- A closed chord cycle of even length 2m forces x₀ - x₁ + x₂ - ⋯ - x_{2m-1} = 0. -/
theorem alt_sum_even_cycle (o : ℕ → ℝ²) (a : ℝ²) (m : ℕ) (hcyc : o (2 * m) = o 0) :
    ∑ j ∈ Finset.range (2 * m), ((-1 : ℝ) ^ j) • (o j + o (j + 1) - a) = 0 := by
  rw [alt_sum_walk, hcyc, sub_self]

end OMA.Prover13_827
