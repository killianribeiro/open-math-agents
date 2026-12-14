import FormalConjectures.ErdosProblems.«827»
import Mathlib

/-! # Erdős 827 leaf H3 (prover 16 split): chord-chain structure of a radius class (prover 23)

Fix a vertex a ∈ X and a radius r. Prover 13: a triangle a x y of circumradius r has its centre on
Γ(a, r); if x has two class-r partners y, z with centres o, o' then o + o' = a + x.

New here (all sorry-free):
* centre_third_eq: at most two points are at distance r from both a and x (a ≠ x).
* chord_midpoint: the chord {o, o'} of Γ(a,r) belonging to x has midpoint (a + x)/2.
* chord_len_sq: |o - o'|² = 4 r² - |a - x|²; so equal chord lengths ⇔ equal |a - x|.
* sphere_card_le_three: no-four-concyclic ⇒ at most 3 points of X at a given distance from a;
  hence a class has at most 3 chords of each length.
* link_degree_le_two: no-four-concyclic ⇒ a point x has at most 2 partners y in class r
  (triangles a x y with circumradius r), i.e. the class link graph has max degree 2.
* alt_partial / chain_dist_eq (exact characterisation of chord chains): for ANY sequence o of points
  and x_i := o_i + o_{i+1} - a, the partial alternating sums Q_j = Σ_{i<j} (-1)^i (x_i - a) satisfy
  dist (a + Q_j) (o 0) = dist (o j) a. So o is an inscribed chain of Γ(a,r) with edge midpoints
  (a+x_i)/2 iff all points a + Q_j lie on the circle of radius r centred at o 0 (a circle through
  a + Q_0 = a).
* odd_cycle_centre: a closed chain of odd length 2m+1 has Σ_{i<2m+1} (-1)^i (x_i - a) = 2 (o 0 - a),
  so the cyclic order of the points alone determines the centre o 0 and the radius
  r = ‖Σ (-1)^i (x_i - a)‖ / 2.
-/

namespace OMA.Prover23_827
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


/-- Two distinct circles of equal radius through a ≠ x: at most two centres. -/
theorem centre_third_eq {a x o₁ o₂ o₃ : ℝ²} {r : ℝ} (hax : a ≠ x) (h12 : o₁ ≠ o₂) (h13 : o₁ ≠ o₃)
    (h1a : dist a o₁ = r) (h1x : dist x o₁ = r) (h2a : dist a o₂ = r) (h2x : dist x o₂ = r)
    (h3a : dist a o₃ = r) (h3x : dist x o₃ = r) : o₂ = o₃ := by
  have e2 := centres_add hax h12 h1a h1x h2a h2x
  have e3 := centres_add hax h13 h1a h1x h3a h3x
  exact add_left_cancel (e2.trans e3.symm)

/-- The chord of x has midpoint (a + x)/2. -/
theorem chord_midpoint {a x o o' : ℝ²} (h : o + o' = a + x) : midpoint ℝ o o' = midpoint ℝ a x := by
  rw [midpoint_eq_smul_add, midpoint_eq_smul_add, h]

/-- Chord length: |o - o'|² = 4 r² - |a - x|² when o + o' = a + x and o ∈ Γ(a,r) ∩ Γ(x,r). -/
theorem chord_len_sq {a x o o' : ℝ²} {r : ℝ} (h : o + o' = a + x) (hoa : dist a o = r)
    (hox : dist x o = r) : dist o o' ^ 2 = 4 * r ^ 2 - dist a x ^ 2 := by
  have h0 : o' 0 = a 0 + x 0 - o 0 := by
    have := congrArg (fun v : ℝ² => v 0) h; simp at this; linarith
  have h1 : o' 1 = a 1 + x 1 - o 1 := by
    have := congrArg (fun v : ℝ² => v 1) h; simp at this; linarith
  have ea := dist_sq_coord a o; have ex := dist_sq_coord x o
  have eo := dist_sq_coord o o'; have eax := dist_sq_coord a x
  rw [hoa] at ea; rw [hox] at ex
  rw [eo, eax, h0, h1]
  nlinarith [ea, ex]

/-- At most three points of X lie at a given distance from a (no four concyclic). -/
theorem sphere_card_le_three {X : Finset ℝ²} (hX : NoFourConcyclic (X : Set ℝ²)) (a : ℝ²) (ρ : ℝ) :
    (X.filter (fun y => dist y a = ρ)).card ≤ 3 := by
  by_contra h
  rw [not_le] at h
  obtain ⟨T, hT, hTc⟩ := Finset.exists_subset_card_eq (show 4 ≤ (X.filter (fun y => dist y a = ρ)).card by omega)
  apply hX (T : Set ℝ²)
  · intro p hp
    exact (Finset.mem_filter.mp (hT hp)).1
  · rw [Set.ncard_coe_finset, hTc]
  · refine ⟨a, ρ, ?_⟩
    intro p hp
    exact (Finset.mem_filter.mp (hT hp)).2

/-- Equal chords in a class: if the chords of x and y (same class r) have equal length then
dist a x = dist a y; so by sphere_card_le_three at most 3 chords of a class share a length. -/
theorem equal_chords {a x y o o' p p' : ℝ²} {r : ℝ} (hx : o + o' = a + x) (hy : p + p' = a + y)
    (hoa : dist a o = r) (hox : dist x o = r) (hpa : dist a p = r) (hpy : dist y p = r)
    (hlen : dist o o' = dist p p') : dist a x = dist a y := by
  have e1 := chord_len_sq hx hoa hox
  have e2 := chord_len_sq hy hpa hpy
  have hsq : dist a x ^ 2 = dist a y ^ 2 := by rw [hlen] at e1; linarith
  exact (pow_left_inj₀ dist_nonneg dist_nonneg (by norm_num)).mp hsq

/-- Helper: no centre o ∈ Γ(a,r) ∩ Γ(x,r) carries two further points y ≠ z of X. -/
theorem no_shared_centre {X : Finset ℝ²} (hX : NoFourConcyclic (X : Set ℝ²)) {a x y z o : ℝ²}
    {r : ℝ} (ha : a ∈ X) (hx : x ∈ X) (hy : y ∈ X) (hz : z ∈ X) (hax : x ≠ a) (hay : y ≠ a)
    (haz : z ≠ a) (hxy : y ≠ x) (hxz : z ≠ x) (hyz : y ≠ z)
    (hoa : dist a o = r) (hox : dist x o = r) (hoy : dist y o = r) (hoz : dist z o = r) : False := by
  have h := centre_le_two hX ha hoa
  have hsub : ({x, y, z} : Finset ℝ²) ⊆ (X.erase a).filter (fun p => dist p o = r) := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    simp only [Finset.mem_filter, Finset.mem_erase]
    rcases hp with rfl | rfl | rfl
    · exact ⟨⟨hax, hx⟩, hox⟩
    · exact ⟨⟨hay, hy⟩, hoy⟩
    · exact ⟨⟨haz, hz⟩, hoz⟩
  have h3 : ({x, y, z} : Finset ℝ²).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [Ne.symm hxy, Ne.symm hxz]), Finset.card_pair hyz]
  have := Finset.card_le_card hsub
  omega

open Classical in
/-- Link graph of a radius class has maximum degree ≤ 2: a point x has at most two partners y with
a circle of radius r through a, x, y. -/
theorem link_degree_le_two {X : Finset ℝ²} (hX : NoFourConcyclic (X : Set ℝ²)) {a x : ℝ²} {r : ℝ}
    (ha : a ∈ X) (hx : x ∈ X) (hax : a ≠ x) :
    (((X.erase a).erase x).filter
      (fun y => ∃ o, dist a o = r ∧ dist x o = r ∧ dist y o = r)).card ≤ 2 := by
  by_contra h
  rw [not_le] at h
  obtain ⟨y₁, h1, y₂, h2, y₃, h3, h12, h13, h23⟩ := Finset.two_lt_card.mp h
  simp only [Finset.mem_filter, Finset.mem_erase] at h1 h2 h3
  obtain ⟨⟨hx1, ha1, hy1⟩, o₁, h1a, h1x, h1y⟩ := h1
  obtain ⟨⟨hx2, ha2, hy2⟩, o₂, h2a, h2x, h2y⟩ := h2
  obtain ⟨⟨hx3, ha3, hy3⟩, o₃, h3a, h3x, h3y⟩ := h3
  have hxa : x ≠ a := Ne.symm hax
  by_cases e12 : o₁ = o₂
  · subst e12
    exact no_shared_centre hX ha hx hy1 hy2 hxa ha1 ha2 hx1 hx2 h12 h1a h1x h1y h2y
  by_cases e13 : o₁ = o₃
  · subst e13
    exact no_shared_centre hX ha hx hy1 hy3 hxa ha1 ha3 hx1 hx3 h13 h1a h1x h1y h3y
  have e23 := centre_third_eq hax e12 e13 h1a h1x h2a h2x h3a h3x
  subst e23
  exact no_shared_centre hX ha hx hy2 hy3 hxa ha2 ha3 hx2 hx3 h23 h2a h2x h2y h3y

/-- Telescoping along any chord chain: with x_i = o_i + o_{i+1} - a,
Σ_{i<j} (-1)^i (x_i - a) = (o 0 - a) - (-1)^j (o j - a). -/
theorem alt_partial (o : ℕ → ℝ²) (a : ℝ²) (j : ℕ) :
    ∑ i ∈ Finset.range j, ((-1 : ℝ) ^ i) • ((o i + o (i + 1) - a) - a)
      = (o 0 - a) - ((-1 : ℝ) ^ j) • (o j - a) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Finset.sum_range_succ, ih, pow_succ, mul_neg_one, neg_smul]
    simp only [smul_sub, smul_add]
    abel

/-- Exact chord-chain criterion: dist (a + Q_j) (o 0) = dist (o j) a for every j, where
Q_j = Σ_{i<j} (-1)^i (x_i - a). Hence o stays on Γ(a, r) iff every a + Q_j is on the circle of
radius r about o 0. -/
theorem chain_dist_eq (o x : ℕ → ℝ²) (a : ℝ²) (hx : ∀ i, x i = o i + o (i + 1) - a) (j : ℕ) :
    dist (a + ∑ i ∈ Finset.range j, ((-1 : ℝ) ^ i) • (x i - a)) (o 0) = dist (o j) a := by
  have hs : ∑ i ∈ Finset.range j, ((-1 : ℝ) ^ i) • (x i - a)
      = ∑ i ∈ Finset.range j, ((-1 : ℝ) ^ i) • ((o i + o (i + 1) - a) - a) := by
    refine Finset.sum_congr rfl (fun i _ => by rw [hx i])
  rw [hs, alt_partial, dist_eq_norm, dist_eq_norm]
  have : a + (o 0 - a - (-1 : ℝ) ^ j • (o j - a)) - o 0 = -((-1 : ℝ) ^ j • (o j - a)) := by abel
  rw [this, norm_neg, norm_smul, norm_pow, norm_neg, norm_one, one_pow, one_mul]

/-- Chain on Γ(a,r) ⇒ all the points a + Q_j lie on the circle of radius r centred at o 0. -/
theorem chain_concyclic (o x : ℕ → ℝ²) (a : ℝ²) (r : ℝ) (hx : ∀ i, x i = o i + o (i + 1) - a)
    (ho : ∀ i, dist (o i) a = r) (j : ℕ) :
    dist (a + ∑ i ∈ Finset.range j, ((-1 : ℝ) ^ i) • (x i - a)) (o 0) = r := by
  rw [chain_dist_eq o x a hx j, ho j]

/-- Odd closed chain: the alternating sum determines the centre o 0 (hence the radius). -/
theorem odd_cycle_centre (o x : ℕ → ℝ²) (a : ℝ²) (m : ℕ) (hx : ∀ i, x i = o i + o (i + 1) - a)
    (hcyc : o (2 * m + 1) = o 0) :
    ∑ i ∈ Finset.range (2 * m + 1), ((-1 : ℝ) ^ i) • (x i - a) = (2 : ℝ) • (o 0 - a) := by
  have hs : ∑ i ∈ Finset.range (2 * m + 1), ((-1 : ℝ) ^ i) • (x i - a)
      = ∑ i ∈ Finset.range (2 * m + 1), ((-1 : ℝ) ^ i) • ((o i + o (i + 1) - a) - a) := by
    refine Finset.sum_congr rfl (fun i _ => by rw [hx i])
  rw [hs, alt_partial, hcyc]
  have e : ((-1 : ℝ) ^ (2 * m + 1)) = -1 := by rw [pow_succ, pow_mul]; norm_num
  rw [e, neg_smul, one_smul, two_smul]
  abel

/-- Odd cycles: the radius is half the norm of the alternating sum of the (x_i - a). -/
theorem odd_cycle_radius (o x : ℕ → ℝ²) (a : ℝ²) (m : ℕ) (r : ℝ)
    (hx : ∀ i, x i = o i + o (i + 1) - a) (hcyc : o (2 * m + 1) = o 0) (ho : dist (o 0) a = r) :
    ‖∑ i ∈ Finset.range (2 * m + 1), ((-1 : ℝ) ^ i) • (x i - a)‖ = 2 * r := by
  rw [odd_cycle_centre o x a m hx hcyc, norm_smul, ← dist_eq_norm, ho]
  norm_num

end OMA.Prover23_827
