import FormalConjectures.ErdosProblems.«827»
import Mathlib

/-! # Erdős 827 leaf H2: the conditional reduction "M ≤ 4661 closes the poor case" (prover 8)

Vocabulary of the open leaf
reductions/Erdos827.erdos_827.variants.n_five_le.R1.H3.R3.H1.R1.H2.R1.H3.R2.lean, def H2:

* P X B : ordered pairs (T, T') of distinct triples of X containing the edge B, lying on circles of
  one common radius (exactly the finset whose card appears in the leaf's Def').
* Sord X = ∑_B |P X B| : ordered equal-radius pairs sharing an edge. Two distinct triples share at
  most one edge, so Sord X = 2 M, and M X := Sord X / 2 is the number of unordered pairs of
  equal-circumradius triangles sharing an edge.
* Def' X = ∑_B (34 - |P X B|) (truncated), D4set X = the 4-subsets without distinct circumradii.

Proved here, with no geometric input at all (not even general position or the fibre bound):
* def_add_sord  : 22644 ≤ Def' + Sord           (i.e. Def' ≥ 22644 - 2M)
* two_D4_le     : 2 * |D4set| ≤ Sord            (i.e. D4 ≤ M)
* leaf_of_mirror_bound : M ≤ 4661 together with the leaf's energy and fan hypotheses is
  contradictory, so the leaf conclusion holds. (Even Sord ≤ 9323 suffices.) -/

namespace OMA.Erdos827Prover8
open Finset EuclideanGeometry Erdos827
open scoped Classical

/-- Ordered pairs of distinct equal-radius triples of X through the edge B (leaf vocabulary). -/
noncomputable def P (X B : Finset ℝ²) : Finset (Finset ℝ² × Finset ℝ²) :=
  (((X.powersetCard 3).filter (B ⊆ ·)) ×ˢ ((X.powersetCard 3).filter (B ⊆ ·))).filter
    (fun x => x.2 ≠ x.1 ∧ ∃ r, OnCircleOfRadius x.1 r ∧ OnCircleOfRadius x.2 r)

/-- Ordered count of equal-circumradius triangle pairs sharing an edge. -/
noncomputable def Sord (X : Finset ℝ²) : ℕ := ∑ B ∈ X.powersetCard 2, (P X B).card

/-- M: unordered pairs of equal-circumradius triangles sharing an edge. -/
noncomputable def M (X : Finset ℝ²) : ℕ := Sord X / 2

/-- The leaf's total edge deficiency Def'. -/
noncomputable def Def' (X : Finset ℝ²) : ℕ := ∑ B ∈ X.powersetCard 2, (34 - (P X B).card)

/-- The leaf's bad 4-sets. -/
noncomputable def D4set (X : Finset ℝ²) : Finset (Finset ℝ²) :=
  (X.powersetCard 4).filter (fun Q => ¬ HasDistinctCircumradii Q)

/-- (b), inequality direction: Def' + Sord ≥ 666 · 34. -/
theorem def_add_sord (X : Finset ℝ²) (hX : X.card = 37) : 22644 ≤ Def' X + Sord X := by
  unfold Def' Sord
  rw [← sum_add_distrib]
  have h : ∑ _B ∈ X.powersetCard 2, (34 : ℕ) = 22644 := by
    rw [sum_const, card_powersetCard, hX]; decide
  rw [← h]
  exact sum_le_sum (fun _ _ => by omega)

/-- Two distinct 3-subsets of a 4-set meet in exactly 2 points and cover it. -/
theorem inter_union_of_four {Q T T' : Finset ℝ²} (hQ : Q.card = 4) (hT : T ⊆ Q) (hT' : T' ⊆ Q)
    (h3 : T.card = 3) (h3' : T'.card = 3) (hne : T ≠ T') :
    (T ∩ T').card = 2 ∧ T ∪ T' = Q := by
  have hu := card_union_add_card_inter T T'
  have hle : (T ∪ T').card ≤ 4 := hQ ▸ card_le_card (union_subset hT hT')
  have hi : (T ∩ T').card ≤ 2 := by
    by_contra hc
    have h1 : T ∩ T' = T := eq_of_subset_of_card_le inter_subset_left (by omega)
    have h2 : T ⊆ T' := h1 ▸ inter_subset_right
    exact hne (eq_of_subset_of_card_le h2 (by omega))
  refine ⟨by omega, ?_⟩
  exact eq_of_subset_of_card_le (union_subset hT hT') (by omega)

/-- (c): D4 ≤ M, in the form 2 · D4 ≤ Sord. Each bad 4-set Q contributes two ordered pairs
(T, T'), (T', T) with T ∪ T' = Q, and these fibres are disjoint. -/
theorem two_D4_le (X : Finset ℝ²) : 2 * (D4set X).card ≤ Sord X := by
  set s := (X.powersetCard 2).sigma (P X) with hs
  have hS : Sord X = s.card := by rw [hs, card_sigma]; rfl
  let F : Finset ℝ² → Finset (Σ _ : Finset ℝ², Finset ℝ² × Finset ℝ²) :=
    fun Q => s.filter (fun z => z.2.1 ∪ z.2.2 = Q)
  have hdisj : (D4set X : Set (Finset ℝ²)).PairwiseDisjoint F := by
    intro Q _ Q' _ hQQ'
    exact disjoint_filter.2 (fun _ _ h1 h2 => hQQ' (h1.symm.trans h2))
  have hsub : (D4set X).biUnion F ⊆ s := biUnion_subset.2 (fun _ _ => filter_subset _ _)
  have hcard := card_le_card hsub
  rw [card_biUnion hdisj] at hcard
  have h2 : ∀ Q ∈ D4set X, 2 ≤ (F Q).card := by
    intro Q hQ
    simp only [D4set, mem_filter, mem_powersetCard] at hQ
    obtain ⟨⟨hQX, hQ4⟩, hbad⟩ := hQ
    simp only [HasDistinctCircumradii, not_forall, not_not] at hbad
    obtain ⟨T, hT, T', hT', h3, h3', hne, r, hr, hr'⟩ := hbad
    obtain ⟨hi, hun⟩ := inter_union_of_four hQ4 hT hT' h3 h3' hne
    have mem : ∀ U U' : Finset ℝ², U ⊆ Q → U' ⊆ Q → U.card = 3 → U'.card = 3 → U' ≠ U →
        OnCircleOfRadius U r → OnCircleOfRadius U' r → (U ∩ U').card = 2 → U ∪ U' = Q →
        (⟨U ∩ U', (U, U')⟩ : Σ _ : Finset ℝ², Finset ℝ² × Finset ℝ²) ∈ F Q := by
      intro U U' hU hU' hc hc' hne' hu hu' hic hun'
      simp only [F, hs, mem_filter, mem_sigma, mem_powersetCard, P, mem_product]
      refine ⟨⟨⟨(inter_subset_left.trans hU).trans hQX, hic⟩, ⟨⟨⟨hU.trans hQX, hc⟩,
        inter_subset_left⟩, ⟨⟨hU'.trans hQX, hc'⟩, inter_subset_right⟩⟩, hne', r, hu, hu'⟩, hun'⟩
    have m1 := mem T T' hT hT' h3 h3' (Ne.symm hne) hr hr' hi hun
    have m2 := mem T' T hT' hT h3' h3 hne hr' hr (by rw [inter_comm]; exact hi)
      (by rw [union_comm]; exact hun)
    refine one_lt_card.2 ⟨_, m1, _, m2, ?_⟩
    intro heq
    have := congrArg (fun z : Σ _ : Finset ℝ², Finset ℝ² × Finset ℝ² => z.2.1) heq
    exact hne this
  calc 2 * (D4set X).card = ∑ _Q ∈ D4set X, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ Q ∈ D4set X, (F Q).card := sum_le_sum h2
    _ ≤ s.card := hcard
    _ = Sord X := hS.symm

/-- Pure arithmetic core: energy + fan + (b) + (c) + Sord ≤ 9323 is contradictory. -/
theorem arith_contra (N D4 Df S : ℕ) (henergy : 778554 ≤ 46 * D4 + N)
    (hfan : N + 18 * Df ≤ 803862) (hb : 22644 ≤ Df + S) (hc : 2 * D4 ≤ S) (hS : S ≤ 9323) :
    False := by omega

/-- (d): the conditional reduction. With the leaf's hypotheses (in the leaf's order and exact
wording) and the mirror bound M ≤ 4661, the leaf's conclusion holds (vacuously: the energy and
fan hypotheses become contradictory). -/
theorem leaf_of_mirror_bound (X : Finset ℝ²) (size : X.card = 37)
    (_gp : InGeneralPosition (X : Set ℝ²))
    (_norich : ∀ (A B D E F : ℝ), (A ≠ 0 ∨ B ≠ 0) → ∀ Z ⊆ X,
      (∀ p ∈ Z, A * (p 0 ^ 2 - p 1 ^ 2) + 2 * B * (p 0 * p 1) + D * p 0 + E * p 1 + F = 0) →
      (∀ p ∈ Z, ∀ q ∈ Z, p ≠ q →
        (A ^ 2 + B ^ 2) * (p 0 + q 0) + (A * D + B * E) ≠ 0 ∨
        (A ^ 2 + B ^ 2) * (p 1 + q 1) - (A * E - B * D) ≠ 0) →
      Z.card ≤ 12)
    (_count : 23310 + 21 * (∑ B ∈ X.powersetCard 2, (34 - ((((X.powersetCard 3).filter (B ⊆ ·)) ×ˢ
      ((X.powersetCard 3).filter (B ⊆ ·))).filter (fun x => x.2 ≠ x.1 ∧
      ∃ r, OnCircleOfRadius x.1 r ∧ OnCircleOfRadius x.2 r)).card)) ≤
      ∑ a ∈ X, ∑ T ∈ (X.powersetCard 3).filter (a ∈ ·),
      (((X.powersetCard 3).filter (fun U => a ∈ U ∧
      ∃ r, OnCircleOfRadius T r ∧ OnCircleOfRadius U r)).card - 12))
    (_hull : 38 * (X.filter (fun x => x ∉ convexHull ℝ ((X.erase x : Finset ℝ²) : Set ℝ²))).card ≤
      222 + ∑ B ∈ X.powersetCard 2, (34 - ((((X.powersetCard 3).filter (B ⊆ ·)) ×ˢ
      ((X.powersetCard 3).filter (B ⊆ ·))).filter (fun x => x.2 ≠ x.1 ∧
      ∃ r, OnCircleOfRadius x.1 r ∧ OnCircleOfRadius x.2 r)).card))
    (energy : 778554 ≤ 46 * ((X.powersetCard 4).filter (fun Q => ¬ HasDistinctCircumradii Q)).card +
      ∑ a ∈ X, ∑ T ∈ (X.powersetCard 3).filter (a ∈ ·),
      (((X.powersetCard 3).filter (fun U => a ∈ U ∧
      ∃ r, OnCircleOfRadius T r ∧ OnCircleOfRadius U r)).card - 1))
    (fan : (∑ a ∈ X, ∑ T ∈ (X.powersetCard 3).filter (a ∈ ·),
      (((X.powersetCard 3).filter (fun U => a ∈ U ∧
      ∃ r, OnCircleOfRadius T r ∧ OnCircleOfRadius U r)).card - 1)) +
      18 * (∑ B ∈ X.powersetCard 2, (34 - ((((X.powersetCard 3).filter (B ⊆ ·)) ×ˢ
      ((X.powersetCard 3).filter (B ⊆ ·))).filter (fun x => x.2 ≠ x.1 ∧
      ∃ r, OnCircleOfRadius x.1 r ∧ OnCircleOfRadius x.2 r)).card)) ≤ 803862)
    (_two : ∃ a ∈ X, ∃ r s : ℝ, r ≠ s ∧
      13 ≤ (((X.erase a).powersetCard 2).filter (fun B => OnCircleOfRadius (insert a B) r)).card ∧
      13 ≤ (((X.erase a).powersetCard 2).filter (fun B => OnCircleOfRadius (insert a B) s)).card)
    (h : M X ≤ 4661) :
    ∃ Y ⊆ X, Y.card = 5 ∧ HasDistinctCircumradii Y := by
  exfalso
  have hb := def_add_sord X size
  have hc := two_D4_le X
  have hS : Sord X ≤ 9323 := by unfold M at h; omega
  change 778554 ≤ 46 * (D4set X).card + _ at energy
  change _ + 18 * Def' X ≤ 803862 at fan
  exact arith_contra _ _ _ _ energy fan hb hc hS

end OMA.Erdos827Prover8


/- # Erdős 827 leaf H2: bridge from equal-radius edge pairs to rectangular conics (prover 11)

For an edge {b, c} and apexes x, y with R(bcx) = R(bcy) and b, c, x, y not on one circle of that
radius, the four points lie on one rectangular conic
  A (p₀² - p₁²) + 2 B p₀ p₁ + D p₀ + E p₁ + F = 0,  (A, B) ≠ 0,
for which x and y are symmetric about the centre, in exactly the form of the leaf's no-rich-conic
hypothesis.

Key exact identity (imCross_eq_rectDet): Im[(b-x)(b-y) · conj((c-x)(c-y))] equals the 3×3
determinant saying that b, c, x lie on one rectangular conic centred at the midpoint m = (x+y)/2
(then y, the reflection of x in m, is on it too). If R(bcx) = R(bcy) and not concyclic, the
reflection b + c - y of y through the midpoint of bc lies on the circumcircle of bcx (prover 4,
mirror_or_same), and on that variety the determinant is an explicit combination (degree-2
cofactors) of the four circle equations. -/

namespace OMA.Erdos827Bridge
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

/-- Twice the signed area of the triangle b c x. -/
def cr (b0 b1 c0 c1 x0 x1 : ℝ) : ℝ := (c0 - b0) * (x1 - b1) - (c1 - b1) * (x0 - b0)

/-- The concyclicity determinant det[(|p|², p₀, p₁, 1)]_{p = b, c, x, y}, expanded. -/
def concycDet (b0 b1 c0 c1 x0 x1 y0 y1 : ℝ) : ℝ :=
  b0 ^ 2 * c0 * x1 - b0 ^ 2 * c0 * y1 - b0 ^ 2 * c1 * x0 + b0 ^ 2 * c1 * y0 + b0 ^ 2 * x0 * y1 - b0 ^ 2 * x1 * y0 - b0 * c0 ^ 2 * x1 + b0 * c0 ^ 2 * y1 - b0 * c1 ^ 2 * x1 + b0 * c1 ^ 2 * y1 + b0 * c1 * x0 ^ 2 + b0 * c1 * x1 ^ 2 - b0 * c1 * y0 ^ 2 - b0 * c1 * y1 ^ 2 - b0 * x0 ^ 2 * y1 - b0 * x1 ^ 2 * y1 + b0 * x1 * y0 ^ 2 + b0 * x1 * y1 ^ 2 + b1 ^ 2 * c0 * x1 - b1 ^ 2 * c0 * y1 - b1 ^ 2 * c1 * x0 + b1 ^ 2 * c1 * y0 + b1 ^ 2 * x0 * y1 - b1 ^ 2 * x1 * y0 + b1 * c0 ^ 2 * x0 - b1 * c0 ^ 2 * y0 - b1 * c0 * x0 ^ 2 - b1 * c0 * x1 ^ 2 + b1 * c0 * y0 ^ 2 + b1 * c0 * y1 ^ 2 + b1 * c1 ^ 2 * x0 - b1 * c1 ^ 2 * y0 + b1 * x0 ^ 2 * y0 - b1 * x0 * y0 ^ 2 - b1 * x0 * y1 ^ 2 + b1 * x1 ^ 2 * y0 - c0 ^ 2 * x0 * y1 + c0 ^ 2 * x1 * y0 + c0 * x0 ^ 2 * y1 + c0 * x1 ^ 2 * y1 - c0 * x1 * y0 ^ 2 - c0 * x1 * y1 ^ 2 - c1 ^ 2 * x0 * y1 + c1 ^ 2 * x1 * y0 - c1 * x0 ^ 2 * y0 + c1 * x0 * y0 ^ 2 + c1 * x0 * y1 ^ 2 - c1 * x1 ^ 2 * y0

/-- General form of the mirror factorisation (no centring): the cleared difference of squared
circumradii of bcx and bcy is -imCross × concycDet. -/
theorem radius_factor (b0 b1 c0 c1 x0 x1 y0 y1 : ℝ) :
    ((b0 - x0) ^ 2 + (b1 - x1) ^ 2) * ((c0 - x0) ^ 2 + (c1 - x1) ^ 2) * cr b0 b1 c0 c1 y0 y1 ^ 2 -
      ((b0 - y0) ^ 2 + (b1 - y1) ^ 2) * ((c0 - y0) ^ 2 + (c1 - y1) ^ 2) * cr b0 b1 c0 c1 x0 x1 ^ 2 =
    -(imCross b0 b1 c0 c1 x0 x1 y0 y1 * concycDet b0 b1 c0 c1 x0 x1 y0 y1) := by
  unfold cr imCross concycDet; ring

lemma dist_eq_sqrt_coord (p q : ℝ²) : dist p q = Real.sqrt ((p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2) := by
  rw [← dist_sq_coord, Real.sqrt_sq dist_nonneg]

/-- Circumcircle of a non-degenerate triangle, with the radius formula
r² · 4 cr² = |b-x|² |c-x|² |b-c|² (i.e. abc = 4 R · area). -/
theorem circum_exists (b c x : ℝ²) (hk : cr (b 0) (b 1) (c 0) (c 1) (x 0) (x 1) ≠ 0) :
    ∃ r : ℝ, 0 ≤ r ∧ OnCircleOfRadius {b, c, x} r ∧
      r ^ 2 * (4 * cr (b 0) (b 1) (c 0) (c 1) (x 0) (x 1) ^ 2) =
        ((b 0 - x 0) ^ 2 + (b 1 - x 1) ^ 2) * ((c 0 - x 0) ^ 2 + (c 1 - x 1) ^ 2) *
          ((b 0 - c 0) ^ 2 + (b 1 - c 1) ^ 2) := by
  set k := cr (b 0) (b 1) (c 0) (c 1) (x 0) (x 1) with hkdef
  set u0 := c 0 - b 0; set u1 := c 1 - b 1; set v0 := x 0 - b 0; set v1 := x 1 - b 1
  set o0 := b 0 + ((u0 ^ 2 + u1 ^ 2) * v1 - (v0 ^ 2 + v1 ^ 2) * u1) / (2 * k) with ho0
  set o1 := b 1 + ((v0 ^ 2 + v1 ^ 2) * u0 - (u0 ^ 2 + u1 ^ 2) * v0) / (2 * k) with ho1
  have hk' : k = u0 * v1 - u1 * v0 := by rw [hkdef]; unfold cr; ring
  let o : ℝ² := !₂[o0, o1]
  have e0 : o 0 = o0 := rfl
  have e1 : o 1 = o1 := rfl
  set S := (b 0 - o0) ^ 2 + (b 1 - o1) ^ 2 with hS
  refine ⟨Real.sqrt S, Real.sqrt_nonneg _, ⟨o, ?_⟩, ?_⟩
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rw [dist_eq_sqrt_coord, e0, e1]
    congr 1
    rcases hp with rfl | rfl | rfl
    · rfl
    · rw [hS, ho0, ho1]; field_simp; rw [hk']; ring
    · rw [hS, ho0, ho1]; field_simp; rw [hk']; ring
  · rw [Real.sq_sqrt (by positivity), hS, ho0, ho1]
    field_simp
    rw [hk']; ring

/-- Mirror criterion, backward direction (no concyclicity assumption needed): if both triangles
are non-degenerate and imCross = 0, then R(bcx) = R(bcy). -/
theorem mirror_of_imCross {b c x y : ℝ²}
    (hkx : cr (b 0) (b 1) (c 0) (c 1) (x 0) (x 1) ≠ 0)
    (hky : cr (b 0) (b 1) (c 0) (c 1) (y 0) (y 1) ≠ 0)
    (him : imCross (b 0) (b 1) (c 0) (c 1) (x 0) (x 1) (y 0) (y 1) = 0) :
    ∃ r, OnCircleOfRadius {b, c, x} r ∧ OnCircleOfRadius {b, c, y} r := by
  obtain ⟨rx, hrx0, hrx, ex⟩ := circum_exists b c x hkx
  obtain ⟨ry, hry0, hry, ey⟩ := circum_exists b c y hky
  have hL := radius_factor (b 0) (b 1) (c 0) (c 1) (x 0) (x 1) (y 0) (y 1)
  rw [him, zero_mul, neg_zero] at hL
  have hpos : 4 * cr (b 0) (b 1) (c 0) (c 1) (x 0) (x 1) ^ 2 *
      cr (b 0) (b 1) (c 0) (c 1) (y 0) (y 1) ^ 2 ≠ 0 := by positivity
  have hsq : rx ^ 2 = ry ^ 2 := by
    apply mul_right_cancel₀ hpos
    linear_combination cr (b 0) (b 1) (c 0) (c 1) (y 0) (y 1) ^ 2 * ex -
      cr (b 0) (b 1) (c 0) (c 1) (x 0) (x 1) ^ 2 * ey +
      ((b 0 - c 0) ^ 2 + (b 1 - c 1) ^ 2) * hL
  have hm : (rx - ry) * (rx + ry) = 0 := by linear_combination hsq
  have hr : rx = ry := by
    rcases mul_eq_zero.mp hm with h | h
    · linarith
    · linarith
  exact ⟨rx, hrx, hr ▸ hry⟩

/-- **Mirror criterion** (full iff, in real coordinates): for non-degenerate triangles bcx, bcy
with b ≠ c and b, c, x, y on no common circle, R(bcx) = R(bcy) iff
Im[(b-x)(b-y) · conj((c-x)(c-y))] = 0. -/
theorem mirror_criterion {b c x y : ℝ²} (hbc : b ≠ c)
    (hkx : cr (b 0) (b 1) (c 0) (c 1) (x 0) (x 1) ≠ 0)
    (hky : cr (b 0) (b 1) (c 0) (c 1) (y 0) (y 1) ≠ 0)
    (hnc : ¬ ∃ (o : ℝ²) (r : ℝ), dist b o = r ∧ dist c o = r ∧ dist x o = r ∧ dist y o = r) :
    (∃ r, OnCircleOfRadius {b, c, x} r ∧ OnCircleOfRadius {b, c, y} r) ↔
      imCross (b 0) (b 1) (c 0) (c 1) (x 0) (x 1) (y 0) (y 1) = 0 := by
  constructor
  · rintro ⟨r, hx, hy⟩
    exact imCross_zero_of_mirror hbc hx hy (fun ⟨o, h⟩ => hnc ⟨o, r, h⟩)
  · exact mirror_of_imCross hkx hky


/- ## Counting bridge: Sord X ≤ 2 · #{(Q, Z) : 4-set Q, pair Z ⊆ Q centre-symmetric on a
rectangular conic through Q}

P and Sord are copied verbatim from research/Erdos827.n_five_le.prover8_reduction.lean (same
definitions, so the statement plugs into leaf_of_mirror_bound, which needs Sord X ≤ 9323). -/

open Finset in
/-- Ordered pairs of distinct equal-radius triples of X through the edge B (leaf vocabulary). -/
noncomputable def P (X B : Finset ℝ²) : Finset (Finset ℝ² × Finset ℝ²) :=
  open scoped Classical in
  (((X.powersetCard 3).filter (B ⊆ ·)) ×ˢ ((X.powersetCard 3).filter (B ⊆ ·))).filter
    (fun x => x.2 ≠ x.1 ∧ ∃ r, OnCircleOfRadius x.1 r ∧ OnCircleOfRadius x.2 r)

/-- Ordered count of equal-circumradius triangle pairs sharing an edge (prover 8's Sord). -/
noncomputable def Sord (X : Finset ℝ²) : ℕ := ∑ B ∈ X.powersetCard 2, (P X B).card

/-- Q lies on a rectangular conic for which every two distinct points of Z are symmetric about
the centre (the leaf's conic vocabulary, symmetric expressions vanishing). -/
def RectSym (Q Z : Finset ℝ²) : Prop := ∃ A B D E F : ℝ, (A ≠ 0 ∨ B ≠ 0) ∧
  (∀ p ∈ Q, A * (p 0 ^ 2 - p 1 ^ 2) + 2 * B * (p 0 * p 1) + D * p 0 + E * p 1 + F = 0) ∧
  (∀ p ∈ Z, ∀ q ∈ Z, p ≠ q → (A ^ 2 + B ^ 2) * (p 0 + q 0) + (A * D + B * E) = 0 ∧
      (A ^ 2 + B ^ 2) * (p 1 + q 1) - (A * E - B * D) = 0)

/-- 4-subsets Q of X with a 2-subset Z ⊆ Q that is a centre-symmetric pair of a rectangular
conic through Q. -/
noncomputable def RectPairs (X : Finset ℝ²) : Finset (Finset ℝ² × Finset ℝ²) :=
  open scoped Classical in
  ((X.powersetCard 4) ×ˢ (X.powersetCard 2)).filter (fun QZ => QZ.2 ⊆ QZ.1 ∧ RectSym QZ.1 QZ.2)

lemma onCircle_mono {S S' : Finset ℝ²} {r : ℝ} (h : S' ⊆ S) (hS : OnCircleOfRadius S r) :
    OnCircleOfRadius S' r := by
  obtain ⟨o, ho⟩ := hS
  exact ⟨o, fun p hp => ho p (h hp)⟩

open Finset in
lemma P_struct {X B T T' : Finset ℝ²} (hB : B.card = 2) (h : (T, T') ∈ P X B) :
    ∃ x y, x ∉ B ∧ y ∉ B ∧ x ≠ y ∧ T = insert x B ∧ T' = insert y B ∧ T ⊆ X ∧ T' ⊆ X ∧
      ∃ r, OnCircleOfRadius T r ∧ OnCircleOfRadius T' r := by
  simp only [P, mem_filter, mem_product, mem_powersetCard] at h
  obtain ⟨⟨⟨⟨hTX, hT3⟩, hBT⟩, ⟨⟨hT'X, hT'3⟩, hBT'⟩⟩, hne, r, hr, hr'⟩ := h
  have h1 : (T \ B).card = 1 := by rw [card_sdiff_of_subset hBT]; omega
  have h1' : (T' \ B).card = 1 := by rw [card_sdiff_of_subset hBT']; omega
  obtain ⟨x, hx⟩ := card_eq_one.mp h1
  obtain ⟨y, hy⟩ := card_eq_one.mp h1'
  have eT : T = insert x B := by
    rw [← sdiff_union_of_subset hBT, hx, insert_eq]
  have eT' : T' = insert y B := by
    rw [← sdiff_union_of_subset hBT', hy, insert_eq]
  have hxB : x ∉ B := (mem_sdiff.1 (hx ▸ mem_singleton_self x : x ∈ T \ B)).2
  have hyB : y ∉ B := (mem_sdiff.1 (hy ▸ mem_singleton_self y : y ∈ T' \ B)).2
  refine ⟨x, y, hxB, hyB, ?_, eT, eT', hTX, hT'X, r, hr, hr'⟩
  rintro rfl
  exact hne (eT'.trans eT.symm)

open Finset in
/-- **Counting bridge.** For X in general position, every ordered equal-radius pair (T, T')
sharing the edge B gives the 4-set Q = T ∪ T' and the apex pair Z = Q \ B, centre-symmetric on a
rectangular conic through Q; each (Q, Z) arises from at most 2 ordered pairs. Hence any bound
#RectPairs X ≤ 4661 gives Sord X ≤ 9322 ≤ 9323, which is what leaf_of_mirror_bound needs. -/
theorem sord_le_two_rectPairs (X : Finset ℝ²) (gp : InGeneralPosition (X : Set ℝ²)) :
    Sord X ≤ 2 * (RectPairs X).card := by
  classical
  set s := (X.powersetCard 2).sigma (P X) with hs
  have hS : Sord X = s.card := by rw [hs, card_sigma]; rfl
  let f : (Σ _ : Finset ℝ², Finset ℝ² × Finset ℝ²) → Finset ℝ² × Finset ℝ² :=
    fun e => (e.2.1 ∪ e.2.2, (e.2.1 ∪ e.2.2) \ e.1)
  have himg : s.image f ⊆ RectPairs X := by
    intro a ha
    obtain ⟨⟨B, T, T'⟩, he, rfl⟩ := mem_image.1 ha
    rw [hs, mem_sigma, mem_powersetCard] at he
    obtain ⟨⟨hBX, hB2⟩, hP⟩ := he
    dsimp only at hBX hB2 hP
    obtain ⟨x, y, hxB, hyB, hxy, rfl, rfl, hTX, hT'X, r, hr, hr'⟩ := P_struct hB2 hP
    obtain ⟨b, c, hbc, rfl⟩ := card_eq_two.mp hB2
    simp only [mem_insert, mem_singleton, not_or] at hxB hyB
    have eQ : insert x {b, c} ∪ insert y {b, c} = ({b, c, x, y} : Finset ℝ²) := by
      ext z; simp only [mem_union, mem_insert, mem_singleton]; tauto
    have eZ : ({b, c, x, y} : Finset ℝ²) \ {b, c} = {x, y} := by
      ext z; simp only [mem_sdiff, mem_insert, mem_singleton]
      constructor
      · rintro ⟨h1, h2⟩; tauto
      · rintro (rfl | rfl)
        · exact ⟨by tauto, by tauto⟩
        · exact ⟨by tauto, by tauto⟩
    simp only [f, eQ, eZ]
    have hQX : ({b, c, x, y} : Finset ℝ²) ⊆ X := by
      intro z hz; simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl
      · exact hTX (by simp)
      · exact hTX (by simp)
      · exact hTX (by simp)
      · exact hT'X (by simp)
    have hQ4 : ({b, c, x, y} : Finset ℝ²).card = 4 := by
      rw [card_insert_of_notMem, card_insert_of_notMem, card_pair hxy]
      · simp only [mem_insert, mem_singleton, not_or]; exact ⟨fun h => hxB.2 h.symm, fun h => hyB.2 h.symm⟩
      · simp only [mem_insert, mem_singleton, not_or]
        exact ⟨hbc, fun h => hxB.1 h.symm, fun h => hyB.1 h.symm⟩
    have hnc : ¬ ∃ o : ℝ², dist b o = r ∧ dist c o = r ∧ dist x o = r ∧ dist y o = r := by
      rintro ⟨o, h1, h2, h3, h4⟩
      apply gp.2 (({b, c, x, y} : Finset ℝ²) : Set ℝ²) (by exact_mod_cast hQX)
        (by rw [Set.ncard_coe_finset]; exact hQ4)
      refine ⟨o, r, ?_⟩
      intro p hp
      simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      rcases hp with rfl | rfl | rfl | rfl <;> assumption
    have hx3 : OnCircleOfRadius {b, c, x} r :=
      onCircle_mono (by intro z hz; simp only [mem_insert, mem_singleton] at hz ⊢; tauto) hr
    have hy3 : OnCircleOfRadius {b, c, y} r :=
      onCircle_mono (by intro z hz; simp only [mem_insert, mem_singleton] at hz ⊢; tauto) hr'
    obtain ⟨A, B, D, E, F, hAB, hcon, hs0, hs1⟩ :=
      mirror_rect_conic hbc (fun h => hxB.1 h.symm) (fun h => hyB.1 h.symm) hx3 hy3 hnc
    simp only [RectPairs, mem_filter, mem_product, mem_powersetCard]
    refine ⟨⟨⟨hQX, hQ4⟩, ⟨fun z hz => hQX (by simp only [mem_insert, mem_singleton] at hz ⊢; tauto),
      card_pair hxy⟩⟩, fun z hz => by simp only [mem_insert, mem_singleton] at hz ⊢; tauto,
      A, B, D, E, F, hAB, hcon, ?_⟩
    intro p hp q hq hpq
    simp only [mem_insert, mem_singleton] at hp hq
    rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
    · exact absurd rfl hpq
    · exact ⟨hs0, hs1⟩
    · exact ⟨by linear_combination hs0, by linear_combination hs1⟩
    · exact absurd rfl hpq
  have hfib : ∀ a ∈ s.image f, (s.filter fun e => f e = a).card ≤ 2 := by
    intro a ha
    obtain ⟨⟨B, T, T'⟩, he, rfl⟩ := mem_image.1 ha
    have he' := he
    rw [hs, mem_sigma, mem_powersetCard] at he'
    obtain ⟨⟨hBX, hB2⟩, hP⟩ := he'
    dsimp only at hBX hB2 hP
    obtain ⟨x, y, hxB, hyB, hxy, rfl, rfl, -, -, -⟩ := P_struct hB2 hP
    have hsub : s.filter (fun e => f e = f ⟨B, insert x B, insert y B⟩) ⊆
        {⟨B, insert x B, insert y B⟩, ⟨B, insert y B, insert x B⟩} := by
      intro e he1
      obtain ⟨B₁, S, S'⟩ := e
      rw [mem_filter] at he1
      obtain ⟨he1, hf⟩ := he1
      rw [hs, mem_sigma, mem_powersetCard] at he1
      obtain ⟨⟨hB1X, hB12⟩, hP1⟩ := he1
      dsimp only at hB1X hB12 hP1
      obtain ⟨x₁, y₁, hx₁, hy₁, hxy₁, rfl, rfl, -, -, -⟩ := P_struct hB12 hP1
      simp only [f, Prod.mk.injEq] at hf
      obtain ⟨hQ, hZ⟩ := hf
      have hB1 : B₁ = B := by
        have k1 : B₁ ⊆ insert x₁ B₁ ∪ insert y₁ B₁ := fun z hz => mem_union_left _ (mem_insert_of_mem hz)
        have k2 : B ⊆ insert x B ∪ insert y B := fun z hz => mem_union_left _ (mem_insert_of_mem hz)
        rw [← Finset.sdiff_sdiff_eq_self k1, ← Finset.sdiff_sdiff_eq_self k2, hZ, hQ]
      subst hB1
      have memZ : ∀ z, z ∈ insert x B₁ ∪ insert y B₁ → z ∉ B₁ → z = x ∨ z = y := by
        intro z hz hzB
        simp only [mem_union, mem_insert] at hz
        tauto
      have hx1 := memZ x₁ (hQ ▸ mem_union_left _ (mem_insert_self _ _)) hx₁
      have hy1 := memZ y₁ (hQ ▸ mem_union_right _ (mem_insert_self _ _)) hy₁
      simp only [mem_insert, mem_singleton]
      rcases hx1 with rfl | rfl <;> rcases hy1 with rfl | rfl
      · exact absurd rfl hxy₁
      · left; rfl
      · right; rfl
      · exact absurd rfl hxy₁
    exact (card_le_card hsub).trans card_le_two
  calc Sord X = s.card := hS
    _ ≤ 2 * (s.image f).card := card_le_mul_card_image s 2 hfib
    _ ≤ 2 * (RectPairs X).card := Nat.mul_le_mul_left _ (card_le_card himg)

end OMA.Erdos827Bridge







/- ## Plug: the bridge's Sord is prover 8's Sord, so a bound on RectPairs closes the leaf. -/
namespace OMA.Erdos827Plug
open Erdos827 EuclideanGeometry

theorem sord_eq (X : Finset ℝ²) : OMA.Erdos827Prover8.Sord X = OMA.Erdos827Bridge.Sord X := rfl

/-- In general position, #RectPairs X ≤ 4661 gives prover 8's M X ≤ 4661, the last hypothesis
of OMA.Erdos827Prover8.leaf_of_mirror_bound. -/
theorem M_le_of_rectPairs (X : Finset ℝ²) (gp : InGeneralPosition (X : Set ℝ²))
    (h : (OMA.Erdos827Bridge.RectPairs X).card ≤ 4661) : OMA.Erdos827Prover8.M X ≤ 4661 := by
  have := OMA.Erdos827Bridge.sord_le_two_rectPairs X gp
  rw [← sord_eq] at this
  unfold OMA.Erdos827Prover8.M
  omega

end OMA.Erdos827Plug

#print axioms OMA.Erdos827Plug.M_le_of_rectPairs
#print axioms OMA.Erdos827Prover8.leaf_of_mirror_bound
