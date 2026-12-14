import FormalConjectures.ErdosProblems.«827»
import Mathlib

/-! # Erdős 827 leaf H2: bridge from equal-radius edge pairs to rectangular conics (prover 11)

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

end OMA.Erdos827Bridge

#print axioms OMA.Erdos827Bridge.mirror_rect_conic
#print axioms OMA.Erdos827Bridge.imCross_zero_of_mirror
#print axioms OMA.Erdos827Bridge.imCross_eq_rectDet
