import FormalConjectures.ErdosProblems.«827»
import Mathlib

/-! # Erdős 827: equal-radius triangles on a shared edge (prover 4, mirror pairs)

Two circles of the same radius through the chord {b, c} either coincide or have centres
symmetric about the midpoint of bc (o₁ + o₂ = b + c). Hence if the triangles bcx and bcy have
the same circumradius and b, c, x, y are not concyclic, then the point reflection
b + c - y of y through the midpoint of bc lies on the circle through b, c, x. -/

namespace OMA.Erdos827Mirror
open Erdos827 EuclideanGeometry

lemma dist_sq_coord (p q : ℝ²) : dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two, Real.dist_eq, Real.dist_eq,
    sq_abs, sq_abs]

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

/-- OnCircleOfRadius form: x, y completing {b, c} to radius-r triangles, with b, c, x, y not on
one circle of radius r, force b, c, x and b + c - y onto one circle of radius r. -/
theorem onCircle_mirror {b c x y : ℝ²} {r : ℝ} (hbc : b ≠ c)
    (hx : OnCircleOfRadius {b, c, x} r) (hy : OnCircleOfRadius {b, c, y} r)
    (hnc : ¬ ∃ o : ℝ², dist b o = r ∧ dist c o = r ∧ dist x o = r ∧ dist y o = r) :
    OnCircleOfRadius {b, c, x, b + c - y} r := by
  obtain ⟨o₁, h1⟩ := hx
  obtain ⟨o₂, h2⟩ := hy
  have h1b := h1 b (by simp); have h1c := h1 c (by simp); have h1x := h1 x (by simp)
  have h2b := h2 b (by simp); have h2c := h2 c (by simp); have h2y := h2 y (by simp)
  rcases mirror_or_same hbc h1b h1c h1x h2b h2c h2y with h | ⟨-, hm⟩
  · exact absurd ⟨o₁, h1b, h1c, h1x, h ▸ h2y⟩ hnc
  · refine ⟨o₁, ?_⟩
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> assumption

/- ## Numeric target for the geometric bound

Write Def for the total edge deficiency of the leaf, N for the fan sum (class size minus 1),
EX for the count sum (class size minus 12, truncated), D4 for the bad 4-sets, and M for the
number of mirror pairs. Per edge, a radius class has at most 2 apexes (general position), so the
ordered equal-radius pairs on an edge number 2 m_B ≤ 34 and Def = 22644 - 2M. A bad 4-set
contains two equal-radius triples, which share an edge, i.e. a mirror pair, and a mirror pair
spans exactly one 4-set, so D4 ≤ M, i.e. 2 D4 + Def ≤ 22644. Then energy plus fan force
Def ≤ 13320; equivalently, a geometric bound M ≤ 4661 (Def ≥ 13321) closes the leaf. -/

theorem energy_fan_contra (N D4 Def : ℕ) (henergy : 778554 ≤ 46 * D4 + N)
    (hfan : N + 18 * Def ≤ 803862) (hD4 : 2 * D4 + Def ≤ 22644) (hDef : 13321 ≤ Def) : False := by
  omega

/-- The count route alone: with the fan cap (class size ≤ 36) giving 35 EX ≤ 24 N, the count and
fan inequalities force Def ≤ 15832. -/
theorem count_fan_contra (EX N Def : ℕ) (hcount : 23310 + 21 * Def ≤ EX)
    (hfan : N + 18 * Def ≤ 803862) (hratio : 35 * EX ≤ 24 * N) (hDef : 15833 ≤ Def) : False := by
  omega

/-- Termwise ratio behind hratio: for a class of size k ≤ 36, 35 (k - 12) ≤ 24 (k - 1). -/
theorem class_ratio (k : ℕ) (hk : k ≤ 36) : 35 * (k - 12) ≤ 24 * (k - 1) := by
  omega

/- ## The rectangular-hyperbola link (exact polynomial identity)

Put the midpoint of the apexes at the origin, so the apexes are x and -x. With
R²(b,c,p) = |b-p|²|c-p|² / (4 (cross(c-b, p-b))²), the difference of cleared squared radii of
bcx and bc(-x) factors EXACTLY as
  (rectangular-conic determinant: b, c, x, -x on one conic A(X²-Y²)+2BXY = F centred at 0)
  × (concyclicity determinant of x, -x, b, c).
So equal radii on the shared edge bc with b, c, x, y not concyclic means: x and y are symmetric
about the centre of a rectangular conic through b, c, x, y. Mirror pairs ARE centre-symmetric
pairs on rectangular hyperbolas. -/

/-- 3×3 determinant, written out. -/
def d3 (a b c d e f g h i : ℝ) : ℝ := a * (e * i - f * h) - b * (d * i - f * g) + c * (d * h - e * g)

/-- Rectangular-conic determinant: x, b, c (hence also -x, -b, -c) lie on one conic
A(X²-Y²) + 2BXY = F centred at the origin iff this vanishes. -/
def rectConic (b0 b1 c0 c1 x0 x1 : ℝ) : ℝ :=
  d3 (x0 ^ 2 - x1 ^ 2) (2 * x0 * x1) 1 (b0 ^ 2 - b1 ^ 2) (2 * b0 * b1) 1
    (c0 ^ 2 - c1 ^ 2) (2 * c0 * c1) 1

/-- Concyclicity determinant of x, -x, b, c (the 4×4 determinant, row-reduced). -/
def concyc (b0 b1 c0 c1 x0 x1 : ℝ) : ℝ :=
  -2 * x0 * d3 (x0 ^ 2 + x1 ^ 2) (-x1) 1 (b0 ^ 2 + b1 ^ 2) b1 1 (c0 ^ 2 + c1 ^ 2) c1 1 +
    2 * x1 * d3 (x0 ^ 2 + x1 ^ 2) (-x0) 1 (b0 ^ 2 + b1 ^ 2) b0 1 (c0 ^ 2 + c1 ^ 2) c0 1

/-- Exact factorisation behind the mirror-pair/rectangular-hyperbola link: cleared
R²(b,c,x) - R²(b,c,-x) = rectConic × concyc. -/
theorem mirror_factor (b0 b1 c0 c1 x0 x1 : ℝ) :
    ((b0 - x0) ^ 2 + (b1 - x1) ^ 2) * ((c0 - x0) ^ 2 + (c1 - x1) ^ 2) *
        ((c0 - b0) * (-x1 - b1) - (c1 - b1) * (-x0 - b0)) ^ 2 -
      ((b0 + x0) ^ 2 + (b1 + x1) ^ 2) * ((c0 + x0) ^ 2 + (c1 + x1) ^ 2) *
        ((c0 - b0) * (x1 - b1) - (c1 - b1) * (x0 - b0)) ^ 2 =
    rectConic b0 b1 c0 c1 x0 x1 * concyc b0 b1 c0 c1 x0 x1 := by
  unfold rectConic concyc d3
  ring

end OMA.Erdos827Mirror
