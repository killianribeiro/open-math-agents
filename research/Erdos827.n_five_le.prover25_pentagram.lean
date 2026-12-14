import Mathlib

/-! # Erdős 827 leaf H3 — small analogue n = 5 (prover 25)

Normalise a = 0 and one radius class to r = 1. A Hamiltonian class on five points x₀,…,x₄ is a closed chord
chain: centres o₀,…,o₄ on the unit circle with x_k = o_k + o_{k+1} (prover 13 / prover 23). On five points the
only other Hamiltonian cycle (edge-disjoint from 0-1-2-3-4-0) is the pentagram 0-2-4-1-3-0. If the pentagram is
ALSO a radius class (centres c_j with ‖c_j‖ = r', c_j + c_{j+1} = x_{σ j}, σ = (0,2,4,1,3)), then — away from
the degenerate cases x_k = 0 (a point equal to a) and o_k = o_{k+2} (two coincident points) — all five
points are at the same distance from a, i.e. concyclic: two Hamiltonian classes on 5 points violate
"no four concyclic". So t(5) = 1.

Proof: the pentagram centres are c_j = f_{…} with f_k = o_k + o_{k+1} - o_{k+3}. ‖f_k‖ = ‖f_{k+2}‖ is equivalent to
(o_k - o_{k+3})(o_{k+1}+o_{k+2})(o_k o_{k+3} - o_{k+1} o_{k+2}) = 0, i.e. chord o_k o_{k+3} ∥ chord o_{k+1} o_{k+2}.
Hence q_k := o_k · conj o_{k+1} satisfies q_k = q_{k+2}; as 2 generates ℤ/5 all q_k are equal and
‖x_k‖² = 2 + 2 Re q_k is constant. All sorry-free.
-/

namespace OMA.Prover25_827
open Complex ComplexConjugate

lemma mc_one {z : ℂ} (h : ‖z‖ = 1) : z * conj z = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, h]; simp

lemma mc_eq {z w : ℂ} (h : ‖z‖ = ‖w‖) : z * conj z = w * conj w := by
  rw [Complex.mul_conj, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, h]

lemma norm_eq_of_mc {z w : ℂ} (h : z * conj z = w * conj w) : ‖z‖ = ‖w‖ := by
  rw [Complex.mul_conj, Complex.mul_conj] at h
  have h2 := Complex.ofReal_injective h
  rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at h2
  have := norm_nonneg z; have := norm_nonneg w
  nlinarith [sq_nonneg (‖z‖ - ‖w‖), sq_nonneg (‖z‖ + ‖w‖)]

/-- Equal-length alternating centres force parallel chords (or degeneracy). -/
lemma key (u v p q : ℂ) (hu : u * conj u = 1) (hv : v * conj v = 1) (hp : p * conj p = 1)
    (hq : q * conj q = 1)
    (hE : (u + p - v) * conj (u + p - v) = (q + v - u) * conj (q + v - u)) :
    (u - v) * (p + q) * (u * v - p * q) = 0 := by
  simp only [map_add, map_sub] at hE
  have hD : (u - v) * (conj p + conj q) + (conj u - conj v) * (p + q) = 0 := by
    linear_combination hE - hp + hq
  linear_combination (p * q * u * v) * hD - (u * v * (u - v) * q) * hp - (u * v * (u - v) * p) * hq
    - (p * q * (p + q) * v) * hu + (p * q * (p + q) * u) * hv

lemma parallel (u v p q : ℂ) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hp : ‖p‖ = 1) (hq : ‖q‖ = 1)
    (huv : u ≠ v) (hpq : p + q ≠ 0) (hE : ‖u + p - v‖ = ‖q + v - u‖) : u * v = p * q := by
  have h := key u v p q (mc_one hu) (mc_one hv) (mc_one hp) (mc_one hq) (mc_eq hE)
  rcases mul_eq_zero.1 h with h | h
  · rcases mul_eq_zero.1 h with h | h
    · exact absurd (sub_eq_zero.1 h) huv
    · exact absurd h hpq
  · exact sub_eq_zero.1 h

/-- q_k = q_{k+2} from the parallel-chord relation. -/
lemma shift (a b c d : ℂ) (hb : b * conj b = 1) (hd : d * conj d = 1) (R : a * d = b * c) :
    a * conj b = c * conj d := by
  linear_combination (conj b * conj d) * R - (a * conj b) * hd + (c * conj d) * hb

/-- **Two Hamiltonian classes on five points force concyclicity about a.** -/
theorem pentagram_forces_equidistant (o0 o1 o2 o3 o4 c0 c1 c2 c3 c4 : ℂ) (r' : ℝ)
    (h0 : ‖o0‖ = 1) (h1 : ‖o1‖ = 1) (h2 : ‖o2‖ = 1) (h3 : ‖o3‖ = 1) (h4 : ‖o4‖ = 1)
    -- pentagram class: centres c_j of radius r', chain through x0, x2, x4, x1, x3
    (e0 : c0 + c1 = o0 + o1) (e1 : c1 + c2 = o2 + o3) (e2 : c2 + c3 = o4 + o0)
    (e3 : c3 + c4 = o1 + o2) (e4 : c4 + c0 = o3 + o4)
    (k0 : ‖c0‖ = r') (k1 : ‖c1‖ = r') (k2 : ‖c2‖ = r') (k3 : ‖c3‖ = r') (k4 : ‖c4‖ = r')
    -- nondegeneracy: no point equals a, no two points coincide
    (n0 : o0 + o1 ≠ 0) (n1 : o1 + o2 ≠ 0) (n2 : o2 + o3 ≠ 0) (n3 : o3 + o4 ≠ 0) (n4 : o4 + o0 ≠ 0)
    (d0 : o0 ≠ o3) (d1 : o1 ≠ o4) (d2 : o2 ≠ o0) (d3 : o3 ≠ o1) (d4 : o4 ≠ o2) :
    ‖o1 + o2‖ = ‖o0 + o1‖ ∧ ‖o2 + o3‖ = ‖o0 + o1‖ ∧ ‖o3 + o4‖ = ‖o0 + o1‖ ∧
      ‖o4 + o0‖ = ‖o0 + o1‖ := by
  -- the pentagram centres are the f_k
  have f4 : c0 = o4 + o0 - o2 := by linear_combination (e0 - e1 + e2 - e3 + e4) / 2
  have f1 : c1 = o1 + o2 - o4 := by linear_combination (e1 - e2 + e3 - e4 + e0) / 2
  have f3 : c2 = o3 + o4 - o1 := by linear_combination (e2 - e3 + e4 - e0 + e1) / 2
  have f0 : c3 = o0 + o1 - o3 := by linear_combination (e3 - e4 + e0 - e1 + e2) / 2
  have f2 : c4 = o2 + o3 - o0 := by linear_combination (e4 - e0 + e1 - e2 + e3) / 2
  have N0 : ‖o0 + o1 - o3‖ = r' := f0 ▸ k3
  have N1 : ‖o1 + o2 - o4‖ = r' := f1 ▸ k1
  have N2 : ‖o2 + o3 - o0‖ = r' := f2 ▸ k4
  have N3 : ‖o3 + o4 - o1‖ = r' := f3 ▸ k2
  have N4 : ‖o4 + o0 - o2‖ = r' := f4 ▸ k0
  have R0 : o0 * o3 = o1 * o2 := parallel o0 o3 o1 o2 h0 h3 h1 h2 d0 n1 (by rw [N0, N2])
  have R1 : o1 * o4 = o2 * o3 := parallel o1 o4 o2 o3 h1 h4 h2 h3 d1 n2 (by rw [N1, N3])
  have R2 : o2 * o0 = o3 * o4 := parallel o2 o0 o3 o4 h2 h0 h3 h4 d2 n3 (by rw [N2, N4])
  have R3 : o3 * o1 = o4 * o0 := parallel o3 o1 o4 o0 h3 h1 h4 h0 d3 n4
    (by rw [N3, N0])
  have R4 : o4 * o2 = o0 * o1 := parallel o4 o2 o0 o1 h4 h2 h0 h1 d4 n0 (by rw [N4, N1])
  have u0 := mc_one h0; have u1 := mc_one h1; have u2 := mc_one h2; have u3 := mc_one h3
  have u4 := mc_one h4
  -- q_k = o_k * conj o_{k+1}
  have Q0 : o0 * conj o1 = o2 * conj o3 := shift o0 o1 o2 o3 u1 u3 (by linear_combination R0)
  have Q1 : o1 * conj o2 = o3 * conj o4 := shift o1 o2 o3 o4 u2 u4 (by linear_combination R1)
  have Q2 : o2 * conj o3 = o4 * conj o0 := shift o2 o3 o4 o0 u3 u0 (by linear_combination R2)
  have Q3 : o3 * conj o4 = o0 * conj o1 := shift o3 o4 o0 o1 u4 u1 (by linear_combination R3)
  have Q4 : o4 * conj o0 = o1 * conj o2 := shift o4 o0 o1 o2 u0 u2 (by linear_combination R4)
  have C : ∀ {a b c d : ℂ}, a * conj b = c * conj d → conj a * b = conj c * d := by
    intro a b c d h; have := congrArg conj h; simpa [map_mul, mul_comm] using this
  have P0 := C Q0; have P1 := C Q1; have P2 := C Q2; have P3 := C Q3; have P4 := C Q4
  refine ⟨norm_eq_of_mc ?_, norm_eq_of_mc ?_, norm_eq_of_mc ?_, norm_eq_of_mc ?_⟩ <;>
    simp only [map_add]
  · linear_combination u2 - u0 + Q1 + Q3 + P1 + P3
  · linear_combination u2 + u3 - u0 - u1 + Q2 + Q4 + Q1 + Q3 + P2 + P4 + P1 + P3
  · linear_combination u3 + u4 - u0 - u1 + Q3 + P3
  · linear_combination u4 - u1 + Q4 + Q1 + Q3 + P4 + P1 + P3

-- Axiom check.
#print axioms pentagram_forces_equidistant

end OMA.Prover25_827
