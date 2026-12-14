import FormalConjectures.ErdosProblems.«827»
import Mathlib

/-! # Erdős 827 leaf H2, prover 6: point reflections and parallelograms

A point reflection p ↦ m - p is an isometry, so it preserves circumradii.
Consequence: if x + y = z + w (a parallelogram x z y w), then the triangles xzw and yzw
have the same circumradius: a mirror pair on the edge {z, w}. Every parallelogram in X gives
two mirror pairs (one on each diagonal). -/

namespace OMA.Erdos827P6
open Erdos827 EuclideanGeometry

theorem onCircle_image_reflect (S : Finset ℝ²) (m : ℝ²) (r : ℝ) :
    OnCircleOfRadius S r → OnCircleOfRadius (S.image (fun p => m - p)) r := by
  rintro ⟨o, ho⟩
  refine ⟨m - o, ?_⟩
  intro q hq
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
  rw [dist_sub_left]
  exact ho p hp

theorem onCircle_reflect_iff (S : Finset ℝ²) (m : ℝ²) (r : ℝ) :
    OnCircleOfRadius (S.image (fun p => m - p)) r ↔ OnCircleOfRadius S r := by
  refine ⟨fun h => ?_, onCircle_image_reflect S m r⟩
  have := onCircle_image_reflect _ m r h
  rwa [Finset.image_image, show ((fun p : ℝ² => m - p) ∘ fun p => m - p) = id by
    funext p; simp, Finset.image_id] at this

/-- Parallelogram lemma: if x + y = z + w then xzw and yzw share every circumradius. -/
theorem parallelogram_same_radius {x y z w : ℝ²} (h : x + y = z + w) (r : ℝ) :
    OnCircleOfRadius {x, z, w} r → OnCircleOfRadius {y, z, w} r := by
  intro hc
  have := onCircle_image_reflect {x, z, w} (z + w) r hc
  have hy : z + w - x = y := by rw [← h]; abel
  have hz : z + w - z = w := by abel
  have hw : z + w - w = z := by abel
  simp only [Finset.image_insert, Finset.image_singleton, hy, hz, hw] at this
  obtain ⟨o, ho⟩ := this
  exact ⟨o, fun p hp => ho p (by simp only [Finset.mem_insert, Finset.mem_singleton] at hp ⊢; tauto)⟩

end OMA.Erdos827P6
