

/-! # Prover 29: orthocentric 4-sets on one rectangular conic, and the conic cap

Namespace OMA.Erdos827P29 (built on prover 27's definitions above).

* rc_exists_through: through three non-collinear points and any fourth point there is a
  rectangular conic (A ≠ 0 ∨ B ≠ 0).
* orth_pair_common_rc: two orthocentric 4-subsets sharing a pair lie on ONE rectangular conic.
* orth_reflect_cdet (polynomial identity): if c is the orthocentre of xyb, all four lie on a
  rectangular conic, and s is the reflection of x in the centre of that conic, then y, b, c, s are
  concyclic (or collinear).
* refl_mem: hence (no four concyclic) the reflection in the conic's centre of a point p of an
  orthocentric Q ⊆ X lying on the conic is either outside X or another point of Q.
* orth_pair_conic_le_seven: under the leaf's conic cap, for any pair {a,a'} and any rectangular
  conic H, at most 7 orthocentric 4-subsets of X contain {a,a'} and lie on H.
-/

namespace OMA.Erdos827P29
open Finset EuclideanGeometry OMA.Erdos827P27
