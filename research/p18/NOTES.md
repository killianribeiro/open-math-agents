# Prover 18: per-vertex H3 of prover 16's split (Erdős 827 n_five_le, poor case)

STATUS: PARTIAL. H3 is not proved. One sorry-free Lean file of supporting arithmetic, plus a refutation of the
"pure EX bound" route and some structural facts.

## Lean: research/Erdos827.n_five_le.prover18_local.lean (namespace OMA.Erdos827P18)
Compiles clean with lake env lean, with no sorry and no native_decide. lint.py only accepts proofs/, reductions/ and statements/ files.
- card_pairs_through: a ∈ X  ->  #{B ∈ X.powersetCard 2 : a ∈ B} = |X| - 1.
- S_le: EdgeFibre (= H1, the same statement as the reduction's H1) -> |X| = 37 -> general position -> S X a ≤ 1224.
- H3_conclusion_of_EX_le: H1 + EX X a ≤ 629  ->  H3's conclusion at a (the expression is copied verbatim from the reduction).
  This settles H3 at every vertex with EX_a ≤ 629. H3 can fail only at vertices with EX_a ≥ 630.

## The pure EX route is dead: "EX_a ≤ 629 at every vertex" is FALSE in general position
research/p16/tangent.py (rerun): a jittered 36-chord tangent cycle gives EX_a = 864 and S_a = 36 (local.py counts
degree-2 points, i.e. D), so L = 1620. A proof of H3 must therefore TRADE EX_a against S_a = 2·D_a.

## Structure at a vertex (inverted plane, a -> O, Y = 36 inverted points)
- Class h is the set of connecting lines of Y at distance h from O (tangent to C_h). Each y has ≤ 2 such lines per h:
  the two tangents from y, mirror images across line Oy.
- D_y := #h where y has degree 2 = #mirror pairs {x,z} (lines yx, yz symmetric about Oy) ≤ 17 (35 is odd).
  D = Σ D_y = S_a/2, and Σ_classes P = 630 - D (endpoints: Σ_y (35 - 2 D_y) = 2ΣP).
- H3 at a  <=>  EX_a + 21·D ≤ 13481. Since D ≤ 612, failure needs EX_a ≥ 630 AND D ≥ (13482 - EX_a)/21.
  Example: one 36-cycle (EX = 864) fails only if D ≥ 601, i.e. at least 25 of the 36 points have D_y = 17
  (all 34 partners but one mirror-paired about Oy). Two 36-cycles fail only if D ≥ 560.
- Bisector trichotomy (paper proof): D counts pairs (triangle xyz, vertex y) where O lies on a bisector (internal or
  external) of the angle at y. If O is on bisectors at two vertices, it is the incentre or an excentre, so it is on
  bisectors at all three. That is exactly the 3-cycle case, where all three sides are tangent to one C_h. Each
  triangle contributes 0, 1 or 3 to D.
- Combinatorics alone cannot work: K_36 = 17 Hamiltonian cycles + 1 perfect matching gives classes with
  Σ[k(k-12)^+ + 21(k-P)] = 17·1620 + 108 = 27648 > 13481 (the regular 36-gon around O). It satisfies every degree,
  parity and partition constraint. The only thing it violates is no-4-concyclic (all 36 points lie on a circle centred at a).
- Why H3 is very likely true: large D needs each y to see the other points mirror-symmetric about Oy. Global
  dihedral symmetry is impossible, because orbits of size ≥ 4 on a circle centred at O break no-4-concyclic, and an axis
  holds ≤ 1 point (no a,x,y collinear). Numerics: max L ≤ 6762 on every known set (prover 16).

## Suggested next lemma (the real crux)
Bound D_a = #{(y, mirror pair)} well below 612, or bound #{y : D_y ≥ 16}, using no-4-concyclic. For a fixed pair {x,z}, the locus of y
with Oy bisecting angle xyz is a circular cubic through O, x, z (strophoid type). D = Σ_{xz} |Y ∩ cubic_xz|. A
cubic-vs-circle Bézout bound (≤ 6, cf. prover 14's card_le_of_poly) is the kind of tool needed. For example, D ≤ 560 together with
EX_a ≤ 1721 = 13481 - 21·560 would close H3. Any pair (D0, E0) with E0 + 21·D0 ≤ 13481 works.
