# Prover 13: dense radius classes, chord model (Erdős 827 n_five_le, leaf H2)

STATUS: PARTIAL. No rigidity theorem and no proof of the leaf. One compiled structural file:
research/Erdos827.n_five_le.prover13_chord.lean (sorry-free, no native_decide, lake env lean clean).

## Chord model (proved in Lean, paper version)
Fix a vertex a ∈ X and a radius r. Let Γ = Γ(a,r) = circle of radius r about a.
A triangle {a,x,y} with circumradius r has its circumcentre o on Γ.
1. centre_le_two: a centre o ∈ Γ has at most 2 points of X\{a} at distance r (no four concyclic).
   So each o is the circumcentre of at most one class triangle.
2. class_centres: if {a,x,y} and {a,x,z} (y≠z) both have radius r with centres o, o', then o≠o' and
   o + o' = a + x (the rhombus a-o-x-o').
Consequence: the class at (a,r) is the chord graph of Γ. Each x ∈ X\{a} with |x-a| < 2r is a unique
chord {o,o'} of Γ with o+o' = a+x. A class triangle a x y is a centre shared by the chords of x and y.
Centres have chord-degree ≤ 2, so the class is a disjoint union of chord paths and chord cycles.
Class size k = number of centres of degree 2. A path with e chords gives e points and e-1 triangles.
A cycle with e chords gives e points and e triangles.
The class needs (n points) + (#paths) angles + r, against 2n coordinates. So a class of size k has
codimension k-1 (12 for k = 13), relative to a fixed a. This is the dimension count prover 5 used, now
with an explicit parametrisation.
3. alt_sum_walk / alt_sum_even_cycle: along a chord walk x_j = o_j + o_{j+1} - a, the alternating sum
   over 2m consecutive points is o_0 - o_{2m}. On an even chord cycle it is 0, so
   x_0 - x_1 + x_2 - ... - x_{2m-1} = 0 (an additive relation; length 4 gives a parallelogram).
Odd cycles carry no additive relation (the alternating sum is 2o_0 - a).

## Global per-radius picture (paper, elementary)
For a fixed r, let C_r be the set of circumcentres of radius-r triangles. Then the bipartite graph
X–C_r with x~o iff |x-o| = r has every centre of degree exactly 3, and is K_{2,3}-free from both sides
(two points share ≤ 2 centres, and two centres share ≤ 2 points). The class size k_a(r) is deg(a).
A dense class is a vertex of degree ≥ 13. If t vertices are dense at the same radius r, then
|C_r| ≥ 13t/3. Γ(a,r) ∩ Γ(b,r) has ≤ 2 centres, so two dense classes at one radius share ≤ 2 centres.
None of this bounds the number of dense classes across different radii, which is what the count
hypothesis needs (≥ 27).

## Why no rigidity proof
* A single class is a free chord path. Two classes at one vertex are two independent chord structures
  on concentric circles. Nothing is forced at a single vertex (consistent with prover 1).
* "≤ 26 dense classes unless rich conic" is an Elekes-Szabó-type rigidity claim. The chord model turns
  it into: 37 points, each of ≥ 27 (vertex, radius) pairs needs ≥ 13 shared chord endpoints. The dimension
  count gives ≤ 5 generically (70 dof, 12 per class), but making that rigorous needs transversality /
  Bézout-type algebraic geometry, which is not available in Mathlib in usable form.
* Sanity check against the hyperbola: on a rectangular hyperbola H centred at m, a class chain needs
  x_{i+2} = 2m - x_i (the conic of each consecutive triple is H itself). The chain then closes after 4
  steps (x1, x2, 2m-x1, 2m-x2), so classes on one conic have size ≤ 4. This matches "max class 4" in the
  M≈3450 sets. Dense classes need the conics H_i to change along the chain, so mirror-rich and dense-rich
  structures pull in opposite directions. This is a heuristic, not a theorem.

## Suggested next formal step
The cleanest lemma that would actually close something: a chord path of length ≥ 13 at a, together with
the two-dense-radii hypothesis and ≥ 27 classes, forces 13 centre-free points on one rectangular conic.
I could not find a proof. Numerics are owned by prover 15.
