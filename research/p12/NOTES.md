# Prover 12: MaRo15 vs our open leaf (Erdos827 n_five_le, poor case H2)

Paper: L. Martínez, E. Roldán-Pensado, "Points defining triangles with distinct circumradii",
arXiv:1402.6276v1 (25 Feb 2014), https://arxiv.org/abs/1402.6276 (4 pages). Text extracted with pdftotext
into /workspace/p12-paper/maro.txt on the box.

## What the paper proves n5 <= 37 with
Section 3 (p.2), the only geometric input, quoted: "The proofs are mostly combinatorial. In fact the only geometric
property we use is the following: if 3 triangles have the same circumradius and share an edge, then 4 of their
vertices lie on a circle."
Proof of second part of Thm 1.2 (p.3, no equation numbers): "These two triangles must have a vertex in common,
let f(G) = A be this vertex and let g(G) = {{B, C}, {D, E}} ... so that R(ABC) = R(ADE)." Then "there is a point A
assigned by f to (1/37)C(37,5) of the 5-tuples", "there is a pair, say {B, C}, in (2/37)C(37,5)/C(37,2) = 36 of them",
"giving a total of 37 triangles with equal circumradius and a common vertex A. Since there are only 36 points in
F \ {A}, there must be another point belonging to 3 of these triangles."
Bézout appears ONLY in Section 4 (p.3-4, Lemma 4.1, general O(k^9) bound): the degree-<=6 curve C(AB,CD) =
{|AX|^2|BX|^2|AB|^2|CDX|^2 - |CX|^2|DX|^2|CD|^2|ABX|^2 = 0} meets an irreducible curve D of degree <= 6 in <= 36
points. It is NOT used for n5 <= 37 and Theorem 1.2 is an input to Lemma 4.1 ("By Theorem 1.2 we may assume l >= 5").

## Verdict on the gap (Q2)
Genuine gap, not a misreading. Two triangles in a 5-set meet in 1 OR 2 vertices; the proof silently assumes 1
({D,E} disjoint from {B,C}). If they share an edge (ABC, ABD), G is not determined by the pair, the "37 triangles"
need not be distinct, and nothing in the paper treats this case. This shared-edge case is exactly M (mirror pairs).
Natural repair: discard 5-sets whose only equal-radius pairs share an edge (<= 33*M of them) and rerun the pigeonhole
on the 37*630 = 23310 slots (A,{B,C}): needs 2(435897-33M) > 35*23310, i.e. M <= 847 (with the printed 1/37 and
C(37,2) denominators: M <= 141; charging 31 fifth points instead of 33 gives ~902, the figure in the notes).
Rigorous bound: M <= 666*17 = 11322 (fibre lemma). Valid poor-case configurations reach M = 3450, so no repair of the
form "M small" exists; the theorem is not refuted (those sets contain rainbow 5-sets) but the printed proof is incomplete.
Our tree's count/hull/energy/fan inequalities are a stronger repair with threshold M <= 4661, still open.

## Intersections needed (Q3)
- paper, n5: circle ∩ circle only (two circles of radius r through 2 points; <= 2 apexes) = card_onCircleOfRadius_le_two (done).
- paper, Thm 1.1: deg 6 ∩ deg <= 6 <= 36 (general Bézout) -- not needed for us.
- our leaf: rectangular conic ∩ rectangular conic <= 4 (deg 2·2) -- FORMALIZED here, Bézout-free;
  rectangular conic ∩ circle: <= 3 points of X free from general position (no 4 concyclic);
  rectangular conic ∩ line: <= 2 free from general position.

## Lean (research/Erdos827.n_five_le.prover12_conics.lean, sorry-free, axioms propext/choice/Quot.sound)
- hyp_inter_le_four: on (x-x0)(y-y0)=k, k≠0, a conic not a multiple of uv-k has <= 4 points (quartic roots).
- pencil_le_four, two_rect_conics_le_four, two_rect_conics_le_four_of_nonTrilinear:
  two rectangular conics A(x²-y²)+2Bxy+Dx+Ey+F with non-proportional coefficient vectors share <= 4 points of a
  non-trilinear set. Corollary: five points of X lie on at most one rectangular conic, so sum_H C(n_H,5) <= C(37,5).

## Plan (Q4) -- following the paper does NOT close the leaf; the paper has no argument for this case.
Suggested next lemmas: (1) pencil partition: for a pair {x,y} with midpoint m, the rectangular conics centred at m
through x partition X\{x,y} (base locus = {x,y}, by sq_eq_cases), so M = sum_{xy} sum_classes C(c,2);
(2) two classes of different pairs on different conics overlap in <= 4 points (this file); (3) an extremal bound
on sum C(c,2) under (1)+(2)+poor case (c <= 22). Step (3) is the open research step.
