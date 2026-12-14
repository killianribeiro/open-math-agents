# Prover 6 notes: Erdos827 n_five_le leaf H2 (poor case)

Status: PARTIAL. Leaf not proved. Direction (b) refuted at the combinatorial level. Strong numerical evidence for Prover 4's target M <= 4661.

## 1. Direction (b) is refuted combinatorially (research/p6/abstract.py)
Abstract model: points Z/37, "radius" of triangle {x,y,z} := +-(x+y+z) mod 37 (19 colours).
- Every edge plus colour has <= 2 apexes, so each colour class at each vertex is a max-degree-2 graph (the same local structure as the geometry).
- Def' = 1224, EX = 503388, N = 759798, D4 = 10557.
- count 23310+21*1224 = 49014 <= 503388 OK; energy 46*D4+N = 1245420 >= 778554 OK; fan N+18*Def' = 781830 <= 803862 OK; hull needs hull <= 38, OK.
So the numeric hypotheses plus degree-2 per radius class at every vertex are jointly feasible. A proof must use metric geometry beyond the degree-2 polygon structure. This model still has 72864 rainbow ("good") 5-sets, though.

## 2. Direction (a): no-good-5-set covering
If no 5-set is good, then every 5-set contains an equal-radius pair of triangles: either edge-sharing (a mirror pair, covering 33 5-sets through its 4-set) or vertex-sharing (covering 1).
So C(37,5) = 435897 <= 33*M + P1, where P1 = N/2 - SigmaE and SigmaE = 2M.
That gives 15.5*SigmaE + N/2 >= 435897. Under the hypotheses the left side can reach about 7.5e5, so the first moment gives no contradiction.
Abstract annealing (research/p6/anneal*.c) from the +-sum model, minimising good 5-sets subject to degree <= 2: it stalls near 66.7k from 72.9k. That is weak evidence that abstract colourings always keep rainbow 5-sets, but nothing provable here.

## 3. Identity (local, exact)
For a vertex b and a radius r, let G_b^r be the degree-<=2 graph on X\{b}. Then:
- SigmaE = sum_b sum_r n2(G_b^r)
- sum_r n1(G_b^r) = 36 + 2*Def'_b
- sum_r #paths(G_b^r) = 18 + Def'_b, where Def'_b = sum_c (17 - pairs(bc)) and SigmaDef' = sum_b Def'_b.
So Def' counts the open (path) components of the inverted tangent polygons, minus 18 per vertex. Cycles are allowed even at hull vertices (excircle type), so this gives no free lower bound.

## 4. Prover 4's mirror-pair target M <= 4661: numerical evidence that it holds in the poor case
Tools: research/p6/mtools.py (M counter, general-position check, max centre-free subset on any rectangular conic through a 4-set).
- Verified M = sum_H p_H*C(n_H-2,2) on examples.
- Pairs symmetric about a common centre 0 correspond to lines in the P^2 of centred conics (A:B:F). A hyperbola holding k pairs is a k-fold point of the arrangement and contributes g(k) = k*C(2k-2,2) (g(12) = 2772, g(7) = 462, g(2) = 2). The best arrangement of 18 lines is a 12-fold point plus a 7-fold point sharing one line, plus 66 double points: M = 3366.
  research/p6/constr1.py builds it: 12 pairs on uv=1, plus 7 pairs on u^2-v^2=0.7 (one pair shared), plus 1 generic point. Result: 37 points, M = 3366, general position (0 collinear triples, 0 concyclic 4-sets), max centre-free subset on a rectangular conic = 12. It is poor-case eligible.
- Two-centre variants (constr3.py): distinct rectangular hyperbolas share <= 3 points of X (except on orthocentric 4-sets). These give M around 3063, lower.
- Conjecture: the poor case has M <= ~3400 < 4661. Proving it is an incidence problem: for each pair {x,y}, the pencil of rectangular hyperbolas centred at the midpoint partitions the other 35 points, and M = sum over pairs of sum over members of C(c_H,2). Nothing here proves it yet.

## 5. Lean (compiled, no sorry): research/Erdos827.n_five_le.prover6_reflection.lean
- onCircle_image_reflect, onCircle_reflect_iff: a point reflection preserves OnCircleOfRadius.
- parallelogram_same_radius: x + y = z + w gives OnCircleOfRadius {x,z,w} r -> OnCircleOfRadius {y,z,w} r. Every parallelogram is 2 mirror pairs: the n_H = 4, p_H = 2 term of the M formula.
