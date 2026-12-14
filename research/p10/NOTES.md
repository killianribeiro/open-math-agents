# Prover 10 (adversary): is "poor case => M <= 4661" plausible?

M = unordered mirror pairs (triangles sharing an edge, equal circumradius, apexes not concyclic).
Equivalent forms: M = sum_H p_H C(n_H-2,2), and centre-0 part for X=-X: M_0 = sum over u-lines (u=w^2) of k*C(2k+j-2,2)
(k = antipodal pairs on the line, j = unpaired points, k+j <= 12).

## Verdict
**Nothing above 4661 was found. The best valid M is still 3450**, prover 7's centrally symmetric set
(L12 + L7 in the u-plane sharing a u-point, plus a single point on L7). Every structured family tested
stays near 3450. The leaf's other hypotheses fail by a wide margin on every large-M example (see below).

## Tools (research/p10)
- t.py: fastM (complex criterion), bruteM (circumradius brute force, p6/mtools), gpvals (normalised
  collinearity and Im cross-ratio), mcf (batched SVD over all 66045 4-sets: largest centre-free subset of a
  rectangular conic, plus the list of conic contributions).
- verify.py: rebuilds cs3450 in mpmath at 60 digits. Results: min normalised |cross| = 1.76e-4; min
  normalised |Im cr| = 1.26e-6; brute-force M from R^2 = 3450. The equal radii agree to a relative 6e-58,
  while the smallest gap between unequal radii is 1.4e-7, so the count is exact. Float fastM = bruteM = 3450, mcf = 12.
- leafq.py: leaf quantities via /workspace/p5/scratch/p5_eval.py.
- greedy.py (swap local search with parallelogram-completion candidates and a gp prefilter), build.py
  (constructive greedy with parallelogram and mirror-circle-intersection candidates), pencil*.py, mid.py, cube.py.

## Results
| construction | M | valid? |
|---|---|---|
| cs3450 (p7): 24 points on H1 + 15 on a concentric H2 | 3450 | yes (60-digit check) |
| H1 (24, xy=1) + H2 in the orthocentric pencil sharing 4 points with H1 | 3684-3774 | NO: concyclic (see obstruction 1) |
| H1 (24) + H2 through 3 points a,b,c of H1, c reflected | 3504-3518 | NO: a,b,-c,c' concyclic (obstruction 2) |
| H1 (24) + H2 centred at mid(a,b) through c, c unpaired (n=16, p=7) | 3409 | yes (float gp; mcf 12) |
| projected cube {0,1}^5 + 5 points | 1440 (= 2 x 720 parallelograms) | yes |
| cube after greedy swaps | 1674 | yes |
| constructive greedy from random | ~600 | - |
| swap local search from cs3450 / mid3409 | stuck at 3450 / 3409 | - |

## Exact optimisation, centrally symmetric case (centre-0 part M_0)
18 antipodal pairs (u-points) + 1 single. The centre itself cannot be in X, since 0, w, -w are collinear.
f(k)=k(k-1)(2k-3) per line.
- Max k = 12 (line L): any other line meets L in <= 1 point, so it has k <= 7. Over placements of the 6
  outside points: all 6 collinear with one L-point gives f(7) = 462, plus 66 lines with k = 2 (2 each) = 132,
  for 3366 in total. A 5+1 split gives 474 < 594, and spread-out splits give less. The single point does best on L7
  (k=7, j=1: 546, i.e. +84); putting it on k=2 lines gives at most +24. **Max M_0 = 3450.**
- Max k = 11: 2090 + 728 + 140, and the single on L gives +220, so <= 3178. Max k <= 10 gives less still.
  Two big lines would need >= 23 u-points.
So 3450 is the maximum of M_0 for centrally symmetric sets. Off-centre parallelograms would need extra
additive coincidences x+y=x'+y'. Each costs 2 real conditions and adds 4. With about 19 free real parameters,
that is roughly +40 at most, so nothing near +1211.

## Obstructions found (why the two-conic constructions stall)
1. On H1 = {xy=1}, the points t1..t4 are concyclic iff t1t2t3t4 = 1, and orthocentric iff the product is -1. A centrally
   symmetric H1 (needed for p=12) contains t and -t. So **every orthocentric 4-set of X∩H1 gives a concyclic
   4-set**, and a second rectangular conic shares at most 3 points of X with H1. Any rectangular conic through 3 points
   passes through their orthocentre, so the 4th point h must stay outside X.
2. Let H2 be a rectangular conic through a,b,c ∈ H1 with centre m. Then a, b, -c, 2m-c were concyclic in every case
   tested (generic pencil members and the centre at mid(ab)): the circle through a,b,-c meets xy=1 again at h.
   So c cannot be paired on H2, which gives n2 <= 16, p2 <= 7, i.e. <= 637. A 24-conic plus a second conic is then
   2772 + 637 = 3409, below the concentric 3450.
3. Dihedral or orbit constructions: a rotation of order 4 gives concyclic orbits, and two reflection-symmetric
   pairs form an isosceles trapezoid, which is concyclic. Only C2 symmetry, which is the one that gives mirror pairs,
   survives general position.
4. Heuristic budget: one conic gives at most 2772 (n=24, p=12). Two conics with n >= 20 would need >= 37+ points
   with only 3 shared, and 20+20 sharing 3 gives 3060. A third conic shares <= 4 with each, so n3 <= 8 and it adds
   <= 60. Reaching 4661 would need ~1200 from small conics: ~20 conics with (n,p) = (8,4) or ~65 with (6,3), each a
   positive-codimension coincidence. Nothing found comes close.

## Leaf hypotheses on the best examples (p5_eval, tol 1e-9)
| set | M | EX | Def' | N | D4 | hull | count | hull | energy | fan | two dense radii |
|---|---|---|---|---|---|---|---|---|---|---|---|
| cs3450 | 3450 | 0 | 15744 | 20004 | 3297 | 8 | FAIL (-353934) | ok | FAIL (-606888) | ok | FAIL (max class 4) |
| mid3409 | 3409 | 0 | 15826 | 19924 | 3322 | 5 | FAIL | ok | FAIL | ok | FAIL |
| cube1674 | 1674 | 0 | 19296 | 6696 | 837 | 11 | FAIL | ok | FAIL | ok | FAIL |
So the large-M configurations satisfy none of the leaf's count, energy or dense-fan hypotheses. Those hypotheses
need radius classes of size >= 13 at a vertex, which is a completely different structure from mirror-rich sets.
The bound M <= 4661 is only needed under gp and the poor case, and on this evidence it holds with about 35% slack (3450 vs 4661).
