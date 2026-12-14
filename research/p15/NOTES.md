# Prover 15 (numerics): how large can EX and the number of dense classes get in the poor case?

Setting: 37 points in general position (no 3 collinear, no 4 concyclic). Poor case: every centre-free subset of a
rectangular conic has at most 12 points (checked with p10's mcf). A *dense class* is a (vertex a, radius) class of
chords {b,c} with R(abc) = the radius and size >= 13. EX = sum over such classes of c(c-12).
The leaf needs EX >= 23310 + 21 Def'. On our examples Def' is about 22644, so EX would need to be about 498800.

## Headline numbers (all sets below are gp and poor-case, verified)
| construction | dense classes | class sizes | EX | Def' | N | D4 | mcf | max L(a) (H3 threshold 13481) |
|---|---|---|---|---|---|---|---|---|
| 4 matching classes of size 18 (4 vertices) | 4 | 18x4 | **432** | 22644 | 1584 | 0 | 4-5 | 108 |
| 3 matching classes of size 18 | 3 | 18x3 | 324 | 22644 | 1110 | 0 | 4-5 | 108 |
| hub path class of size 18 at one vertex | 1 | 18 | 108 | 22610 | 340 | 17 | 4 | **465** |
| 6 dense classes of 13 at 6 vertices | 6 | 13x6 | 78 | 22644 | ~1255 | 0 | 4-5 | 13 |
| 6 dense classes of 13: two radii at vertex 0 + 4 other vertices (leaf-style fan) | **6** | 13x6 | 78 | 22644 | ~1180 | 0 | 4-5 | 26 |
| 5 dense classes of 13 | 5 | 13x5 | 65 | 22644 | ~1040 | 0 | 4-5 | 13 |

- **Max number of dense classes found: 6.** This includes the leaf's own pattern: one vertex with two dense radii.
  7 classes of size 13 (single radius, lam=1) had 0 successes in 405 tries. Their best residual was 3e-8, and every
  near-solution collapsed (cyc -> 0 or points coinciding). Two extra radii on top of 5 classes (5p2, 7 classes) also had
  0 successes in about 700 tries. With lam=2 (shared edges), 6 and more classes only gave collapsed solutions.
- **Max EX found: 432**, from 4 vertices each carrying a class of 18. For comparison the leaf needs about 498800, so
  this is roughly 1000x too small. The count gap EX - (23310 + 21 Def') is about -498400 on every valid example.
- On every valid example the hull inequality holds and the fan inequality holds. The energy inequality fails by about
  777000, and no example has two dense radii except the 5p1 family. In that family two=True, but the count and energy
  inequalities still fail by huge margins.

## Constructions and method
- Each prescribed class is a list of triangles through a. We solve log R(t) - log r_g = 0 with minimum-norm
  Gauss-Newton (scipy lstsq steps, analytic Jacobian), starting from many random configurations. Early Levenberg-Marquardt
  runs without a Jacobian were too slow, and a barrier against degeneracy did not work. So we filter afterwards:
  residual < 1e-11, normalised collinearity > 1e-7, concyclicity (p5_eval gp) > 1e-10.
- Incidence patterns: random 3-uniform hypergraphs with prescribed degrees (hyper, hyperopt in lib15.py). The key
  parameter is lam, the maximum number of class chords through one pair {a,b}. lam=1 means the link graph of every class
  is a matching.
- 6 classes of 13 works robustly only with lam=1: about 43 gp solutions out of about 800 tries for d6, plus 8 for 5p1.
  With lam=2 the 6-class systems converged only to degenerate configurations.
- mpmath at 40 digits (verify15.py): in the dense classes the radii agree to a relative 1e-13 or better, while the
  nearest other radius at the same vertex differs by at least 1e-5. The minimum normalised collinearity is 1e-6 to 1e-5,
  and the minimum normalised |Im cross-ratio| over 4-sets is at least 1e-6. So the classes and gp are genuine.

## Structure of the optimisers
- In every valid example with dense classes, **the link of each dense class is a matching**: the class chords are
  pairwise disjoint, so no two triangles of the class share an edge. A matching on the 36 other points has at most 18
  edges, so **a class whose link is a matching has size <= 18**. Size 18 (a perfect matching, all 36 points used) is
  realised, at up to 4 vertices at once.
- These sets are not built on rectangular hyperbolas. mcf is 4-5, and D4 = 0 (no 4-set has two triangles of equal
  radius). So large EX and many dense classes do NOT have to come from rectangular conics. They come from independent
  equal-radius matchings, which are easy to realise.
- Hub experiment: one class at vertex 0 whose link is a path b1-b2-...-b_{c+1}. Consecutive chords share an endpoint,
  so consecutive triangles share an edge {0, b}. For size 18 (17 shared edges, mirror-type) gp solutions exist: 2 out of
  310, with normalised |Im cr| about 1.5e-6 and 3e-6. For size 19 and 24 the equations were solved to 1e-15, but every
  solution had concyclic 4-sets. So we found no class bigger than 18 in gp, with or without mirrors. This is numerical
  evidence only, not a proof.
- Mirror-pair counting (combinatorial, not proved here): with 36 other points, a link with c edges has at least
  2c - 36 incidences above degree 1. Each such incidence is a shared edge {a,b} between two class triangles, i.e. a
  candidate mirror pair (or a concyclic one, which gp forbids). Hence c > 18 forces edge-sharing inside the class.

## Bearing on H3 (per vertex: L(a) = EX_a + 21 d2sum <= 13481, with d2 = k - P per class)
- Matching classes have P = k, so d2 = 0 and L(a) = EX_a. The best matching vertex found has L = 108 (one class of 18).
- The hub path class of 18 has P = 1, d2 = 17, so L(a) = 108 + 357 = 465. That is the largest L(a) found here, still
  about 29x below 13481.
- Even the extreme matching case cannot threaten H3: the 630 chords at a split into classes, and matching classes have
  size <= 18, contributing at most 18*6 = 108 each. So matching-only vertices have EX_a <= 35*108 = 3780 < 13481.
- So in all realised configurations, H3-relevant excess comes only from non-matching (path or cycle) links. This is
  consistent with P16/P19's picture that H3 can fail only through many near-36-cycle classes (one 36-cycle gives
  L = 1620, so about 9 are needed at one vertex). We found no cycle class at all, and no class larger than 18.
  Nothing here contradicts the claim that about 9 near-36-cycle classes are needed, but nothing proves it either.

## Files (research/p15)
lib15.py (solvers, hypergraph generators, mirror residual), expA-H.py (experiments), evalset.py (p5_eval + mcf),
analyze.py (per-vertex class structure), verify15.py (mpmath 40-digit checks), local15.py (L(a)), ALL_EVAL.txt
(p5_eval output for all 271 saved sets; 4 are degenerate and excluded). Representative sets (*.npy):
G_5p1_* (6 classes with the leaf-style double radius), G_d6_* (6 classes), H_big4_18_* (EX 432), H_hub18_* (path class).
