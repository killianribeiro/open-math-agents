# Prover 32: R1.H2, parallelogram scale (numerics) and a formal parallelogram bound

STATUS: PARTIAL. R1.H2 is not proved. New sorry-free Lean lemmas, a new parallelogram record (883, exact check), and a negative
assessment of the midpoint-multiplicity route.

## Lean: research/Erdos827.n_five_le.prover32_par.lean
It is prover 27's file (namespace OMA.Erdos827P27) followed by namespace OMA.Erdos827P32 (source of the addendum: p32/par_addendum.lean).
It compiles with lake env lean (about 95 s), has no sorry and no native_decide, and uses only propext, Classical.choice and Quot.sound.
One theorem uses set_option maxHeartbeats 2000000 (only a heartbeat limit).
- IsPar Q := ∃ a b c d, Q = {a,b,c,d} ∧ a + b = c + d ∧ a ≠ c ∧ a ≠ d. parSets X := 4-subsets of X with IsPar.
- quad_distinct: in a NoAP3 set, a nontrivial solution of a+b=c+d (a≠c, a≠d) has 4 distinct points.
- **eight_mul_par_le_quads** (NoAP3 X): 8 · #parSets X ≤ #quads X. Every quad maps to a parallelogram, and every parallelogram has ≥ 8 preimages.
- **par_card_le_2830** (gp, |X| = 37): #parSets X ≤ 2830. This is the formal version of prover 27's remark, which before was only checked numerically.
- **par_not_orth** (NoAP3 X, Q ∈ parSets X): ¬ IsOrth Q. With a+b=c+d we get b-d = -(a-c), so {a,c} ⟂ {b,d} would force a = c.
  **par_orth_disjoint**: Disjoint (parSets X) (orthSets X). So the parallelogram and orthocentric classes of prover 22's decomposition never overlap.

## Numerics: the true scale of #parallelograms (37 points, no 3 collinear, no 4 concyclic)
Reduction (exact, used to justify a lattice search): any finite X ⊂ R² is the R-linear image of a set S ⊂ Z^d, namely φ(X) for an isomorphism φ: ⟨X⟩ ≅ Z^d.
φ preserves a+b=c+d, and collinearity in S implies collinearity in X. Conversely, a generic projection of S has no 3 collinear and no 4 concyclic points and keeps every additive quadruple.
So max #par over planar gp 37-sets = max over 37-subsets S of Z^d with no 3 collinear points of Σ_s C(r_s,2), where r_s = #pairs with sum s.
(In a set without 3-APs each parallelogram has exactly one diagonal-sum, so #par = Σ_s C(r_s,2) = ½ Σ_v C(t_v,2), with t_v = #pairs with difference ±v.)

SA (parsa.c / parsa2.c: hard no-3-collinear constraint, incremental Σ C(r_s,2)) over boxes:
| box | best #par |
|---|---|
| {0,1}^6, {0,1}^7, {0,1}^8 | 837 (matches prover 27) |
| {0,1,2}^5 | **883** (15 of 32 seeds in run C; others 876, 849, 843, 840, 837) |
| {0,1,2}^6, {0,1,2,3}^4, 4·3^4 | 883 |
| 4·4·3·3 | 875 |
| {0,1,3}^5 | 837 |
| {0,1,3}^4 | 324 |
| mixed {0,1,2}^4 × {0,1,3} | 876 |
| {0,1,2}^7 (4 seeds, 40M iters) | 837 |
| {0,1,2,3}^4 (run I, 4 seeds) | 883 |
Record: **883 parallelograms** (best883.txt, lattice points in {0,1,2}^5). It was projected to the plane with a random integer 2×5 matrix (best883_planar.json, best883_xy.json).
verify_par.py (exact integers) finds 0 collinear triples, 0 concyclic 4-sets, 883 parallelograms by brute force, matching Σ C(r_s,2). Top r_s are 15, 8, 8, ...; top t_v are 16, 16, 15, 15, 15, 9, ...
prover 27's verify_exact.py on best883_xy.json: 0 collinear triples, 0 concyclic 4-sets, 0 orthocentric, sum e(Q) = 1766 = 2·883 (e-hist {0: 65162, 2: 883}), max pairCount 28, Def' = 19112 ≥ 13321, and the set has rainbow 5-sets.
The conic cap holds generically here: 5 generic points lie on a unique conic, and that conic is not rectangular.

Small n (box {0,1,2}^5, small_n.log): n = 8, 16, 24, 32 give 12, 100, 264, 720. At 8, 16 and 32 these are exactly the Boolean cube values (6^k − 2·4^k + 2^k)/8.
So the cube is optimal at powers of 2, within the search.

Context (literature, not formalised): Kane–Tao (2017, "A bound on partitioning clusters") prove E(A) ≤ |A|^{log2 6} for A ⊆ {0,1}^k.
If the same held for no-3-collinear sets of Z^d (consistent with all our numerics), then with E = 2n² − n + 8·#par we would get #par ≤ (37^{log2 6} − 2701)/8 ≈ 1077 (37^{log2 6} ≈ 11317).
The truth is plausibly 883 or a little above.

## Negative / false claims
- "Best #par ≈ 837" (prover 27 numerics, the parent's context): **not the maximum**. 883 is achieved (exact check above).
- "Midpoint multiplicity + no-3-collinear structure gives ≤ ~1000": the available midpoint facts do NOT even reach 2830.
  These facts are r_s ≤ 18 (≤ ⌊n/2⌋), two_centres (r_s + r_t ≤ 27, so at most one centre has r ≥ 14) and Σ r_s = 666.
  Maximising Σ C(r_s,2) under them gives 153 + 49·78 + C(11,2) = 4030. Even a hypothetical "every centre but one has ≤ 9 pairs" gives 153 + 72·36 = 2745.
  The difference side (t_v ≤ 18, giving 2830) is strictly better. The per-direction strengthening from no-3-collinear (Σ_{v ∥ δ} t_v ≤ 18) yields the same 2830 in the worst case.
  Any bound near 1000 is an additive-energy theorem for no-3-AP sets (Kane–Tao type), and no elementary route was found.
- Joint bound (one-pair + 2·par + 6·orth ≤ 4661): not proved. The per-pair combination p^diag_B + o_B ≤ 17 (if proved) would only give 2·par + 6·orth ≤ 11322.

## Remaining gap
1. #par ≤ ~1000: needs an energy bound E(X) ≤ c·n^{2.6} for no-3-collinear X (open in general; Kane–Tao covers only subsets of the Boolean cube).
2. Joint control of the one-pair term with par/orth (cs3450 has 3144 one-pair sets and 153 parallelograms; on best883, sum e(Q) = 1766 comes entirely from its parallelograms). Whether both can be large at once is untested.

Note: an SA variant that penalised collinear triples (parsa3.c, not committed) found no feasible sets in small 3-D boxes. Those runs are inconclusive, not evidence.
