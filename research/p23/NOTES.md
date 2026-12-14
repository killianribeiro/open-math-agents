# Prover 23: chord-chain structure of a radius class (H3 of prover 16's split)

STATUS: PARTIAL. H3 is not proved. New sorry-free Lean lemmas (a)+(b) below, and a NUMERICAL REFUTATION of the
hoped-for lemma "a 36-cycle class at r plus a long cycle class at r' != r forces 4 concyclic points".

## Lean: research/Erdos827.n_five_le.prover23_chain.lean (namespace OMA.Prover23_827)
Compiled with lake env lean; every theorem depends only on [propext, Classical.choice, Quot.sound]; no sorry/native_decide.
(dist_sq_coord, centres_add, centre_le_two copied verbatim from prover 13 / prover 4.)
- centre_third_eq: a != x, o1 != o2, o1 != o3, all three at distance r from a and x  ->  o2 = o3 (<= 2 centres).
- chord_midpoint: o + o' = a + x -> midpoint o o' = midpoint a x.
- chord_len_sq: o + o' = a + x, dist a o = r, dist x o = r -> dist o o' ^2 = 4 r^2 - dist a x ^2.
- sphere_card_le_three: NoFourConcyclic X -> |{y in X : dist y a = rho}| <= 3.
- equal_chords: chords of x and y (same r) of equal length -> dist a x = dist a y. With the previous lemma:
  a class has at most 3 chords of any given length.
- link_degree_le_two: NoFourConcyclic X, a,x in X, a != x ->
  |{y in X \ {a,x} : exists o, dist a o = r and dist x o = r and dist y o = r}| <= 2  (class link graph has max degree 2).
- alt_partial (any o : N -> R^2): sum_{i<j} (-1)^i ((o i + o (i+1) - a) - a) = (o 0 - a) - (-1)^j (o j - a).
- chain_dist_eq: with x i = o i + o (i+1) - a and Q_j = sum_{i<j} (-1)^i (x i - a):  dist (a + Q_j) (o 0) = dist (o j) a.
  EXACT CRITERION: o is a chord chain inscribed in Gamma(a,r) with edge midpoints (a+x_i)/2 iff all points a+Q_j
  (j >= 0, Q_0 = 0) lie on the circle of radius r centred at o 0 (a circle through a).
- chain_concyclic: the forward direction of that criterion.
- odd_cycle_centre / odd_cycle_radius: closed chain of odd length 2m+1 -> sum_{i<2m+1} (-1)^i (x i - a) = 2 (o 0 - a),
  so ||sum|| = 2r: an odd cycle's cyclic order alone fixes its centre and radius. (Even cycles: Q_{2m} = 0, prover 13.)

## (b) What the criterion gives, and what it does NOT
- A k-cycle class at radius r is exactly: a cyclic order of k points with alternating sum 0 (k even) such that the k
  partial alternating sums a+Q_0..a+Q_{k-1} are concyclic on a circle through a; then r = that circle's radius.
  Count: k-1 conditions (even k: 2 closure + (k-1) - 2 concyclicity = k-1; odd k likewise), consistent with P17/P19.
- Two classes never share an edge (one circumradius per triangle a x y), so two cycles through the same points use
  different cyclic orders and therefore DIFFERENT Q-points. The criterion gives no relation between them. If they used
  the same cyclic sequence the Q-points would lie on two circles through a and force r = r' (two circles meet twice),
  but that case cannot occur anyway.
- Hence there is no "m common midpoints" obstruction from the criterion alone, and the numerics below show none exists.

## (c) Numerics: two Hamiltonian classes CAN coexist in general position (refutes the proposed lemma)
Model (a = 0): class 1 exact by construction (o_j on the unit circle, y_j = o_j + o_{j+1}); class 2 imposed by the
criterion above for a chosen cyclic order s (n+1 equations on n+1 unknowns). Degenerate solution components
(points at a, coincident points) attract plain Newton/LM, so separation was enforced with slack inequalities
(pairwise dist >= 0.05, |y| >= 0.05, |r2 - 1| >= 0.05) in slack2.py. verify.py independently recomputes all circumradii.
| n | order s | radii | min sin (triples) | min |Im cr|/|cr| (quads) | classes of size >= 3 | L(a)=EX+21D | file |
|---|---|---|---|---|---|---|---|
| 12 | step 5 | 1, 3.0353 | 2.3e-4 | 3.9e-4 | [12,12] | 504 | sl_12_5_2 |
| 12 | step 5 | 1, 3.0535 | 1.2e-2 | 1.5e-4 | [12,12] | | sl_12_5_3 |
| 12 | step 5 | 1, 2.6932 | 9.4e-3 | 9.2e-4 | [12,12] | | sl_12_5_4 |
| 36 | step 11 | 1, 1.7182 | 5.5e-5 | 8.0e-7 | [36,36] | 3240 | sl_36_111_0 |
| 36 | step 13 | 1, 2.1837 | 6.3e-4 | 4.0e-7 | [36,36] | 3240 | sl_36_113_0 |
Residuals ~1e-27 (squared) and class radii spread <= 6e-15, so the GP margins (>= 4e-7) are ~10^7 above the noise.
Caveat: doubles only, and the 36-point margins are small. Random cyclic orders s (n = 6, 8, 12) never converged
to a nondegenerate solution; step orders did. Step 5/7/17 at n=36 had not converged when stopped.
CONCLUSION: "36-cycle at r + long cycle at r' forces 4 concyclic" is FALSE (numerically, 2 independent examples).
Two Hamiltonian 36-classes give L = 1728 + 21*72 = 3240, far below 13481, so this does not threaten H3.

## Implication for H3
Failure needs >= ~9 near-Hamiltonian classes (P19). Dimension count: 70 dof (mod similarity at a) and about 35
conditions per long cycle, so generically <= 2; we now know 2 is attained in GP. Any proof must rule out EXCESS
solution components (like the regular 36-gon, which has 17 classes but is concyclic). Rotational symmetry about a of
order >= 4 is impossible (an orbit is >= 4 points on a circle centred at a). Smaller symmetry groups G scale
dof and conditions by the same 1/|G|, so they do not beat the count. Suggested next step: show that >= 3 long
cycle classes force the Q-point circles into a pencil, giving a rigid algebraic structure that violates no-4-concyclic,
or a first-order or algebraic rigidity statement that holds globally, not only near the 36-gon.

Files: twocycles.py (first LM attempt, which finds only degenerate solutions), param2.py (Newton, degenerate), slack2.py (working), verify.py, Lvalue.py, *.log, sl_*.npy/json.
