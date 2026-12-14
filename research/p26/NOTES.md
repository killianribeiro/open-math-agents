# Prover 26: per-vertex inequality R2.H3 (H3 at a), regime S X a >= 498

STATUS: PARTIAL. H3 is not proved. Class counting is now pushed to its exact limit (D_a <= 249) in Lean, with a
matching combinatorial counterexample at D_a = 250. Two tempting reductions are refuted numerically.

## Lean: research/Erdos827.n_five_le.prover26_integral.lean (namespace OMA.Erdos827P26)
The file is a verbatim copy of prover 21's skeleton (namespace renamed) plus new material at the end.
It compiles with `lake env lean` (run from .oma/formal-conjectures). No sorry, no native_decide.
#print axioms: propext, Classical.choice, Quot.sound. Hypotheses: X.card = 37, InGeneralPosition, a in X. It does
NOT use the poor-case hypothesis, so it holds independently of the R2 split.
- dl s := min (s % 72) (72 - s % 72)  (distance to 72Z); dl_le, dl_add (subadditive), dl_sum (dl of a sum <= sum of dl).
- arith_k26: k <= 36, 4k <= s + 72  ->  12 k(k-12) + 19 dl(s) <= 72k + 108s  (proved by interval_cases k; omega).
  It is tight at (k,s) = (18,0) and (36,72).
- **EX_dl_bound: 12 EX X a + 19 dl(S X a) <= 45360 + 108 S X a.** This is an integral Lagrangian bound, summed over the
  fibres of T -> cls X a T. It is a general per-vertex bound on EX and D.
- **H3_at_of_S_le_498: S X a <= 498 (D_a <= 249) -> H3 conclusion at a** (statement verbatim). P21 reached S <= 497.
  The missing case S = 498 uses dl(498) = 6, which gives EX <= 8252.

## Class counting cannot go further (research/p26/k36_profile.py, lpprof.py)
Take the K_36 edge decomposition: 6 Hamiltonian cycles, one 35-edge path plus its last edge, and 21 perfect matchings.
It comes from Walecki's 17 Hamiltonian cycles plus the leftover matching; 10 of the cycles are split into matchings.
Every class has max degree 2 and the classes partition all 630 pairs. The profile is
(36,36)x6, (35,34), (18,0)x21, (1,0), with EX = 8257, D = 250, L = 13507 > 13481.
So route (b) of the brief (degree <= 2 per class and 35 triples per point) admits failure at every D >= 250.
The exact integer DP (lpprof.py) gives max L = 13429 at D = 249 and 13507 at D = 250, so H3_at_of_S_le_498 is optimal for counting.
Extremal adversary: about 6-7 Hamiltonian cycle classes together with about 21 perfect-matching classes of size 18.

## Numerical refutations of tempting claims (prover 17 configurations, all 37 vertices; vertex_profiles.py)
1. "D_a <= 248 in general": FALSE. D334 has 3 vertices with D >= 249 and maximum 334. Poor-valid D322 has 3 vertices,
   maximum 322. D303 has 2. In all of these the maximal class size at a is only 4, so EX = 0.
2. "Sum over harmful classes of (k(k-12)^+ - 21 P_c)^+ <= 251" (a per-bad-class reduction like P21's (3b)): FALSE.
   The tangent36cycle vertex has one 36-cycle class, harmful excess 864, and L = 2355. H3 still holds there, but only
   because the other classes have many path ends. Any proof must charge big cycles to OTHER classes' P_c.
3. "Some class of size >= 13 at a implies D_a <= 249": this dichotomy would close H3 together with H3_at_of_S_le_498,
   because with no class >= 13 we have EX = 0 and L = 21 D <= 12852. It is FALSE. grow13.py starts from poor-valid D322,
   keeps all its classes, and Gauss-Newton merges groups into one class. That gave a class of 13 with D = 322 unchanged
   (L = 6775), in general position with margins 2.1e-5 (collinear) and 1.6e-6 (concyclic) (grow13_D322_k13.npy).
   This agrees with prover 24's 24/16/16 classes at D = 322. Big classes and large D CAN coexist.
   A second run (grow_D322_s2_to36.log) grew another class from that set and reached classes 16 + 13 at D = 322 (L = 6839,
   GP margins 1.3e-5 / 6.2e-7, grow13_D322_k13_k16.npy). It stopped at 16: no further merge kept general position.

## Cleanest remaining gap
For X in general position (poor case if needed) and a in X with S X a >= 500 (D_a >= 250):
    2 EX X a + 21 S X a <= 26963,   i.e.  sum_c k_c(k_c-12)^+ <= 13481 - 21 D_a.
Counting is exhausted (see the profile above). What is needed is a GEOMETRIC bound ruling out roughly
"6+ near-Hamiltonian classes" or "~20 perfect-matching classes of size 18 together with several long cycles" at one vertex.
Numerically: best L found = 7178 (P24), best poor 6762, and no vertex with D >= 250 has more than one class >= 19.
A natural geometric target, checked with the integer DP in lp_bigcap.py:
"at most 2 classes at a with k >= 19, and D_a <= 400" closes H3 (max L = 13476). So does "at most 1 class >= 19 and D_a <= 400" (max L = 12828).
"At most 2 classes with k >= 25, D_a <= 400" does NOT close it (16752), nor with D <= 334 (15164).
"At most 1 class >= 13" does not close it with D unbounded (13716).
