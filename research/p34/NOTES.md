# Prover 34: H3 at a in the poor case (leaf H3, R1.H3.R3.H1.R1.H2.R1.H3.R2.H2)

STATUS: PARTIAL. H3 in the poor case is NOT closed. New in Lean (sorry-free, no native_decide, axioms
[propext, Classical.choice, Quot.sound], p34/compile.log, exit 0): a sharper EX reduction, "EX ≤ 629 alone closes H3",
and the converse of P31's kap_four_cycle (every 4-cycle of a radius class is a pair of symmetric pairs on ONE
rectangular conic, plus the parallelogram law). Numerics below; two candidate claims are refuted.

## Lean: research/Erdos827.n_five_le.prover34_exred.lean
Lines 1-966: verbatim copy of prover 28's file up to (not including) its Kap section, namespace OMA.Erdos827P34.
Hypotheses as P26/P28: X.card = 37, InGeneralPosition, a ∈ X (no poor hypothesis used anywhere).
- big13 / **N13 X a** = number of triples at a whose radius class has ≥ 13 triples.
- **EX_le_N13_N19**: EX X a ≤ 6·N13 X a + 18·N19 X a. (per triple k-12 ≤ 6[k≥13] + 18[k≥19], k ≤ 36). Strictly
  sharper than P28's EX ≤ 3780 + 18·N19 (6·N13 ≤ 3780 always).
- **S_le_1224**: S X a ≤ 1224 (D ≤ 612), from S + U = 1260 and U ≥ 36.
- **H3_at_of_EX_le_629**: EX X a ≤ 629 → H3 conclusion at a (verbatim statement). Tight: 2·629 + 21·1224 = 26962.
- **H3_at_of_N13**: 12·N13 + 36·N19 + 21·S ≤ 26963 → H3 at a. In D terms: **6·N13 + 18·N19 + 21·D ≤ 13481**.
- Namespace OMA.Erdos827P34.Br: verbatim copy of prover11_bridge.lean lines 22-222 (centres_add, mirror_rect_conic ...),
  plus **four_cycle_parallelogram_conic**: triangles a y x, a y x', a y' x', a y' x all with circumradius r (a ≠ x, x', y, y'),
  and none of the quadruples {a,y,x,x'}, {a,x',y,y'}, {a,y',x',x}, {a,x,y',y} on one circle of radius r ⇒
  x + x' = y + y' AND ∃ A B D E F, (A ≠ 0 ∨ B ≠ 0), all of a, x, x', y, y' on A(p0²-p1²)+2Bp0p1+Dp0+Ep1+F = 0, and
  both {x,x'} and {y,y'} satisfy the poor-case symmetry equations (exact Poor format). Proof: the four circumcentres
  telescope via centres_add (o1+o2 = a+y, ...), so x+x' = y+y'; mirror_rect_conic at apex y gives the conic centred at
  (x+x')/2; y' = x+x'-y is then on it by centre symmetry (linear combination from p34/sym_lc.py).
  With P31's kap_four_cycle this is an iff: 4-cycle components of radius classes at a = pairs of symmetric pairs on
  rectangular conics through a.

## Numerics (p34/an34.py, cyc34.py, scan34.py; mp40 coordinates, mcf via p10/t.py)
| config | D | EX | N13 | N19 | B19 | L=EX+21D | 18N19+21D | 6N13+18N19+21D | mcf |
| P30 poor_3big_30_30_22 | 322 | 1300 | 82 | 82 | 3 | 8062 | 8238 | 8730 | 12 |
| P30 poor_3big_22_22_20 | 322 | 600 | 64 | 64 | 3 | 7362 | 7914 | 8298 | 12 |
| P30 poor_22_18_D322 | 322 | 328 | 40 | 22 | 1 | 7090 | 7158 | 7398 | 12 |
| P30 poor_24_D322 | 322 | 288 | 24 | 24 | 1 | 7050 | 7194 | 7338 | 12 |
| P33 rec33_D351 | 351 | 0 | 0 | 0 | 0 | 7371 | 7371 | 7371 | 12 |
| P31 p31_c20 | 297 | 160 | 20 | 20 | 1 | 6397 | 6597 | 6717 | 12 |
| P30 rec_22_20_18_D322 | 322 | 488 | 60 | 42 | 2 | 7250 | 7518 | 7878 | **13 (not poor)** |
| P30 rec_3x20_D322 | 322 | 480 | 60 | 60 | 3 | 7242 | 7962 | 7962 | **13 (not poor)** |
(The 12 P30 poor_merge_* files: D 322, EX 0.) Thresholds: 13481 / 9701 / 13481. Best poor L = 8062 (margin 5419).

Class structure (cyc34.py): in EVERY poor configuration checked, every component of every class of size ≥ 5 is either a
4-cycle or a 2-edge path, and every 4-cycle is (numerically, residual ~1e-16) a pair of symmetric pairs on K1 or K2
(the two rich conics). Class 30 of poor_3big = 4 K1-cycles + 3 K2-cycles + one 2-path.

## Claims checked
- "Every 4-cycle in a class comes from mirror pairs on one conic": TRUE, now a Lean theorem (above), any X in GP.
- "All 4-cycles of ONE class come from a single conic": **FALSE** (poor_24_D322's 24-class and poor_3big's 30/30/22
  classes mix K1- and K2-cycles). So a class can reach 4·(5+3) = 32 from two rich conics (K1 ≤ 11 pairs → ≤ 5 disjoint
  4-cycles, K2 ≤ 7-8 pairs → ≤ 3-4), plus paths.
- "EX ≤ 629 in the poor case" (route (a) with D ≤ 612): **FALSE**, EX = 1300 in poor_3big_30_30_22. So route (a) needs
  a joint bound; EX ≤ 13481 - 21·D is what is required (≤ 6110 at D = 351).
- rec_3x20_D322 and rec_22_20_18_D322 are NOT poor (mcf 13); don't cite them as poor-case examples.

## Route (b) (pairing exclusivity) gives exactly D ≤ 612, nothing more
two_partners_concyclic says: x paired with z on a conic through a,x,y and with w ≠ z on another ⇒ a,y,z,w concyclic.
But "x paired with z on a conic through y" means y ∈ H_xz, i.e. R(a,y,x) = R(a,y,z) (mirror at apex y). So two such
conics give three triangles on edge ay with one radius, already excluded by three_insert_impossible. Exclusivity is
therefore the same statement as "the partner pairs at each apex y form a matching", k_y ≤ 17 (35 odd), D ≤ 36·17 = 612.
Adding the per-conic share bound (p_H(m_H-2) ≤ 231) and pairwise conic intersections (≤ 3) still allows ~500 by
counting (P33 item D). Any improvement needs rigidity (degree-of-freedom counting), as P19/P33 said.

## Heuristic "conic 4-cycle model" (NOT proved): does counting close H3 if all big-class structure is conic 4-cycles?
Two-conic template (K1: 11 pairs → C(11,2) = 55 four-cycles; K2: 7 pairs → 21). Each class takes vertex-disjoint
4-cycles: ≤ 5 from K1, ≤ 3 from K2. Near-1-factorisations of K11 and K7: 7 classes of 8 cycles (32) and 4 of 5 (20):
EX = 7·32·20 + 4·20·8 = 5120; with D = 332 (template) L = 12092, with D = 351 L = 12491 (≤ 13481, margin ~1000).
If each 32-class is topped up with a 3-edge path on the 4 spare vertices (k = 35), EX = 6275 and L ≈ 13300-13500:
NO safe margin. So even under this structural model, H3 needs a rigidity bound on how many merges (each merge = one
equation on ~70 dof; P30 used 12 imposed mirror pairs for 30/30/22) can coexist. Not proved.

## Remaining gap
H3 at a, poor case, D ≥ 250: EX + 21·D ≤ 13481. Proved sufficient conditions now include EX ≤ 629 (false in poor case
as shown), 6N13 + 18N19 + 21D ≤ 13481 (true numerically, max 8730), 18N19 + 21D ≤ 9701 (max 8238), D ≤ 249.
Needed: (i) a rigidity bound on D (poor case, D ≤ 400 looks true; best 351), and (ii) a joint bound on big classes;
long cycles (length ≠ 4) in classes are not controlled by the poor hypothesis at all (P31 item 1: classes of 20 at
mcf 4), so (ii) must come from general-position rigidity, not from the conic cap.
