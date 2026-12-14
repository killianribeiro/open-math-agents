# Prover 28: cap on long radius classes at one vertex (H3 at a, regime D_a >= 250)

STATUS: PARTIAL. The proposed geometric caps (A) "<= 2 classes with >= 19 triples" and (B) "<= 1 such class" are
FALSE in general position even with D_a >= 250 (40-digit verified counterexample below). That counterexample is NOT in
the poor case (mcf = 13). Proved in Lean: a clean joint reduction, H3 at a <== 18*N19 + 21*D_a <= 9701, and the
centre-free class invariant / inverted tangent-line model.

## Lean: research/Erdos827.n_five_le.prover28_bigcap.lean (namespace OMA.Erdos827P28)
Verbatim copy of P26's file (P21 skeleton + EX_dl_bound + H3_at_of_S_le_498), namespace renamed, plus new material.
Compiles with lake env lean (from /workspace/open-math-agents/.oma/formal-conjectures, using /home/box/.elan/bin/lake),
log p28/compile.log. No sorry, no native_decide. Every theorem: [propext, Classical.choice, Quot.sound].
Hypotheses as P26: X.card = 37, InGeneralPosition, a in X (no poor-case hypothesis is used).
- big19 X a = triples at a whose class has >= 19 triples; N19 = its card; B19 = number of such classes.
- **EX_le_N19: EX X a <= 3780 + 18 * N19 X a.** (per triple, k-12 <= 6 + 18*[k>=19] since k <= 36; sum over <= 630 triples)
- **N19_le_36_B19: N19 X a <= 36 * B19 X a.** (fibres = classes, each <= 36)
- **H3_at_of_N19: 36*N19 + 21*S <= 19403 -> H3 conclusion at a** (verbatim H3 statement). In D terms: 18*N19 + 21*D <= 9701.
- **H3_at_of_B19: 1296*B19 + 21*S <= 19403 -> H3 conclusion.** In D terms: 648*B19 + 21*D <= 9701.
  These thresholds are EXACTLY the integer-DP optimum (p28/lp_cap2.py, P26's DP, binary search):
  B19 <= 2 & D <= 400; B19 <= 3 & D <= 369; B19 <= 4 & D <= 338; B19 <= 5 & D <= 307 -- each closes H3, and each is
  sharp for counting (D+1 fails). So this simple linear bound loses nothing against the DP.
- Section Kap (geometry infrastructure, coordinates):
  - Kap.radius_key / Kap.radius_identity: any circle of radius r through a,x,y has r^2 * 4 cr^2 = |a-y|^2 |x-y|^2 |a-x|^2.
  - Kap.circum_exists (copy of P11's), Kap.Nprod_pos.
  - **Kap.same_radius_iff**: for non-degenerate a x y and a x' y':
    (exists r, both on circles of radius r) <-> kap a x y = kap a x' y', with kap = cr^2 / N = 1/(4R^2).
    So radius classes at a are the level sets of an explicit rational function (centre-free).
  - **Kap.kap_inverted**: with u' = u/|u|^2 (a at origin), kap = cross(u',v')^2 / |u'-v'|^2 = dist(0, line u'v')^2.
    I.e. the class of radius R at a = chords of the inverted 36-set tangent to the circle of radius 1/(2R) about a;
    x has 2 partners in one class iff lines x'y', x'z' are mirror images in line Ox'. (This is the model all numerics use.)
  - Kap.kap_eq_coords: kap in coordinates relative to a.

## Remaining gap (cleanest form)
For a in X with D_a >= 250 (poor case if needed):   **18 * N19_a + 21 * D_a <= 9701**   (equivalently 6 N19 + 7 D <= 3233).
Sufficient: B19 <= 5 & D <= 307, B19 <= 4 & D <= 338, B19 <= 3 & D <= 369, or B19 <= 2 & D <= 400.
D_a <= 400 is NOT proved (trivial bound: pc <= 34 per pair gives D <= 612). Max D ever found numerically: 334.

## Numerics (inverted frame, P17 lib; venv /workspace/p15-venv; OMP_NUM_THREADS=1)
1. Unconditional (A)/(B) are trivially false: grow3.py (one equation per step, Gauss-Newton) from random points gives
   THREE path classes of 20 (D = 57, L = 1677, gp margins 2.8e-4 / 7.4e-6, grow3_K20_m3_s1.npy) and FOUR classes
   20,20,17,17 (D = 70, grow3_K20_m4_s2.npy). Dof count: a path class of k edges costs k-1 equations of 70.
   So any cap on long classes must use D (or the poor hypothesis), not general position alone.
2. **Conditional (A) "D_a >= 250 => <= 2 classes >= 19" is FALSE in general position**: third.py from P24's
   mb_cont_7 (24,16,16 at D=322), dropping 50 random small-class constraints and merging single edges into the 16-classes:
   third_s7_d50.npy = classes **24, 19, 19 at D = 299**, L = 6833, EX = 554. Verified with P24's verify24.py at 40 digits
   (verify_s7_d50.log; coordinates third_s7_d50_mp40.txt, a = 0): classes equal to 1e-30 in the ORIGINAL frame
   (circumradii), min rel. gap between distinct classes 2.3e-5, gp min |sin| 2.9e-5, min |Im cr|/|cr| 9.4e-8.
   Reproduced by 7 runs (seeds 7, 101; D = 298-299). BUT mcf = 13 (P10 t.mcf, p17/poorcheck.py): not poor case.
   H3 holds there with lots of room: 18*62 + 21*299 = 7395 <= 9701 (H3_at_of_N19 applies).
   Structure: the 24-class is 6 vertex-disjoint 4-cycles (merged by P24); the 19-classes are 3 resp. 4 paths
   (22 resp. 23 vertices). So the long classes are NOT Hamiltonian/long chains; P25's parallel-chord relations
   (consecutive chords of one chain) give no handle on such fragmented classes.
3. Fourth class >= 19 at D >= 250: not reached (grow4.sh/thirdN.py from the 24,19,19 set: 4th class stalls at 5-7).
4. Poor case: poorN.py (accept only if mcf <= 12) from P17's poor-valid D322 set (mid3409): in 4 runs (seeds 1, drop 0/20,
   singles only or class merges) NO merge into any class was ever accepted -- every extra equality pushed mcf to 13
   (agrees with P24 item 5). poor2.sh: 10 more runs (seeds 11-15) single-edge growth from BOTH poor-valid D>=250 sets
   (mid3409 D322, cs3450 D303 = Y_cs3450.npy): again 0 accepted merges. Also P26's grow13 sets (classes 13 / 16+13 at
   D322) and P17's D334 set all have mcf = 13 (tmcf.py). So in the poor case, NO vertex with D >= 250 and any class > 4
   is known; P26's refutation of "class >= 13 => D <= 249" (claim 3 in p26/NOTES.md) only holds OUTSIDE the poor case.
   That dichotomy (with H3_at_of_S_le_498 and EX = 0 when all classes <= 12) would close H3 in the poor case and
   remains a live target there.
5. Best values of the new gap quantity G = 18*N19 + 21*D at D >= 250: 7395 (this set), P24's 7178-set 7194, D334 set 7014.
   Threshold 9701; best is 76% of it. gmax.sh (grow the top 3 classes towards 36, D >= 250, drops 0/30/50, 57 runs):
   no merge accepted beyond 24,19,19.

## Files
three19.py (naive, does not converge), grow3.py, third.py / thirdN.py / poorN.py / gmax.py (growers), sweep.sh, cont.sh,
grow4.sh, poor.sh, gmax.sh, lp_cap.py / lp_cap2.py (+logs: DP thresholds), tmcf.py, verify_s7_d50.log, *.log, *.npy.
