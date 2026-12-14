# Prover 36: H3 at a in the poor case via cycle structure (leaf H3, poor case, D ≥ 250)

STATUS: PARTIAL. H3 (EX + 21·D ≤ 13481) is NOT closed. The proposed route "EX ≤ f(#4-cycles, D)" cannot work as
stated (item 2): EX is driven by the number of MERGES of components into one class, and none of the proved lemmas
limit merges. Numerics show merges are independent equations and the rank budget (70) is what limits them
(item 3), so a proof needs rigidity. New Lean: centre identities for cycles of any length, a per-class arithmetic
bound, and a "rank budget ⇒ H3" reduction. All sorry-free, no native_decide.

## Lean: research/Erdos827.n_five_le.prover36_cycles.lean
Lines 1-1322: verbatim copy of prover 34's file with namespace OMA.Erdos827P34 renamed to OMA.Erdos827P36.
Compiled with lake env lean from .oma/formal-conjectures: exit 0, 26 s (p36/compile.log, only linter warnings).
#print axioms: [propext, Classical.choice, Quot.sound] for all (class_excess_le_108: [propext, Quot.sound]).
New (appended):
- Br.alt_sum_of_steps: if o_i + o_{i+1} = a + x_{i+1} for all i < n, then
  Σ_{i<n} (-1)^i • (x_{i+1} - a) = (o_0 - a) - (-1)^n • (o_n - a).
- Br.class_cycle_steps: a cycle of a radius-r class at a (x_n = x_0, o_n = o_0, o_i the centre of the radius-r circle
  through a, x_i, x_{i+1}, consecutive centres distinct, a ≠ x_{i+1}) satisfies o_i + o_{i+1} = a + x_{i+1} (centres_add).
- **Br.even_cycle_alt_sum**: an even cycle of a radius class at a has Σ_{i<n} (-1)^i (x_{i+1} - a) = 0
  (n = 4 is P34's parallelogram law; a 6-cycle needs x1 - x2 + x3 - x4 + x5 - x6 = 0, and so on).
- **Br.odd_cycle_centre**: in an odd cycle, 2(o_0 - a) = Σ_{i<n} (-1)^i (x_{i+1} - a), so the vertices fix the centres.
- **class_excess_le_108**: q e : ℕ, 4q + e ≤ 36, q + e ≥ 1 ⇒ (4q+e)(4q+e-12) + 108 ≤ 108(q+e).
  Meaning: a class with q four-cycle components and e further edges has k(k-12)^+ ≤ 108·E_c, where
  E_c = (#components - 1) + #(degree-2 vertices outside 4-cycles) ≥ q + e - 1. Tight at 9 disjoint 4-cycles (k = 36).
- **H3_at_of_rank_budget**: EX ≤ 108·E, E + c ≤ 90, S ≤ 14·c (D ≤ 7c) ⇒ H3 conclusion at a (verbatim statement).

## Useful reformulation (pen and paper from S + U = 1260 and H3_at_iff)
D = Σ_c t_c (t_c = degree-2 vertices of class c), P := total number of path components = 630 - D, and
H3 ⇔ EX ≤ 251 + 21·P. Cycles give no free ends, so the danger is classes that are unions of cycles.
Centre picture: in class r (a = 0), every vertex x of degree 2 is o + o' with o, o' centres on the circle |o| = r;
each centre is used by at most one class edge (GP). So a class is the line graph of a max-degree-2 "centre graph".
Any L centres on the circle give an L-cycle; cycles cost L-1 conditions, like paths. GP alone does not limit them.

## 1. Numerics: class census (p36/census36.py, p36/table36.py; 40-digit coordinate files)
| config | D | EX | L | Q4 (4-cycles) | merges in classes ≥13 | E_big | 108E | c = rank(incidence eqs) | rank(all) | E + c | D/c |
| poor_3big_30_30_22 | 322 | 1300 | 8062 | 76 | 19 | 22 | 2376 | 51 | 70 | 73 | 6.31 |
| poor_30_28 | 322 | 988 | 7750 | 76 | 14 | 17 | 1836 | 50 | 64 | 67 | 6.44 |
| poor_26_20_20 | 322 | 684 | 7446 | 76 | 16 | 21 | 2268 | 50 | 66 | 71 | 6.44 |
| poor_3big_22_22_20 | 322 | 600 | 7362 | 76 | 15 | 19 | 2052 | 51 | 66 | 70 | 6.31 |
| poor_24_D322 | 320* | 288 | 7008 | 75 | 6 | 8 | 864 | 50 | 58 | 58 | 6.4 |
| p31_c20 | 297 | 160 | 6397 | 70 | 4 | 4 | 432 | 49 | 53 | 53 | 6.06 |
| p31_merge4 | 322 | 64 | 6826 | 76 | 3 | 3 | 324 | 52 | 55 | 55 | 6.19 |
| rec33_D351 | 351 | 0 | 7371 | 83 | 0 | 0 | 0 | 70 | 70 | 70 | 5.01 |
| rec33_D349 | 349 | 0 | 7329 | 83 | 0 | 0 | 0 | 68 | 68 | 68 | 5.13 |
(*class tolerance 1e-12 drops one incidence; P30 reports 322.) Rank = numerical Jacobian of all equal-radius equations
at a in the 74 coordinates (max 70 after the 4 similarity directions), cut at 1e-9 relative.
- In every poor configuration, big-class components are only 4-cycles and 2-edge paths (one 3-edge path in poor_24).
  No cycles of length other than 4, and no long paths. EX ≤ 108·E_big holds everywhere (1300 ≤ 2376).
- Q4 ≈ D/4. Every 4-cycle gives 4 degree-2 incidences, so Q4 ≤ D/4 ≤ 153 always. Q4 = 76 (55 on K1 + 21 on K2) at D 322,
  83 at D 351.
- **Rank law (empirical)**: the rank gain from the merge equations equals the number of merges M EXACTLY in all 7
  merged configs, so merges are independent equations. rank(D-incidences) ≈ 50 at D 322 (D/c ≈ 6.4).
  poor_3big_30_30_22 has rank 70: it is infinitesimally rigid modulo similarity (19 merges = all remaining dof).
  rec33_D351 is also rank 70, with all 19 template dof spent on extra incidences. So in the template family
  E_big + c ≤ ~73 and D/c ≤ 6.44.
- Extra-merge test (p36/merge36.py, continuation on the radius gap): one more merge into the biggest class, with all
  existing equalities kept, did NOT converge from poor_3big (rigid, as predicted) but ALSO not from poor_24_D322
  (12 free dof). So this test is INCONCLUSIVE; the naive continuation is not a valid probe.

## 2. Why "EX ≤ f(#4-cycles, D)" cannot close H3 (obstruction, explicit)
- In the template (K1: 11 pairs, K2 = H_{q1q2}: 8 pairs, D 332, Q4 = 83), all 4-cycles are FREE: they come with the conics
  (kap_four_cycle). Each class can hold vertex-disjoint 4-cycles: up to 4 from K1 (avoiding the two K1-pairs through
  q1, q2) plus 4 from K2 (a perfect matching of K8), so 32 vertices. Pure counting allows 7 classes of 8 cycles
  (7 one-factors of K8 × 7 colour classes of K9) = 7·640 = 4480, plus ≈ 960 from the remaining 27 K1 edges. That gives
  EX ≈ 5440 and L ≈ 12412. Topping up with the 19 extra incidences (2-paths, as in D 351) gives L ≈ 13.5k > 13481.
  This matches P34's heuristic: the counting model has NO margin. Over larger D (Q4 up to 153) counting allows far more.
- None of the proved constraints (p_H ≤ 11, p_H(m_H-2) ≤ 231, overlaps ≤ 3, pairing exclusivity, 4-cycle ⇔
  conic pairs, max degree 2) limits how many components share one radius. Each merge is one equation, so only
  rigidity can limit merges. FALSE CLAIM: "the number of 4-cycles bounds EX". EX depends on merges, not on Q4
  (rec33_D351 has the most 4-cycles, 83, and EX = 0).
- Long cycles and paths are not limited by the poor hypothesis or GP (P28/P30: 19-edge path classes in GP). Every
  long component costs one condition per degree-2 vertex, the same as merges. This is why E_c counts them too.

## 3. Rank-law heuristic for H3 (not proved)
If (i) EX ≤ 108·E (proved per class, class_excess_le_108), (ii) E + c ≤ 70 + small (independence of merges and
long-component incidences from the conic structure), and (iii) c ≥ D/7.5 (a conic with p pairs and m points costs
about m - 3 + p conditions for p(m-2) incidences, ratio ≤ 7.45 under the poor cap), then
L ≤ 21D + 108(70 - D/7.5) ≈ 7560 + 6.6 D ≤ 11600 for D ≤ 612. H3_at_of_rank_budget is this, formally, with slack
(E + c ≤ 90, D ≤ 7c). Template prediction: with 19 spare dof at D 332, the best use is two classes of 34
(8 cycles + one 2-path, 8 merges each) + a class of 16: EX ≈ 1560, L ≈ 8530 (P30's 8062 used the same 19 merges).

## Remaining gap
H3 at a, poor case, D ≥ 250 still needs either (a) a rigorous independence/rank statement: merges plus non-conic
incidences ≤ 70 - c(D) with c(D) ≥ D/7 (then H3_at_of_rank_budget + class_excess_le_108 + a formal component count
give H3), or (b) a D ≤ 400 bound plus N19 control (P28). Also missing in Lean: the link EX ≤ 108·E for actual
classes (needs path/cycle components of class graphs; only the arithmetic core is formal).

## Files
census36.py (component census), rig36.py / rig36b.py (Jacobian ranks), table36.py + table36.log, merge36.py
(extra-merge continuation, inconclusive) + merge_*.log, append36.lean.txt (the appended Lean text), compile.log.
