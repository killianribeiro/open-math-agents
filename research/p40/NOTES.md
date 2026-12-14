# Prover 40 (leaf H3, poor case): formal 4·Q4 ≤ D, E ≤ 5 ⇒ H3
Base 7581c764a15, branch p40 (sparse worktree). Status: PARTIAL, H3 NOT closed.

## Lean: research/Erdos827.n_five_le.prover40_q4.lean (namespace OMA.Erdos827P40)
Lines 1-1628: verbatim copy of prover37_link.lean with namespace P37 → P40 (sed). Appended: p40/append40.lean.txt.
Compiled from .oma/formal-conjectures with lake env lean: exit 0 (p40/compile.log). All new theorems:
axioms [propext, Classical.choice, Quot.sound]. No sorry, no native_decide.
- cyc4_nbr_ge_two: T ∈ cls X a T0, Cyc4 (cls X a T0) a T ⇒ 2 ≤ nbr X a T (no GP needed).
- two_F4_le_nbr_sum: 2·F4 (cls X a T0) a ≤ Σ_{T ∈ cls X a T0} nbr X a T.
- **two_F4_sum_le_S**: 2·Σ_{C ∈ classes X a} F4 C a ≤ S X a. I.e. 4·Q4 ≤ D (P36's "Q4 ≤ D/4", now formal).
- **H3_at_of_E4_le_23**: E4 X a ≤ 23 (E ≤ 5) ⇒ verbatim H3 at a, no hypothesis on D (via S ≤ 1224).
- H3_at_of_table: S ≤ 498 ∨ (S ≤ 702 ∧ E4 ≤ 224) ∨ (S ≤ 800 ∧ E4 ≤ 188) ∨ (S ≤ 1000 ∧ E4 ≤ 108) ∨ E4 ≤ 23 ⇒ H3.

## Counting is tight even with the new per-class constraint s_c ≥ 2·F4_c (explicit relaxation profiles)
Per class (k, s = Σ nbr, F = F4): k ≤ 36, F ≤ k, 4k − 72 ≤ s ≤ 2k, and now s ≥ 2F (cyc4_nbr_ge_two); globally Σk = 630,
Σs = S ≤ 1224. These do NOT improve the P37 threshold 54·E4 + 21·S ≤ 26963:
- D = 612 (S = 1224): one class of 9 disjoint 4-cycles (k = 36, F = 36, s = 72, E4c = 32, EX = 864) + small classes
  (k ≤ 12) on the other 594 triples with s summing to 1152. LHS = 2·864 + 21·1224 = 27432 > 26963 with E = 8.
  So pure counting cannot push "E ≤ 5 ⇒ H3" beyond E ≤ 7 at D = 612.
- D = 400 (S = 800): six 9-cycle classes (E4 = 192, E = 48) violate: 2·5184 + 16800 = 27168 > 26963; P37 allows E ≤ 47.
The ratio EX_c / E4c = 27 is attained exactly by the 9-disjoint-4-cycle class (k = 36), so any improvement needs a
geometric statement such as "no class has 9 disjoint 4-cycles" (q_class ≤ 8 gives ratio ≤ 22.9, i.e. E ≤ 6 at
D = 612, still weak) or a bound on how many classes have ≥ 7 four-cycles. Neither was proved.

## Structural remark (pen and paper, not formalised)
A 4-cycle at a on pairs {x,x'}, {y,y'} with common midpoint c lies on the rectangular conic centred at c through a, x
(centred form A(u²−v²) + 2Buv + F = 0: two linear conditions on (A:B:F)), so for each midpoint c there is at most one
conic K_c (unless a, x, x' degenerate), and Q4 = Σ_c C(p_c, 2), p_c = #pairs with midpoint c on K_c (p_c ≤ 11 under the
poor cap). With two_F4_sum_le_S: Σ_c 4·C(p_c, 2) ≤ D.

## False shortcuts: none new beyond those listed in the brief; the "per-class constraints improve counting" idea is
shown not to work (profiles above).


## Round 2 (P40b/P40c)
### research/Erdos827.n_five_le.prover40_conicuniq.lean (namespace OMA.Erdos827P40b, standalone, import Mathlib)
exit 0 (p40/compile_conicuniq.log), axioms [propext, Classical.choice, Quot.sound], no sorry.
- centre_linear_part: A ≠ 0 ∨ B ≠ 0 and the P37 centre equations (A²+B²)s0 + (AD+BE) = 0, (A²+B²)s1 − (AE−BD) = 0
  ⇒ D = −(A s0 + B s1), E = A s1 − B s0 (centre s/2 fixes the linear part).
- **rect_conic_unique**: two rectangular conics (P37 cyc4_parallelogram_conic format) with the same centre s/2, both
  through a and x, with x ≠ a and a ≠ s − x, are proportional (∃ t, A' = tA, B' = tB, D' = tD, E' = tE, F' = tF).
  So for each midpoint c there is at most one rectangular conic K_c through a centred at c (given any point x ≠ a, 2c−a
  on it). Every 4-cycle of every class with pair-midpoint c lies on this one K_c; hence Q4 = Σ_c C(p_c, 2).
### appended to prover40_q4.lean (namespace OMA.Erdos827P40), exit 0, axioms clean, no sorry
- class_excess_q8 / EX_le_E4_q8: if every class with ≥ 13 triples has F4 ≤ 32 (≤ 8 four-cycles) then 7·EX ≤ 160·E4.
- H3_at_of_q8: + 320·E4 + 147·S ≤ 188741 ⇒ H3. H3_at_of_q8_E4_le_27: q ≤ 8 and E ≤ 6 ⇒ H3 (any D).
- class_excess_q7 / EX_le_E4_q7: F4 ≤ 28 per big class ⇒ 3·EX ≤ 56·E4.
- H3_at_of_q7: + 112·E4 + 63·S ≤ 80889 ⇒ H3. H3_at_of_q7_E4_le_33: q ≤ 7 and E ≤ 8 ⇒ H3 (any D).
Ratio table (max k(k−12)/E4c under q ≤ Q): Q=9: 27 (k=36); Q=8: 160/7 (k=32); Q=7: 56/3 (k=28); Q=6: 72/5; Q=5: 54/5.
E-threshold at D = 612 / 500 / 400 / 351: Q=9: 5/27/47/56; Q=8: 6/32/55/66; Q=7: 8/39/68/81; Q=6: 10/51/88/106.

### Status of (a)/(b)
- (a) "a class cannot contain ≥ 7 disjoint 4-cycles" is FALSE: P39 (p39/NOTES.md, sum39.log) has classes of size 30
  in poor_3big_30_30_22 with 7 disjoint 4-cycles (4 from K1 + 3 from K2, and 5 + 2), in GP at 40 digits.
  So the strongest per-class statement still possible is q ≤ 8 (excluding q = 9, which needs all 36 points of X\{a}
  covered by 9 inscribed quadrilaterals of one circle). NOT proved: with rect_conic_unique the 9 cycles come from
  conics K_c with ≤ ⌊p_c/2⌋ cycles each (p_c ≤ 11), i.e. from ≥ 2 midpoints; no contradiction found in the time.
- (b) bounding the number of classes with ≥ 7 four-cycles: not achieved.
- Even q ≤ 8 only gives E ≤ 6 at D = 612 (vs 5); the gap remains a rigidity statement on merges.

