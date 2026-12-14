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

