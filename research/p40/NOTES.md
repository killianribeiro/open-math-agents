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
