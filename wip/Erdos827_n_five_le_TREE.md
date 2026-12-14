# Erdos827.erdos_827.variants.n_five_le — reduction tree (Prover A, 2026-12-14)

Closed = proofs/<id>.lean merged, or all hypotheses of a sub-reduction closed.

## R1 (H1, H2, H3): ONE open leaf
- R1.H1 PROVED, R1.H2 PROVED
- R1.H3: sub-reductions R1, R2, R3
  - R1.H3.R1: open leaves R1.H3.R1.H1, R1.H3.R1.H2.R1.H1, R1.H3.R1.H2.R1.H2 (3)
  - R1.H3.R2: open leaves R1.H3.R2.H1.R1.{H1,H2}, R1.H3.R2.H2.R1.{H1,H2} (4)
  - R1.H3.R3 (H1, H2): H2 PROVED; H1 -> R1 (H1 PROVED, H2 -> R1 (H1 PROVED, H2 PROVED, H3 -> R1 [2 open] | R2 (H1 PROVED, **H2 OPEN**)) | R2 [2 open])
  - => the best path has exactly one open leaf: **R1.H3.R3.H1.R1.H2.R1.H3.R2.H2** ("poor case")
## R2 (H1, H2): 4 open leaves
- R2.H1.R1.H1.R1.H4.R1.H3, R2.H1.R1.H2.R1.H4.R1.H4, R2.H2.R1.H1, R2.H2.R1.H2
## R3 (H1, H2): R3.H1 PROVED, R3.H2 OPEN — reported FALSE by earlier notes (xy=1 configuration), so R3 is dead.

## Assembled file
wip/Erdos827_n_five_le_R1_assembled.lean (about 9.4k lines, only imports the formal-conjectures 827 module and Mathlib) compiles with
`lake env lean` in about 56 s, with zero errors, and proves

  theorem OMA.Assembled827.n_five_le_of_open_leaf
    (L : OMA.R_Erdos827_erdos_827_variants_n_five_le_R1_H3_R3_H1_R1_H2_R1_H3_R2.H2) :
    type_of% @Erdos827.erdos_827.variants.n_five_le

with axioms [propext, Classical.choice, Quot.sound] (no sorryAx). It does not use Erdos827.n_le: it uses `show sInf _ ≤ 37; apply Nat.sInf_le` inline.
Proving L, and pasting it in as `OMA.solution := n_five_le_of_open_leaf <proof of L>`, closes the target.
