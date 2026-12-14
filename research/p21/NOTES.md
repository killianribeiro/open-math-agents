# Prover 21: Lean skeleton for H3 (reductions/...R1.H3.R3.H1.R1.H2.R1.H3.R2.H2.R2.lean, per-vertex budget)

STATUS: PARTIAL. H3 is not proved. File research/Erdos827.n_five_le.prover21_skeleton.lean (namespace OMA.Erdos827P21)
compiles with `lake env lean`: no sorry, no native_decide; axioms propext, Classical.choice, Quot.sound.
Geometric helpers (radius_unique, three_insert_impossible, tri_eq) are copied from the merged proof of H1.

## Definitions (all match the H3 statement verbatim; `change` closes the gap)
pc X B = H3's per-pair count; cls X a T = triples at a whose circumradius equals T's (m_a(T) = card);
EX X a = sum over T at a of (|cls T| - 12); S X a = sum over B at a of pc X B (= 2 D_a);
U X a = sum over B at a of (35 - pc X B) (free ends = 2 * sum_c P_c);
nbr X a T = sum over y in T\{a} of #(class-mates of T containing {a,y}).

## Theorems (X.card = 37, gp = InGeneralPosition, a ∈ X unless noted)
- pc_le_35_even: pc X B ≤ 35 ∧ Even (pc X B).
- S_add_U: S X a + U X a = 1260.  U_ge_36: 36 ≤ U X a.
- H3_at_iff: H3conclusion(a) ↔ 2 * EX X a ≤ 503 + 21 * U X a   (= sum_c k_c(k_c-12)^+ ≤ 251 + 21 sum_c P_c).
- S_eq_sum_nbr (no gp): S X a = sum over T at a of nbr X a T.  nbr_le_two (gp): nbr X a T ≤ 2.
- H3_at_iff_triples (no gp): H3conclusion(a) ↔ sum over T at a of (2*(|cls T|-12) + 21*nbr T) ≤ 26963.
- (1) cls_card_le_18 / cls_card_le_18_of_nbr (no gp): a class whose link is a matching has ≤ 18 triples.
- (1') four_cls_le_S (no gp): 4*|cls T| ≤ S X a + 72.  cls_nbr_ge: 4*|C| ≤ (sum over T in C of nbr T) + 72 (class-local).
- deg_le_two (gp): each y lies in ≤ 2 triples of a class.  cls_card_le_36 (gp): |cls T| ≤ 36.
- (3a) H3_at_of_matching (no gp): all pc at a are 0 ⇒ H3conclusion(a).
- (3b) H3_at_of_bad_excess_le (gp): with Harmless T := |cls T| ≤ 12 ∨ (class link is a matching),
  sum over non-harmless T at a of 2*(|cls T|-12) ≤ 503 ⇒ H3conclusion(a). Equivalently, the dense NON-matching classes satisfy
  sum k_c(k_c-12) ≤ 251. Examples: 1 bad class of ≤22, 2 bad classes of ≤18, or 3 of ≤16.
- **EX_le_S (gp): EX X a ≤ 3780 + 9 * S X a.** This is the Lagrangian bound k(k-12)^+ ≤ 6k + 9(4k-72)^+ on [0,36],
  summed over classes. The class partition is formalized through the fibres of T ↦ cls X a T (fiber_eq, cls_eq).
- **H3_at_of_S_le (gp): S X a ≤ 497 (i.e. D_a ≤ 248) ⇒ H3conclusion(a).** P20's exact LP gives 249; the gap is the multiplier choice.

## On the "≤ t classes of size > 18" variant
Not provable by counting for any t ≥ 0. Take 35 path classes of size 18 (EX = 3780, D = 595): this gives EX + 21D = 16275 > 13481,
and it fits every degree and parity constraint. Small path classes alone break the budget. The usable forms are (3b) and H3_at_of_S_le.

## Cleanest remaining gap
For poor-case X (H3 hypotheses) and a ∈ X with S X a ≥ 498 (D_a ≥ 249):
   2 * EX X a ≤ 503 + 21 * U X a     (equivalently sum_c [k_c(k_c-12)^+ - 21 P_c] ≤ 251),
where failure also needs EX X a ≥ (26963 - 21 S)/2 and, by (3b), dense non-matching classes with sum k(k-12) ≥ 252.
