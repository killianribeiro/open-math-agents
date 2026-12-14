# Prover 31: H3 at a vertex in the poor case; the "big class => small D" dichotomy

STATUS: PARTIAL / COUNTEREXAMPLE to the proposed dichotomy. H3 itself is not proved and not refuted.

## Exact poor-case hypothesis (leaf R2.H2 / R2.H3, copied as Poor in p19, ConicCap in p29)
For every rectangular conic A(x²-y²)+2Bxy+Dx+Ey+F = 0 (A ≠ 0 ∨ B ≠ 0) and every Z ⊆ X on it such that no two
distinct points of Z are symmetric about the conic's centre
((A²+B²)(p0+q0)+(AD+BE) ≠ 0 ∨ (A²+B²)(p1+q1)-(AE-BD) ≠ 0 for p ≠ q in Z), |Z| ≤ 12.
Numerically this is p10/t.py mcf(X) ≤ 12 (max over conics of #points - #symmetric pairs).
There is no "rainbow 5-set" condition in this leaf.

## 1. The strong link "class of >= 13 triples at a => >= 13 centre-free points on a rect conic" is FALSE
Without the D condition it fails badly: P28's grow3_K20_m3_s1 (three classes of 20, D = 57) has mcf = 4;
grow3_K20_m4_s2 (20,20,17,17) mcf = 4; P30's g_19_19_19_10_8 mcf = 4 (p28/tmcf.py).

## 2. The dichotomy "poor case + a class of >= 13 at a => D_a <= 249" is FALSE (40-digit verified)
Mechanism (now a Lean theorem, see below): if a, p, q lie on a rectangular conic H with centre h and p' = 2h - p,
then R(a,p,q) = R(a,p',q). So two symmetric pairs {p,p'}, {q,q'} of H give a parallelogram 4-cycle class
(p q, p' q, p q', p' q') at a. The poor-valid D322 set (P17 mid3409 = p26/Y_D322.npy) is built on this: conic K1
through a containing 11 symmetric pairs + a* = 2h-a (24 points, centre-free 12 = the poor limit), giving 55 four-cycle
classes (220 of D), plus K2 = H_{1,2} (7 pairs, 91 of D).
build31.py / multi31.py move the pairs ALONG K1 (partner kept antipodal; one real parameter per pair), which keeps
every K1 four-cycle and the poor structure, and solve for vertex-disjoint four-cycles to share ONE radius:
- p31_merge4.npy (pairs 3..11 moved, 3 equations): classes 16,4,4,..., **D = 322**, EX = 64, L = 6826,
  **mcf = 12 (poor)**. verify_merge4.log (P30's verify30.py, mp dps 50): class spread 3e-48, min rel gap between
  distinct radii 1.9e-5, GP min|sin| 1.2e-6, min concyclic 2.0e-6. Coordinates p31_merge4_mp40.txt (a = row 0).
  This is also the best poor-case L known (previous 6762).
- p31_c20.npy (all 11 pairs moved, 4 equations; K2 partly destroyed): classes **20**,4,4,..., **D = 297**, EX = 160,
  L = 6397, **mcf = 12**. verify_c20.log: spread 9e-48, gap 1.6e-5, GP 1.2e-6 / 2.1e-6. p31_c20_mp40.txt.
  So in the poor case B19 = 1 with D >= 250 is attainable; G = 18 N19 + 21 D = 6597 (threshold 9701).
- mcf re-checked on the 40-digit coordinates (mcf_mp.py): 12 for both.
Why P26/P28 never kept mcf <= 12: in Y_D322 the conic K1 is already at the cap (24 points, 12 pairs incl. (a, a*));
Gauss-Newton moves in the full 72-dim space push some point onto K1 or off a pair. Moving along K1 avoids that.
- A second simultaneous 16-class (two16) degenerated (gp = 0); not pursued.

## Lean: research/Erdos827.n_five_le.prover31_reflect.lean (namespace OMA.Erdos827P31.Kap)
Verbatim copy of P28's Kap infrastructure (dist_sq_coord ... same_radius_iff), plus:
- refl_core: polynomial identity (centre at the origin, s = -p): a, p, q on one rect conic A(x²-y²)+2Bxy = c
  (A ≠ 0 ∨ B ≠ 0) => cr(a,p,q)²·N(a,s,q) = cr(a,s,q)²·N(a,p,q). (Δ := 2x2 determinant = 0, G = -2|a-q|²·Δ·M.)
- refl_cross: same in the poor-case conic format (standard coefficients, symmetry written exactly as in Poor).
- **kap_reflect**: a, p, q on the conic, p' symmetric to p about its centre, both triangles non-degenerate
  => kap a p q = kap a p' q.
- **same_radius_reflect**: => ∃ r, {a,p,q} and {a,p',q} lie on circles of radius r (converse of P11 mirror_rect_conic).
- **kap_four_cycle**: two symmetric pairs {p,p'}, {q,q'} on one rect conic through a => kap(a,p,q) = kap(a,p',q)
  = kap(a,q',p) = kap(a,q',p') (parallelogram 4-cycle in one radius class).
Compile: lake env lean from .oma/formal-conjectures, exit 0, ~3 min (compile.log). No sorry, no native_decide;
all five: [propext, Classical.choice, Quot.sound].

## Remaining gap
H3 at a with D_a >= 250 (poor case): 18 N19 + 21 D <= 9701 (P28). The dichotomy route is dead. What is left:
(i) bound D_a in the poor case (e.g. D <= 400, which with B19 <= 2 closes H3) — in every known poor configuration
D comes from the reflection mechanism, D = Σ_H p_H (m_H - 2) over rect conics H through a (p19), each conic
contributing at most 11·21 = 231 under the cap; a proof needs to bound the overlap of several rich conics through a
(they pairwise share <= 3 further points); (ii) bound B19 (or N19) jointly with D.
