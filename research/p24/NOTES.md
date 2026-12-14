# Prover 24 (numerics / adversary) for the H3 leaf: per vertex a, L(a) = EX_a + 21*D_a <= 13481

STATUS: no violation found. Best general-position value is **L = 7178**, verified at 40 digits (EX 416, D 322, mcf 13, so
NOT poor case). Best poor-case-valid value is still P17's 6762. Everything else here is <= 3240. Numerical evidence only, no proofs.
Frame and conventions are the same as P17's (inverted frame, a = O, rho = distance of a chord from O, value() in ../p17/lib.py).
Run all scripts with OMP_NUM_THREADS=1 (BLAS oversubscription made everything 10x slower on the loaded box).

## Table of best values (max over vertices; "gp" means general position of all 37 points)
| construction | L | EX | D | big classes | gp margins (sin, Im cr) | poor (mcf<=12)? | file |
|---|---|---|---|---|---|---|---|
| P17 mid3409 + **disjoint 4-cycle merging** (merge24.py, then merge24b.py) | **7178** | 416 | 322 | 24,16,16 | 3.5e-5, 3.9e-6 (mp40) | no, mcf 13 | mb_cont_7.npy (+_mp40.txt) |
| same, first run | 7114 | 352 | 322 | 24,16 | 1.2e-5, 1.7e-6 (mp40) | no, mcf 13 | m_mid_1.npy (+_mp40.txt) |
| P17 D334 + merging | 7027 | 13 | 334 | 13 | 6e-6, 2e-6 | no (start already mcf 13) | (log m_334_2.log) |
| poor-checked merging of mid3409 (merge24p.py) | 6762 | 0 | 322 | - | - | yes, but **no merge kept mcf<=12** | mp_mid_5.log |
| two full 36-cycle classes (steps 1&3, 1&5, 1&7, 1&9, 1&13, 5&9) near the 36-gon | 3240 | 1728 | 72 | 36,36 | 1e-3, 6e-7 (mp40, ex_13_0) | yes, mcf 4 | ex_*.npy |
| P23's two-cycle sets (sl_36_111_*, sl_36_113_0) | 3240 | 1728 | 72 | 36,36 | 5e-5..6e-4, 6e-8..8e-7 | yes, mcf 4 | ../p23 |
| 3 full classes (1,3,5), (1,3,5,7) near the 36-gon | no solution (0 converged) | | | | | | explore.log |
| partial / arc retention near the 36-gon | gp-valid only when it reduces to <= 2 classes | | | | | | cont.log |
2x criterion: 13481/2 = 6740.5. Only the rectangular-conic D-heavy family (P10/P17) gets within 2x: 6762 (poor valid), 7014, 7178.
Nothing comes within 1.87x (7178/13481 = 0.53).

## Key structural observations
1. **Partial retention near the regular 36-gon (gap 1), at first order** (fo24.py, fo_partial.py). Retaining arcs (paths) of the
   step classes gives "free" equalities (rank < #equations) ONLY together with first-order-forced concyclic quadruples. Examples:
   arcs of length 4, 9, 18 in all 17 classes have 13, 88, 223 free equalities and 4845, 12650, 46376 forced quads. The implied
   structure is a sub-arc of the polygon that stays on its circle. Every set with 0 forced quads also has 0 free equalities
   (single classes, arcs in 2 classes, full class + arc of 18 in another), so it obeys the dof count: k-1 equations per k-edge path.
2. **Higher order (gap 2)** (cont24.py, explore24.py: finite steps t = 0.003..0.3 from the polygon, Newton-projected back onto the
   retention set). For every arc family the concyclic margin is **exactly 0** at finite distance, so the forced concyclicity is
   not a first-order artefact. Full classes {1,2}: always collapses back to the polygon (L 27540, not gp). {1,3,5} and
   {1,3,5,7}: no solution off the polygon. **Two odd-step classes {1,3}, {1,5}, {1,7}, {1,9}, {1,13}, {5,9}: gp solutions with
   L = 3240 exist** at distance about 0.01-0.1 from the polygon. Margins are small but real: ex_13_0 was checked at mp40, with
   classes equal to 1e-30 and min |Im cr|/|cr| 6.3e-7. So higher-order escape from the concyclic locus happens, but only for 2 classes.
3. **Two-36-cycle solutions are NOT rigid.** Both mine and P23's have Jacobian rank 67 for 70 equations, so nullity 5 = 3
   nontrivial dofs and 3 free equalities (rigid23.py; singular values ~1e-15). This is the same 5-dim family as the odd-step
   family at the polygon. Still, in third24.py **no third class could be added**: an arc of length 3 or more of any other step
   class could not be imposed in gp from ex_13_0 or ex_15_0, only single equal pairs. The slack-LM solver for 3 random cycles
   (slack3.py) did not converge. It also failed for m=2 in 1000 iterations, so it is weaker than P23's slack2.py and its
   negative is weak evidence. Dimension count: 3 cycles need 105 equations against 70 dofs.
4. **Exact symmetry about a is useless beyond C3.** For an isometry group fixing O: an orbit of a rotation of order m >= 4 is
   >= 4 points on a circle (concyclic). Order 2 gives y, -y collinear with O (so a, x, x' are collinear). A reflection with 2
   off-axis pairs gives an isosceles trapezoid (concyclic), and at most 1 point can lie on the axis. So the 36 points admit
   only C3 (P17: L 2142). Rotation-symmetric orbits of order 6/9/12 about a are therefore impossible exactly; near-symmetric
   configurations are just perturbations, governed by items 1-2.
5. **New: merging vertex-disjoint 4-cycle classes in the D-heavy sets** (merge24*.py). P17's mid3409 has 76 classes of size
   4 (all 4-cycles, D = 4 each) plus 18 of size 2. Its 246 equalities have rank 50: **nullity 22, i.e. 20 nontrivial dofs and
   196 free equalities.** EX ignores classes below 13, so L-greedy merging never merges 4+4. Merging disjoint 4-cycles (same
   circle about O) costs exactly 1 dof per merge; no merge was ever free. Reached: classes of size 24, 16, 16 with D kept at
   322, so L 6762 -> 7178. Merging stalls with 4 dofs left, because candidate merges then break gp. The ideal of two 36-classes
   (16 merges, L ~ 8490) was never reached.
   **Every merge in the poor-case-checked run (merge24p.py, about 100 candidates) pushed mcf to 13.** So in this family the
   extra EX is paid for by leaving the poor case.
6. Prover 20's LP needs D_a >= 250 and >= 5 classes of size >= 19 (for D <= 334). Our best is D 322 with ONE class >= 19 (24).
   The dof cost is about 3-4 merges per class of 16-20, against 20 dofs. Even in the most structured family, 5 classes of 19+
   on top of D ~ 320 would need about 20 merges, all of them in gp, plus staying in the poor case. Neither was achieved.

## Files
fo24.py (polygon Jacobians, degeneracy gradients), fo_partial.py (first-order table, output in this note's item 1),
cont24.py / cont.log, explore24.py / explore.log (finite continuation), cyc24.py / cyc.log (plain-Newton 2-3 classes from
generic starts: thousands converge, all degenerate), slack3.py, rigid23.py, third24.py, analyze24.py (P17 sets: rank and
class sizes), merge24.py / merge24b.py / merge24p.py (+ logs), verify24.py (mp 40-digit refinement of an INDEPENDENT subset
of the equalities. All remaining equalities then hold to 1e-30 automatically, which confirms the free equalities are genuine.
Also checks gp over all triples and quads), verify.log, verify2.log, *_mp40.txt (37-point coordinates, a = 0, 40 digits).
*_Y.npy are P17's sets in the inverted frame at their best vertex.
