# Prover 39: geometry of disjoint 4-cycles in one radius class (leaf H3, poor case)
Base c3ee8599d60, branch p39 (sparse worktree). Status: PARTIAL / mostly NEGATIVE. No bound on q per class or on E
was obtained; the natural geometric obstructions are shown false or vacuous. New Lean (closed-form radii on a
rectangular hyperbola, partner law, free merges at a vertex) is sorry-free.

## Lean: research/Erdos827.n_five_le.prover39_hypmerge.lean (namespace OMA.Erdos827P39, standalone, import Mathlib)
Compiled from .oma/formal-conjectures with lake env lean: exit 0, no errors (p39/compile.log). All 7 theorems:
axioms [propext, Classical.choice, Quot.sound]. No sorry, no native_decide.
Normal form: rectangular hyperbola uv = 1, P(t) = (t, 1/t) (every rectangular conic is similar to it).
hypR t1 t2 t3 := (1+t1²t2²)(1+t1²t3²)(1+t2²t3²);  mergeG A T S := (1+AT)(1+AS)(1+TS)/(TS).
- hyp_centre_dist: centre o = ((Σt + 1/(t1t2t3))/2, (Σ1/t + t1t2t3)/2) has 4|o−P(ti)|²(t1t2t3)² = hypR, i = 1,2,3.
- hyp_fourth_point: o is equidistant from P(1/(t1t2t3)) (the 4th point of the circle on the hyperbola).
- hyp_circumradius: ANY (ox,oy) with |o−P(ti)|² = ρ for three distinct nonzero ti gives 4ρ(t1t2t3)² = hypR.
- hypR_eq_mergeG: t0²·hypR(t0,t,s)/(t0 t s)² = mergeG(t0², t², s²). So with a = P(t0), A = t0², the 4-cycle on the
  centre-symmetric pairs {±t},{±s} has radius ρ with 4Aρ = mergeG(A, T, S), T = t², S = s².
- partner_product: A ≥ 0, T > 0, S ≠ S' nonzero, mergeG A T S = mergeG A T S' ⇒ A·T·S·S' = 1 (Vieta).
- same_radius_partner: same ρ for {P(t0),P(t),P(s)} and {P(t0),P(t),P(s')}, s² ≠ s'² ⇒ (t0 t s s')² = 1, i.e. s' = ±1/(t0ts):
  the 4th concyclic point (forbidden by GP) or its centre-mirror (the 4-cycle partner). So for a fixed radius, a
  pair on a conic K has at most one partner pair on K at that radius (re-proves deg ≤ 2 on K, explicitly).
- mergeG_vertex_symm: mergeG 1 (1/T) (1/S) = mergeG 1 T S. If a is a VERTEX of K (A = 1), the cycles (T,S) and
  (1/T,1/S) ALWAYS have the same radius: a merge for free (K's mirror symmetry through a).

## Merge equation (the answer to "what do 4-cycles in one class share")
All 4-cycles of class r from conic K (centre c) are quadrilaterals inscribed in |o| = r with the SAME vertex sum 2c.
In K's normal form the class's K-cycles are a matching {(Ti,Si)} on the pairs of K with mergeG(A,Ti,Si) = 4Aρ·(scale).
A second K-cycle in the class costs exactly one equation mergeG(A,T1,S1) = mergeG(A,T2,S2) in the free pair
parameters Ti; cross-conic merges are the same equation with two different (A, scale). Nothing else is shared.

## Numerics (p39/*.py, logs; 40-digit files from p30)
- hyp39.py: the closed-form radius law matches circR to 1e-13 on every cycle of both conics of poor_3big_30_30_22
  (K1: 11 pairs, A = 0.628; K2: 7 pairs used, A = 0.0185). Classes 160/175 (k = 30) hold 4+3 and 5+2 cycles; their
  (T,S) values satisfy no relation beyond the single merge equation (e.g. TS products all different).
- sum39.log: in all 5 poor records, cycles in each big class come from the 2 conics only, ≤ ⌊p_K/2⌋ per conic
  (e.g. (30, q 7, 4+3), (30, 7, 5+2), (28, 6, 4+2), (26, 6, 2+4)).
- geo39.py: diagonal points o1+o3, o2+o4 of the inscribed quadrilaterals: 0 of 120 lie in X (4 configs).
- gp39.py: 45-digit smallest concyclic determinants 4.3e-9 (poor_3big), 1.0e-7 (poor_30_28): GP holds.
- sum39.py C3 demo: a random C3-symmetric set about a (12 orbits) is in GP (min concyclic det 1e-5) and has ALL
  210 classes of size exactly 3, at zero cost.

## False / vacuous claims (explicit)
1. FALSE: "two disjoint 4-cycles in one class force 4 concyclic points or a forbidden conic". poor_3big_30_30_22 has
   classes with 7 disjoint 4-cycles (two conics) and is in GP at 40 digits; the only condition is the merge equation.
2. FALSE: "the diagonal sums o1+o3, o2+o4 of a class quadrilateral lie in X" (0/120).
3. No bound on #disjoint inscribed quadrilaterals on one circle with sums in X follows from GP: for a circle and a
   centre c the quadrilaterals with vertex sum 2c form a 2-parameter family; side sums are unconstrained.
4. FALSE in general: "merges are independent equations" (P36 rank law). Symmetries fixing a give free merges:
   a mirror line through a (factor 2; on K this is mergeG_vertex_symm) or a rotation by 120° about a (factor 3; GP
   allows it, see C3 demo). GP excludes rotation by 180° (a, x, 2a−x collinear) and orders ≥ 4 (4 points on a circle
   centred at a); D3 needs orbits of size 6 on one circle, so it is only possible for ≤ 6 axis points. Any rigidity
   proof must work modulo these symmetries. Heuristic rank budget with symmetry (quotient dof 35 resp. 22, each
   condition worth 2 resp. 3 incidences/merges): max 108E + 21D ≈ 9415 (mirror) resp. 8870 (C3), below 13481, so
   the symmetric families do not threaten H3 heuristically, but they break any "one merge = one equation" proof.
5. Per-class bound actually available: q_class ≤ Σ_K ⌊p_K/2⌋ over 4-cycle conics K through a, with p_K ≤ 11
   (vertex-disjointness + every 4-cycle lies on one conic). Useless without a bound on the number of conics carrying
   cycles: conics with p = 2 are any x + x' = y + y' with the 5-point rectangular condition; no bound found.

## Remaining gap (unchanged)
At a, poor case, D ≥ 250: 108·E + 21·D ≤ 13481 (Lean: 54·E4 + 21·S ≤ 26963 ⇒ H3 via P37 H3_at_of_E4).
Known max LHS 9138. Bounding E is a repeated-circumradius (coincidence) count; it needs a rigidity statement
modulo the mirror/C3 symmetries above, not a local geometric obstruction.

## Files
cyc39.py, geo39.py, gp39.py, hyp39.py, sum39.py (+ sum39.log), compile.log.
