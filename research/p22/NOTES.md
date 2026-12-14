# Prover 22: attack on R1.H2 (Def' >= 13321, i.e. #RectPairs <= 4661)

STATUS: PARTIAL. R1.H2 is not proved and no counterexample was found. One new sorry-free Lean file (the per-4-set fibre of RectPairs) and an exact structural description of what Def' counts.

## What Def' counts (exact)
Def' = sum_B (34 - pairCount B) = 22644 - Sord, and Sord = 2 * sum_Q e(Q) over 4-sets Q, where e(Q) = number of unordered pairs of triangles of Q with equal circumradius. (Two distinct triples sharing an edge B span the 4-set Q = T ∪ U; every pair of triples of Q shares exactly one edge.) So R1.H2 <=> sum_Q e(Q) <= 4661. Prover 11 proved Sord <= 2 #RectPairs, so #RectPairs <= 4661 suffices.
- Per edge B = {b,c}: with phi_B(x) = oriented angle bxc mod pi, x and y are a mirror pair iff phi(x) + phi(y) = 0 mod pi. Inverting at b, this means the lines c'x' and c' sigma(x') coincide, where sigma is reflection in line bc. So c2(B) = 17 - Def'(B)/2 counts shared directions between two 35-point sets. It is generically 0, which is why every random set has Def' = 22644.
- Per apex pair Z = {x,y}, m = midpoint: with w = (p - m)^2 in complex coordinates, {b,c} is a mirror edge iff w_b, w_c and w_x are collinear. Rectangular conics centred at m become lines through w_x. Hence M = sum_H p_H C(n_H - 2, 2).
- Per 4-set: RectSym Q Z holds iff the centre of a rectangular conic through Q is mid(Z). A non-orthocentric Q lies on a unique rectangular conic, so its fibre in RectPairs is 0, 1, or 2, and 2 only for a parallelogram (both diagonals bisect at the centre). An orthocentric Q lies on a pencil whose centres sweep the common nine-point circle, which holds all 6 midpoints, so its fibre is 6.
  Therefore #RectPairs = #{non-orth Q : Poncelet point = a pair midpoint} + #parallelograms + 6 #orth.

## Lean (research/Erdos827.n_five_le.prover22_fibre.lean, namespace OMA.Erdos827P22)
It contains a copy of prover 14's Bezout file (namespace OMA.Erdos827Bezout) followed by:
- shared_point_degenerate: two rectangular conics through x,y,b,c, with x,y symmetric about the centre of the first and x,b symmetric about the centre of the second (y != b) => orthocentric (x-y ⟂ b-c and x-c ⟂ y-b), or Im[(x-c)(y-b) conj((x-y)(b-c))] = 0 (concyclic or collinear), or all four on a line.
  Proof: if the quadratic parts are not proportional, use prover 14's two_rconics_orthocentric_or_concyclic. If they are proportional, s*conic1 - K*conic2 is linear, which gives a line unless the conics are proportional. Proportional conics have the same centre, so mid(xy) = mid(xb) and y = b.
- NonDeg Q: no labelling is orthocentric, no labelling has a real cross ratio, and Q is not on a line. In general position only the orthocentric clause is a real restriction.
- rectSym_disjoint: |Q| = 4, NonDeg Q, Z1 != Z2 both admissible => Disjoint Z1 Z2.
- rectSym_fibre_le_two: |Q| = 4 -> NonDeg Q -> #((Q.powersetCard 2).filter (RectSym Q)) <= 2.
Axioms: propext, Classical.choice, Quot.sound. No sorry and no native_decide. Compiled with lake env lean.

## Numerics (p22/decomp.py)
| set | M | Q with fibre 1 | Q with fibre 2 (parallelograms) | fibre > 2 (orthocentric) |
|---|---|---|---|---|
| p10/cs3450 | 3450 | 3144 | 153 | 0 |
| p10/best_mid | 3409 | 3235 | 87 | 0 |
| p10/best_cube | 1674 | 0 | 837 | 0 |
On these sets, M comes entirely from rectangular-conic incidences: one conic with 12 symmetric pairs gives 2772, and the rest comes from parallelograms. No orthocentric quadruples occur in them.

## Gap (what remains)
1. Orthocentric 4-sets. Each one costs 6. On paper (not formalised): for a fixed pair {a,b}, c -> orthocentre(abc) is an involution, so #orth <= 666*17/6 = 1887. That allows up to 11322, which is not good enough on its own. A poor-case bound on #orth is needed, for example #orth <= ~300.
2. The incidence core: sum_H p_H C(n_H - 2, 2) <= 4661 - 4 #orth over rectangular conics H. Known so far: n_H <= 24 and p_H + q_H <= 12 (prover 19), and Bezout gives <= 4 common points (prover 14). For one centre, the real line arrangement caps a centrally symmetric set at about 3366 (a 12-point plus a 7-point plus 66 double points). Packing-type counting cannot close the gap, because a pure 5-set packing allows millions. What is needed is a real-geometry bound on how many conics through symmetric pairs, with distinct centres, can be medium-rich at the same time. Equivalently: few pairs Z have N_Z > 0 (the average needed is <= 7 out of a possible 309).
3. Parallelogram count: in general position it must be shown that #parallelograms is not near its trivial maximum. A generic projection of {0,1}^5 has 720 parallelograms with M = 1674, which is safe.
