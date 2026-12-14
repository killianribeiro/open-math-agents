# Prover 27: R1.H2 (Def' >= 13321 <=> sum_Q e(Q) <= 4661): orthocentric 4-sets, parallelograms

STATUS: PARTIAL. R1.H2 is not proved. Sorry-free Lean bounds for the orthocentric and parallelogram
terms, and one structural NEGATIVE result (exact): the sufficient statement "#RectPairs <= 4661" (or
sum_Q e(Q) <= 4661) is FALSE for sets that are only in general position. Any proof must use the
"no rich rectangular conic" hypothesis (or the poor hypothesis).

## Lean: research/Erdos827.n_five_le.prover27_orth.lean (namespace OMA.Erdos827P27)
This was compiled with lake env lean. It has no sorry and no native_decide, and it uses only the axioms propext, Classical.choice and Quot.sound.
- NoThreeOnLine X (coordinate form) and noThreeOnLine_of_nonTrilinear (the bridge from gp.1, copied from p12).
- IsOrth Q: some labelling x,y,b,c with xy ⟂ bc and xc ⟂ yb. This is exactly the negation of the first clause of p22's NonDeg.
- isOrth_perp: in an orthocentric 4-set, EVERY pair is perpendicular to its complementary pair.
- orth_pair_fibre: if no three points of X are collinear and a≠a' are in X, then 2·#{orth Q ⊇ {a,a'}} + 2 <= |X|. The complements Q\{a,a'} are disjoint pairs.
- six_mul_orth: 6·#orth = sum over pairs B of #{orth Q ⊇ B} (double counting).
- orth_card_le / orth_card_le_of_gp: if |X| = 37 and X is in gp, then #orth <= 1887.
- orth_card_le_general: 6·#orth <= C(n,2)·⌊(n-2)/2⌋. orth_card_le_12: 12 points give <= 55.
- NoAP3, noAP3_of_noThreeOnLine: x is never the midpoint of two points of X.
- two_centres: if X has no 3-AP and s≠t, with A_s = {x ∈ X : s-x ∈ X}, then 2(|A_s|+|A_t|) <= 3|X|. The degree-2 vertices of the two-reflection graph inject into its degree-1 vertices; a 4-edge path gives x-2v, x, x+2v.
  two_centres_37: |A_s|+|A_t| <= 55, i.e. m_s+m_t <= 27 pairs. At most one centre carries >= 14 pairs.
- translate_matching: no 3-AP and v≠0 imply 2·#{b ∈ X : b+v ∈ X} <= |X|.
- quads X = ordered (a,b,c,d) in X^4 with a+b=c+d, a≠c, a≠d. quads_card_le gives #quads <= (⌊n/2⌋-1)(n²-n), and quads_card_le_37 gives <= 22644.
  Each parallelogram gives exactly 8 such quadruples (checked numerically: quads = 8·#par on cs3450, best_cube and best_mid). So #parallelograms <= 2830 for 37 points in gp.
- rc (rectangular conic, the leaf's normal form), cross3. orth_rc: if xy ⟂ bc, xc ⟂ yb and xyb is non-degenerate, every rectangular conic through x,y,b passes through c. The proof is an explicit polynomial certificate (cert.py).
  isOrth_rc_of_three: a rectangular conic through 3 points of an orthocentric Q ⊆ X contains all of Q.

## Prover 22's decomposition: verified
On cs3450, M = 3450 = 3144 + 2·153 (fibre 1 + 2·parallelograms), with 0 orthocentric sets. On best_cube, M = 1674 = 2·837. Each parallelogram really has e(Q) >= 2: the triangles abc ≅ cda and abd ≅ cdb under the point reflection. Each orthocentric Q has e(Q) = 6, since all 4 circumradii are equal.

## NEGATIVE: general position alone does not give the bound (exact rational check)
orthgreedy.py starts from 4 integer points and repeatedly adds the most frequent orthocentre of a triple while keeping gp (exact Fractions). The result is p27/orthset_3_2_4.json (37 rational points, denominators <= 2^15). verify_exact.py checks it in exact arithmetic:
  0 collinear triples, 0 concyclic 4-sets, 911 orthocentric 4-sets, sum_Q e(Q) = 5466 > 4661 (e-hist {0: 65134, 6: 911}), max pairCount = 34, Def' = 11712 < 13321.
So the conclusion of R1.H2 fails for this gp set. It is not a counterexample to R1.H2, for two reasons:
  (i) all 37 points lie on ONE rectangular hyperbola (conic_check.py). Orthocentres of triples on a rectangular conic stay on it. That violates the no-rich-conic hypothesis.
  (ii) it has rainbow 5-sets, e.g. (0,1,2,3,6), so it is not poor.
Consequence: the route "#RectPairs <= 4661 from gp" is dead. The rich-conic hypothesis must be used for the orthocentric term, so the 1887 bound (gp only) cannot be improved below 911 without it.

## With the conic cap (numerics)
- orthcap.py runs the same greedy but rejects any point that would put >= 13 points of X on one rectangular conic. It found only 30 orthocentric sets (seed 3; seed 5 found 20).
  25 of the 30 lie inside the single 12-point conic. Exact check (capset_3_2_4_12.json): gp, sum e = 180, Def' = 22284.
- On xy=1 the orthocentric condition is t1t2t3t4 = -1, while concyclic is = +1 (p10). If t and -t (a symmetric pair) are both in X, then any orthocentric Q containing t gives the concyclic set (Q-t)+(-t). So orthocentric sets on a conic avoid paired points. They conflict with the rect-pair structure that drives M (the 12-pair conic of cs3450 has 0 orthocentric sets).
- The per-conic combinatorial maximum (conic_orth.py, signed exponent model t = ±g^k, 12 points, no product +1) is about 23-30 by SA, against the Lean cap of 55.
Heuristic: with conics capped at 12 unpaired points, #orth ≲ a few × 55. Orthocentric sets cluster inside rich conics, so they plausibly cost far less than the budget. That is not proved.

## Parallelograms (numerics)
The best 37-subsets found are: {0,1}^6 by SA, 837 parallelograms (twice); {0,1,2}^4 without collinear triples, 792. The Lean bound is 2830. Two-centre structure in best_cube: top m = 16, 8, 8, 8 (16+8 <= 27, consistent).

## Remaining gap
1. #orth: a bound that uses the conic hypothesis is needed, e.g. "every orthocentric Q ⊆ X, except O(n) of them, lies with >= k other points of X on a common rectangular conic", plus the per-conic cap of 55. No proof yet. The pencil lemma isOrth_rc_of_three is the starting tool. Note: two orthocentric sets {a,b,c1,d1} and {a,b,c2,d2} put 6 points on the conic through a,b,c1,c2 (a direct corollary of orth_rc).
2. #parallelograms: need about <= 1000 (837 is achieved). Lean gives 2830; a 3+-centre or translation-pair argument is needed.
3. The incidence core sum_H p_H C(n_H-2,2): untouched here.
