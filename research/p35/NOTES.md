# Prover 35: R1.H2, the one-pair (conic-incidence) term under the conic cap

STATUS: PARTIAL. R1.H2 is not proved and no counterexample was found. New sorry-free Lean bounds
(a TIGHT per-pair bound and a tight per-conic bound), the full checker run on every saved set, a new
numerical record (Σe = 3462 > 3450), and one false claim (the task's "≤ 12-ish per pair").

## What the one-pair term counts (exact)
Fix a pair Z = {a,a'}, with s = a + a' (so mid(Z) = s/2). In complex coordinates put
v(b) = (2b - s)^2 - (a - a')^2 (Lean: V0 a a' b, V1 a a' b are its real and imaginary parts).
For a rectangular conic whose centre is mid(Z) and which passes through a, every point p of the
conic satisfies A·V0(p) + B·V1(p) = 0 (Lean: rc_V). Its coefficients are forced: D = -(A s0 + B s1)
and E = A s1 - B s0 (centre_coeffs). Conversely, every p with A·V0(p) + B·V1(p) = 0 lies on that
conic (V_rc). In the w-plane these conics are the LINES through the common image point w_a = w_a'
(p22's picture). v(b) = 0 holds only for b = a or b = a' (V_zero).
- So RectSym {a,a',b,c} {a,a'} holds iff v(b) ∥ v(c). The other |X|-2 points split into classes
  (one rectangular conic H centred at mid(Z) through Z per class), and
  fibre(Z) := #{Q ⊇ Z : RectSym Q Z} = Σ_classes C(k,2).
- #RectPairs = Σ_Z fibre(Z) = Σ_H p_H·C(n_H-2,2) (prover 22). The one-pair term is the number of
  4-sets of fibre 1. Parallelograms have fibre 2 and orthocentric sets fibre 6.
- Cap: one class is one conic, so n_H = k + 2 ≤ 24 (centre-free half ≥ n_H/2), i.e. k ≤ 22.
  More precisely p_H + q_H ≤ 12, so a class with k ≥ 12 forces at least k - 11 further pairs with
  midpoint mid(Z).

## Lean: research/Erdos827.n_five_le.prover35_pairfibre.lean (namespace OMA.Erdos827P35)
The file is prover 29's file (P27 + P29 namespaces) followed by p35/addendum.lean. It compiles with
lake env lean (about 40 s, rc 0). It has no sorry and no native_decide. Axioms on every new theorem:
propext, Classical.choice, Quot.sound.
Defs: RectSym (prover 11, verbatim); V0, V1; fibre X a a' (the 4-sets Q ∈ X.powersetCard 4 with
{a,a'} ⊆ Q and RectSym Q {a,a'}, i.e. the RectPairs fibre over Z); partners X a a' b; cls;
symQuads X A B D E F (4-subsets of X on the conic that contain a pair symmetric about its centre).
Hypotheses: NoThreeOnLine X (or gp), ConicCap X (prover 29's verbatim cap).
- half_free (S, s): some W ⊆ S has no two distinct p, q with p + q = s, and #S ≤ 2·#W.
- **partners_card_le**: a, a', b ∈ X distinct ⇒ #partners(b) ≤ 21. All partners lie on ONE
  rectangular conic centred at mid(a,a') through a, a', b, which by the cap holds ≤ 24 points.
- **fibre_card_le**: 2·#fibre X a a' ≤ 21·(|X| - 2). fibre_card_le_37 gives ≤ 367.
- det_trans, cls_eq: parallelism of the nonzero v's is transitive, so the classes are well defined.
- sum_partners_le (|X| = 37): Σ_{b ∈ X∖Z} #partners(b) ≤ 618. Take K = the largest class size
  (K ≤ 22); the other classes avoid it and have size ≤ min(K, 35 - K), which gives
  K(K-1) + (35-K)(min(K,35-K) - 1) ≤ 618.
- **fibre_card_le_309** (gp, |X| = 37, ConicCap): #fibre X a a' ≤ 309 = C(22,2) + C(13,2).
  **TIGHT**: cs3450 (p10) and the new record set both have a pair with fibre exactly 309.
- conic_card_le_24: a rectangular conic carries ≤ 24 points of X (cap only).
- **symQuads_card_le**: for any rectangular conic, #symQuads ≤ 2772 = 12·C(22,2). **TIGHT** (the
  24-point conic of cs3450). Double counting: each such Q contains ≥ 2 points whose mirror is in Q,
  and each point lies in ≤ C(22,2) of them, with ≤ 24 points.

## Numerics: full checker (p35/fullcheck.py; log fullcheck.log)
fullcheck reports RectPairs by fibre (one / par / orth), brute-force Σe(Q) from circumradii
(p6 mtools via p10/t.py), p10's mcf (max centre-free set on a rectangular conic: the cap needs ≤ 12),
and the per-pair fibres N_Z. Exact Fraction arithmetic is used for the json sets, floats for the npy sets.
| set | Σe = RectPairs | one-pair | par | orth | mcf | max N_Z | #Z with N_Z > 0 |
|---|---|---|---|---|---|---|---|
| **p35/cs_t_best_1.npy (new)** | **3462** | 3144 | 159 | 0 | 12 | 309 | - |
| p10/cs3450 | 3450 | 3144 | 153 | 0 | 12 | 309 | 18 |
| p10/best_mid | 3409 | 3235 | 87 | 0 | 12 | 231 | 19 |
| p32/best883_xy (exact) | 1766 | 0 | 883 | 0 | 0 | 14 | 506 |
| p10/best_cube | 1674 | 0 | 837 | 0 | 4 | 15 | 534 |
| p29/pencil_1_4_12 (exact, 36 pts) | 456 | 0 | 0 | 76 | 12 | 13 | 221 |
| p29/pencil_4_4_12 (exact, 36 pts) | 402 | 0 | 0 | 67 | 12 | 12 | 218 |
| p29/pencil_3_3_13 (exact, 31 pts) | 372 | 0 | 0 | 62 | **13** | 10 | 191 |
| p29/pencil_2_6_10 (exact) | 300 | 0 | 0 | 50 | 10 | 12 | 172 |
| p27/capset_3_2_4_12 (exact) | 180 | 0 | 0 | 30 | 12 | 5 | 80 |
In every set the brute-force Σe(Q) equals RectPairs (no slack in prover 11's Sord ≤ 2·RectPairs).
The p30 poor_*.npy files are stored in the INVERTED frame (a = O), so their RectPairs = 0 means
nothing for R1.H2. They were not used.

New record, 3462 (cs_t.py, seed 1; verify_best.py). It is cs3450's structure (H1: 24 points =
12 antipodal pairs on xy = 1; H2: a concentric rectangular conic, 7 pairs, sharing one pair; plus
1 single point) with the free points placed so that pairs share midpoints t ≠ 0: 6 extra
parallelograms, 159 in all. Counts are identical at tolerances 1e-7, 1e-9 and 1e-11, both for the
fibre count and for the brute-force circumradius count. Min normalised |cross| = 1.9e-4,
min normalised |Im cross-ratio| = 3.2e-5, mcf = 12. Only float precision, but every coincidence is
built in by construction (p + q = 2t).
Why the gain is small: placing ≥ 3 pairs at a new centre t through H1 ∩ (2t - H2) uses the 4
intersection points of two rectangular hyperbolas. Those 4 points are orthocentric, so with the
antipodes present this produces EXACTLY concyclic 4-sets (residual ~1e-15; seen in dbg2.py runs)
and breaks general position. This is prover 10's obstruction 1 again. Each further parallelogram
costs 2 real conditions and adds 2, so the cs-family tops out near 3450 + O(20).
**Best Σe found under the cap: 3462. Gap to 4661: 1199 (Σe stays ≤ 74% of the budget).**

## False claims
- "Per pair {a,a'} the one-pair count is ≤ 12-ish via the cap" (task suggestion): FALSE. The cap
  bounds the CLASS size by 22 (24 points on the conic), not 12. The sharp per-pair bound is 309,
  proved (fibre_card_le_309) and attained (cs3450, and the 3462 set). Every pair of cs3450's
  24-point conic has fibre ≥ 231.
- pencil_3_3_13 (p29, "3×13 gives 62") is NOT a cap-respecting set: each of its group conics has 13
  centre-free points (mcf 13). The cap-respecting orthocentric records are 76 (pencil_1_4_12) and
  67 (pencil_4_4_12).

## Remaining gap (honest)
- Per-pair and per-conic bounds are now sharp (309 and 2772), but summing them cannot close R1.H2:
  Σ_Z fibre(Z) ≤ 666·309. A global bound needs to show that few pairs have N_Z > 0 (average ≤ 7).
  In the extremal sets only 18-19 pairs have N_Z > 0, and those are exactly the pairs sharing one midpoint.
- A plausible next lemma: a class of size k ≥ 12 needs k - 11 extra pairs with the same midpoint,
  so N_Z > 166 forces r_mid(Z) ≥ 2. Combined with two_centres (r_s + r_t ≤ 27), this confines the
  big fibres to one centre. That still leaves the "sporadic" 4-point conics (classes of size 2, 1
  real condition each) uncontrolled. Bounding them needs real algebraic geometry, not counting.
- Joint numerics: one-pair-heavy sets (cs3450) and parallelogram-heavy sets (best883) are
  structurally incompatible. Quadratic coincidences (w-collinearity) and additive coincidences
  (x+y = x'+y') compete for the same ~70 degrees of freedom. No mixed set comes near 4661.
