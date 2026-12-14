# Prover 38: R1.H2, midpoint concentration of the per-pair fibres + a global bound on the RICH-conic part

STATUS: PARTIAL. R1.H2 is not proved and no counterexample was found. There are new sorry-free Lean lemmas (midpoint
concentration), a global bound on the contribution of rich conics (paper argument plus an exhaustive parameter
search, not in Lean), numerics that locate all of M in the record sets, and one false claim (confinement to one centre).

Notation: M = #RectPairs = Σ_Z fibre(Z) = Σ_H p_H·C(n_H-2,2) (over rectangular conics H; p_H = pairs of X on H that are
symmetric about centre(H), q_H = the other points, n_H = 2p_H + q_H, cap: p_H + q_H ≤ 12). R_s = #{p ∈ X : s - p ∈ X}
for s = a + a' (= 2·r, where r is the number of pairs with midpoint s/2).

## Lean: research/Erdos827.n_five_le.prover38_midconc.lean (namespace OMA.Erdos827P38)
The file is prover 35's file verbatim, followed by p38/addendum.lean. lake env lean: rc 0, about 47 s, no errors.
It has no sorry and no native_decide. Axioms on every new theorem: propext, Classical.choice, Quot.sound
(p38/lean_compile.log).
- V0_mirror, V1_mirror: V(a + a' - c) = V(c).
- **mirror_mem_cls**: if c ∈ cls X a a' b (c ≠ a, a') and a + a' - c ∈ X, then a + a' - c ∈ cls X a a' b.
  So every class is closed under the point reflection in mid(Z).
- **free_bound** (S ⊆ X): some W ⊆ S has no two distinct p, q with p + q = s, and 2|S| ≤ 2|W| + R_s. This refines
  p35's half_free: the non-free excess is paid for by the pairs symmetric about s/2.
- **partners_card_le_mid** (ConicCap only): 2·(#partners X a a' b + 3) ≤ 24 + R_{a+a'}.
- **cls_forces_mid**: 2·#cls X a a' b ≤ 20 + R_{a+a'}. A class of size k forces at least k - 10 pairs (Z included)
  with midpoint mid(Z). This is p35's "k - 11 extra pairs", now proved.
- **fibre_card_le_mid**: 2·#fibre X a a' ≤ (|X| - 2)·⌊(18 + R_{a+a'})/2⌋.
- **fibre_isolated_le_175**: |X| = 37, cap, R = 2 (no other pair shares mid(Z)) ⇒ #fibre ≤ 175.
Why these do not close R1.H2: summed over the 666 pairs they give a bound of order 666·175 ≈ 1.2·10^5 (166 = 3·C(11,2) + 1 is
the best possible per-pair value for an isolated pair under the class structure).

## Numerics 1: where M lives in the record sets (p38/decomp_r.py, decomp_r.log; float, tol 1e-9)
| set | M | M from isolated pairs (r = 1) | M by r | M by class size k |
|---|---|---|---|---|
| cs3450 | 3450 | **0** | r=18: 3450 | 22: 2772, 13: 546, 2: 132 |
| p35 cs_t_best_1 | 3462 | **0** | r=18: 3450, r=2: 12 | 22: 2772, 13: 546, 2: 144 |
| best_mid | 3409 | **0** | r=12: 2772, r=7: 637 | 22: 2772, 14: 637 |
| best_cube | 1674 | **0** | r=2..16 (parallelograms only) | 2: 1674 |
In every record set, isolated pairs contribute nothing: all of M comes from pairs that share a midpoint.

## FALSE claim
- "A big class confines the big fibres to ONE centre" (task suggestion, via cls_forces_mid + two_centres): **FALSE**.
  best_mid (mcf 12, so it respects the cap) has classes of size 22 at a centre with r = 12 AND classes of size 14 at a
  second centre with r = 7 (7·C(14,2) = 637). Formally, cls_forces_mid + two_centres (r_s + r_t ≤ 27) only give
  k_s + k_t ≤ 47, which is vacuous since k ≤ 22. Concentration is a property of conics (below), not of centres.

## Global bound on the RICH-conic part (paper argument plus exhaustive search p38/rich_lp.py; NOT in Lean)
Let M_{≥T} = Σ_{H : n_H ≥ T} p_H·C(n_H-2,2). The axioms used, each already proved in Lean or standard:
(a) n_H ≤ 24 and p_H + q_H ≤ 12 (cap; p35 conic_card_le_24).
(b) Two distinct rectangular conics share ≤ 4 points of X (prover 14, rconic_rconic_bezout; under no-3-collinear the
    line and degenerate cases give ≤ 2).
(c) A 4-point share is an orthocentric Q (prover 14, two_rconics_orthocentric_or_concyclic, plus no 4 concyclic). Q contains
    at most one symmetric pair of each conic (prover 29 refl_mem + prover 32 par_not_orth), so q_H ≥ 2 on both conics.
(d) Double counting: Σ_{i<j} |H_i ∩ H_j ∩ X| = Σ_x C(d_x,2) ≥ minC(Σ n_i) (convexity over 37 points). With s_ij ≤ 3
    (or 4, using (c)), this gives t ≤ 15 conics with n ≥ 13 (t = 16: minC(208) = 485 > 4·C(16,2) = 480).
Exhaustive search over (t, n_1..n_t, the forced 4-shares) (rich_lp.log, rich_lp_T.log):
| T | max M_{≥T} | extremal parameters |
|---|---|---|
| 13 | 4125 | 15 conics of 13 points (abstract; almost surely not realisable) |
| 14, 15, 16 | **3500** | (24, 16) sharing 3 points: 12·C(22,2) + 8·C(14,2) |
| 18 | 3170 | |
| 20 | 3060 | |
So **conics with ≥ 14 points contribute ≤ 3500 to M**, and best_mid (3409, with the same (24,16) shape) nearly attains this.
This is the correct form of "concentration": the rich part is bounded globally and is nearly tight.

## Remaining gap (honest)
1. The rest, M_{≤13} = Σ over conics with ≤ 13 points (parallelogram conics with n = 4, plus every conic whose extra
   points are "sporadic": each extra point is one real condition), is NOT bounded by anything proved. Counting axioms
   (Bezout ≤ 4, 5-point uniqueness, the cap) allow every 4-set to be special. A real incidence bound
   (Pach–Sharir type, 4 degrees of freedom) is needed, and its constants are vacuous at n = 37.
2. Even perfect separate bounds do not close R1.H2: the rich part can be 3500 (best_mid ≈ 3409) and the parallelogram
   part can be 2·883 = 1766 (p32), and 3500 + 1766 = 5266 > 4661. A JOINT argument is needed, showing that rich
   centred conics and many parallelograms cannot coexist. Numerically they are incompatible (cs3450: 153 parallelograms;
   best883: rich part 0), but no proof is known.
3. Per-pair data is now sharp (p35's 309, plus fibre_card_le_mid for isolated pairs), so no global bound can come from
   per-pair counting.
