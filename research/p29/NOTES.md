# Prover 29: R1.H2, orthocentric 4-sets under the conic cap

STATUS: PARTIAL. R1.H2 is not proved. There are new sorry-free Lean lemmas that use the conic cap, one per-pair negative (structural) observation, and a cap-respecting construction with 76 orthocentric 4-sets.

The exact cap hypothesis of R1.H2 (reductions/...R2.H2.R1.lean, H2): for every rectangular conic
A(x²-y²)+2Bxy+Dx+Ey+F=0 (A≠0 ∨ B≠0), every Z ⊆ X on it with no two points symmetric about the
conic's centre has |Z| ≤ 12. Formalised verbatim as ConicCap X.

## Lean: research/Erdos827.n_five_le.prover29_conicpair.lean
This is prover 27's file (namespace OMA.Erdos827P27) followed by namespace OMA.Erdos827P29. It compiles with lake env lean (about 35 s), has no sorry and no native_decide, and uses only the axioms propext, Classical.choice and Quot.sound.
- cospherical_of_cdet / cdet_ne_zero: if cross3 p q r ≠ 0 and the concyclicity determinant is 0, then the four points are Cospherical (explicit centre). With NoFourConcyclic, cdet of four distinct points of X is ≠ 0.
- orth_reflect_cdet (polynomial identity; core lemma orth_reflect_core in translated coordinates): suppose c is the orthocentre of xyb, x, y and b lie on a rectangular conic, and s is the reflection of x in the conic's centre. Then y, b, c and s are concyclic or collinear. (On xy=1: orthocentric means t1t2t3t4 = -1, concyclic means = +1.)
- refl_mem: let Q ⊆ X be orthocentric and lie on a rectangular conic H, and let p ∈ Q. If the mirror image s of p in centre(H) lies in X, then s ∈ Q and s ≠ p.
- rc_exists_through: a rectangular conic passes through any 3 non-collinear points and any 4th point.
- orth_pair_common_rc: two orthocentric 4-subsets of X that share a pair lie on ONE rectangular conic, so that conic holds 6 points of X.
- same_mid_collinear: two chords, both perpendicular to aa' and sharing a midpoint, are collinear.
- **orth_pair_conic_le_seven** (uses ConicCap): for every pair {a,a'} and every rectangular conic H, at most 7 orthocentric 4-subsets of X contain {a,a'} and lie on H.
- **orth_on_conic_le** (uses ConicCap): at most 84 orthocentric 4-subsets of X lie on any one rectangular conic. Without the cap, prover 27's set has 911 on one conic. Proof: the sets avoiding mirrored points live in a symmetric-free W, and the others contain one of the π symmetric pairs (refl_mem), with ≤ 7 each. Then w + π ≤ 12 by the cap, and 6·#orth(W) ≤ C(w,2)⌊(w-2)/2⌋.

## Negative / structural (why per-pair clustering cannot bound #orth)
Put a=(-1,0), a'=(1,0). The orthocentric sets through {a,a'} are exactly the pairs (x,y), (x,(1-x²)/y) on vertical lines. A rectangular conic through a and a' has the form A(x²-y²-1)+2Bxy+Ey=0. It contains the pair at abscissa x with s = y + y' iff -A s + 2B x + E = 0, which is a LINE in the (x,s)-plane.
So "m complement pairs on one conic through {a,a'}" is equivalent to "m collinear points among the ≤17 points (x_i,s_i)". The cap therefore only forbids 8 collinear points, which our theorem turns into ≤7, and it does NOT bound k_{a,a'} below the trivial 17. Every two complement pairs do share a conic with {a,a'} (orth_pair_common_rc), but these conics are generically all different.
Hence any useful bound on #orth must combine different pairs (global incidence geometry). Per-pair or per-conic clustering plus the cap gives at best "≤84 per conic", and the number of conics is unbounded.

## Numerics (exact Fractions)
- pencil_build.py: take 4 members of the pencil of rectangular conics through ONE orthocentric Q0 = {(-1,0),(1,0),(0,2),(0,1/2)} and grow each by orthocentre closure to 12 points (Q0 + 8 others). Result: 36 points with 76 orthocentric 4-sets (23+17+17+22-3).
  - pencil_1_4_12.json passes the exact gp check (during construction).
  - capexact.py finds NO rectangular conic with >12 points, so the ConicCap holds.
  - So under the cap, #orth ≥ 76 is achievable (6·76 = 456 of the 4661 budget). Seed 4 gives 67, 3×13 gives 62, and 6×10 gives 50.
- Budget arithmetic: #RectPairs = #one-pair + 2·#par + 6·#orth must be ≤ 4661. The current Lean bound #par ≤ 2830 alone gives 5660 > 4661, so improving the orth bound cannot close R1.H2 unless the parallelogram and one-pair terms are bounded jointly. The constructions known so far are #par ≥ 837 (p27) and #orth ≥ 76 (here).

## False claims found
- "A bound on #orth via clustering by conic + cap × 55" (the task's suggested route) does not give a global bound. Clusters through a fixed pair can be spread over C(k,2) distinct 6-point conics, as the (x,s)-plane argument above shows.
- The task's guess "under the cap numerics give only ~30": the pencil construction gives 76 (exactly checked), so ~30 was an artefact of the greedy search.

## Remaining gap
1. A global bound on #orth under the cap (plausibly ~100, since the pencil family gives at most ~4·25). It needs an incidence argument across different pairs.
2. A parallelogram bound near 1000 (no progress; it needs additive-energy bounds for 3-AP-free 37-sets).
3. The one-pair incidence core.
