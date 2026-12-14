# Prover 33: bounding D_a in the poor case (leaf H3 of R1.H3.R3.H1.R1.H2.R1.H3.R2.H2)

STATUS: PARTIAL. Lean has the per-conic share bound and two new rigidity lemmas (pairing exclusivity and the
orthocentric obstruction), all sorry-free. The global poor-case bound D_a <= 400 is NOT proved. The best poor-case D is
now **351** (was 322), verified at 50 digits, mcf = 12. It is also the best D found in any case (was 334). No false claim was found among the inputs; one statement is sharpened
(item B below).

## Lean: research/Erdos827.n_five_le.prover33_share.lean (namespace OMA.Erdos827P33)
Compiled from .oma/formal-conjectures with "lake env lean", exit 0 (p33/compile.log). No sorry, no native_decide.
#print axioms gives [propext, Classical.choice, Quot.sound] for all five main theorems.
Poor is P19's definition (verbatim from H3). SymC A B D E p q is the symmetry test exactly as Poor writes it.
- exists_free / **free_bound** (abstract, any involution σ): if every σ-free Z ⊆ T has |Z| <= 12, then
  2|T| <= 24 + |paired σ T|.
- **share_bound** (abstract): with a ∈ T, Y' = T \ {a}, c = |paired σ Y'|: c <= 22, 2|Y'| <= 24 + c, and
  c·(|Y'| - 2) <= 462.
- **conic_share_le_231**: Poor X, (A,B) ≠ 0, S ⊆ X on the conic A(x²-y²)+2Bxy+Dx+Ey+F = 0, a ∈ S. Let
  c = |pairedC (S.erase a)| (points of S \ {a} with a distinct SymC-partner in S \ {a}, so c = 2 p_H). Then
  c <= 22 ∧ 2|S \ {a}| <= 24 + c ∧ c·(|S \ {a}| - 2) <= 462. In other words p_H <= 11, m_H <= 12 + p_H and
  **p_H (m_H - 2) <= 231**, which is P31's hand-checked per-conic bound. The sharper case m_H <= 11 + p_H, giving 220
  when a* = 2h - a ∉ X, appears in the proof but is not stated.
- **partner_arc**: a, x, y on a rectangular conic, z the centre-symmetric partner of x (SymC). Then
  Im[(a-x)(a-z)·conj((y-x)(y-z))] = 0 (arcG = 0). So z lies on a fixed circle through a and y.
- **two_partners_concyclic** (pairing exclusivity): if x is paired with z on one rectangular conic through a, x, y
  and with w on another, and a ≠ x, y ≠ x, then cyc4 a y z w = Im[(a-z)(y-w)·conj((y-z)(a-w))] = 0, i.e. a, y, z, w
  are concyclic or collinear. In general position this means that, for fixed x and y, at most ONE rectangular conic
  through a, x, y pairs x with a partner other than y. (This is the geometric reason behind D <= 612. Per x, the sets
  Y_{H_xz} \ {x, z} over the 35 conics H_xz are pairwise disjoint.)
- **ortho_partner_concyclic** (orthocentric obstruction): h is the orthocentre of a, y, r ((h-a)⊥(r-y),
  (h-y)⊥(r-a)), a, h, y lie on a rectangular conic, and z is h's partner. Then cyc4 a y z r = 0, so a, y, z, r are
  concyclic or collinear. Linear-combination coefficients come from p33/ortho_lc.py (sympy).

## Consequences (pen and paper from the Lean lemmas plus GP)
A. Every rectangular conic through a contributes p_H(m_H - 2) <= 231. This is now in Lean.
B. Sharpening of "two distinct rectangular conics through a share <= 3 further points". If they share 3 further
   points q1, q2, q3, then the pencil through a, q1, q2, q3 is all rectangular, so {a, q1, q2, q3} is orthocentric. By
   the orthocentric obstruction, none of q1, q2, q3 (and not a's antipode either) can then be paired on either conic.
   If they share 2 further points q1, q2, pairing exclusivity says each q_i is paired on at most one of the two conics,
   unless q1 and q2 are partners of each other on one of them (the conic is H_{q1 q2}).
   Numerical confirmation: putting K2 through an orthocentric triple of K1 forced 4 concyclic points (b33_seed*.npy,
   gp = 0, D = 328). Putting K2 through q1, q2 with both paired on both conics also gave gp = 0 (dbg2.py:
   {a, q1, σ1 q2, σ2 q2} concyclic).
C. Two-conic upper bound (templates). For two rich conics sharing <= 2 points, under poor plus B the best is
   K1: 11 pairs (m = 22) and K2 = H_{q1 q2} for a K1-pair-free choice q1, q2 ∈ K1, with q1↔q2 plus 7 new pairs
   (m = 16, p = 8). That gives 220 + 112 = **332**. Other splits: 23 + 15 → 231 + 91 = 322 (P17's D322 shape),
   20 + 18 → 324, 21 + 17 → 310. A third rich conic can only use <= 2 points of each, so it adds <= 4 per 3 conditions.
D. Why overlap / inclusion–exclusion alone does NOT give D <= 400. The constraints available combinatorially are: per
   conic, A; pairwise intersections, B; per x, the disjointness from pairing exclusivity; per y, the matching (k_y <= 17).
   Together they still allow D ≈ 500. Example: about 42 fully paired 6-point conics (3 pairs each, 12 each to D) that
   pairwise meet in <= 1 point, every point on 7 of them, giving D ≈ 504. Such a packing nearly exists combinatorially
   (an exact one would be an affine plane of order 6, which does not exist, so this is a heuristic, not a verified
   design). It costs 6 conditions per conic, 252 in all, against 68 degrees of freedom. So any proof of D <= 400 must use
   rigidity (degree-of-freedom counting made rigorous), not incidence counting. I could not do that.

## Numerics: maximum D in the poor case (venv /workspace/p15-venv, OMP_NUM_THREADS=1)
opt33.py starts from template C (21 real parameters, 2 of them similarity gauge). It structurally gives D = 332 with
mcf = 12, EX = 0, classes all <= 4. It then greedily imposes extra mirror incidences R(a,y,x) = R(a,y,z) with
Levenberg–Marquardt on the template parameters. A step is accepted only if D increases, mcf <= 12 (p10/t.py), and the
gp margins stay > 1e-7.
- Template alone: D = 332 for every seed (two33/opt33 seeds 1-5), mcf 12, gp ~1e-4 / 1e-6.
- seeds 1-9 (final D): 341, 340, 346, **349**, -, 347, **351**, 341, **351**. Seed 10 was stopped at 342. (s4/s5 first runs accepted a degenerate step,
  gp = nan, with a fake D 355 / 352. Logs are kept as opt_s*_bug_nan.log, the check is fixed, and s4 was rerun.)
- **rec33_D351.npy** (seed 7, 19 incidences added = exactly the 19 non-gauge template parameters): verify30.py (mp dps 50,
  verify_D351.log) gives L = 7371, EX = 0, **D = 351**, class spread 1.7e-45, min rel gap between distinct radii 6.8e-7,
  GP min|sin| 3.1e-5, min concyc 1.7e-5. mcf_mp.py on rec33_D351_mp40.txt gives **mcf = 12** (top conics (23 pts, 11 pairs)
  and (17 pts, 8 pairs)).
- rec33_D349.npy (seed 4): D = 349, gap 4.6e-6, GP 2.1e-6, concyc 1.8e-5, mcf = 12 (verify_D349.log).
- rec33_D346.npy (seed 3): D = 346, gap 2.2e-8, GP 3.7e-6, concyc 3.6e-6, mcf = 12 (verify_D346.log).
- In all of them H3 holds with lots of room (EX = 0, N19 = 0): EX + 21D = 7371 <= 13481, G = 7371 <= 9701.
- The template family therefore tops out at 332 + 19 = 351 generically: one incidence per free parameter. A "third
  conic" move (K3 = H_{xz} through a K1-pair {x,x'} and a K2-pair {z,z'}, needing x + z = h1 + h2, worth +4 for 3
  conditions, opt33b.py) ALWAYS forced 4 concyclic points numerically (dbg5/dbg6: e.g. {a, x, σ1 q1, x'} and
  {a, q1, x, z'} concyclic), so it is another obstruction (empirical, not proved).
- Conclusion: D <= 400 in the poor case looks TRUE (best 351, margin 49), but it is not proved.

## Remaining gap
H3 at a in the poor case with D_a >= 250 still needs 18·N19 + 21·D <= 9701. Not done:
(i) a rigorous poor-case D bound <= 400 (only D <= 612 is proved). Item D shows it must use rigidity. A possible route is
    to prove that the number of independent mirror incidences outside two rich conics is bounded by the degrees of
    freedom, which needs a genericity argument that is not available for an arbitrary X.
(ii) a joint bound on B19 / N19 in the poor case (P31's c20 has B19 = 1 at D = 297).
Part (4), combining with the classes >= 19 bound, was not reached.

## Files
build33.py (orthocentric K2 attempt, refuted by B), two33.py (2-point overlap, concyclic), opt33.py (template C + greedy),
opt_s*.log, opt33_s*.npy (+ _par.npy), rec33_D346.npy, rec33_D346_mp40.txt, verify_D346.log, ortho_lc.py, dbg*.py,
compile.log.
