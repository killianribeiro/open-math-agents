# Prover 30 (numerics / adversary) for H3 at a vertex a of Erdos827 n_five_le

STATUS: no counterexample. Numerical evidence only. All results below are for the POOR case unless marked.
Frame: inverted, a = O (as P17/P24). mcf = p10/t.py mcf (poor case needs mcf <= 12), always reported.

## Headline (poor case, mcf = 12, validated at mp dps 50 with full GP check)
| file | class sizes (>=19) | D | L = EX+21D | N19 | G = 18 N19 + 21 D | mcf | GP (min sin, min concyc) |
|---|---|---|---|---|---|---|---|
| poor_3big_30_30_22.npy | 30, 30, 22 | 322 | **8062** | 82 | **8238** | 12 | 2.3e-6, 4.4e-6 |
| poor_26_20_20.npy | 26, 20, 20 | 322 | 7446 | 66 | 7950 | 12 | 1.3e-5, 4.3e-5 |
| poor_3big_22_22_20.npy | 22, 22, 20 | 322 | 7362 | 64 | 7914 | 12 | 4.1e-5, 1.8e-5 |
| poor_30_28.npy | 30, 28 | 322 | 7750 | 58 | 7806 | 12 | 9.9e-6, 9.9e-7 |
| poor_24_D322.npy | 24 | 322 | 7050 | 24 | 7194 | 12 | 3.4e-5, 1.5e-5 |
P31 (independent, poor case): p31_c20 (class 20, D 297, mcf 12, G 6597); p31_merge4 (class 16, D 322, L 6826, mcf 12).
P28 threshold: H3 holds if G <= 9701; best poor G here 8238 = 85% of it. Best poor D here 322 (no D_a >= 400 found anywhere).
mp checks: class spread <= 3e-48, min gap between distinct radii >= 2e-6 (except poor_30_28: 1.2e-8); the 24-point
rectangular conic through a keeps its 12 centre-symmetric pairs exactly (centre-free count 12).

## Earlier (outside the poor case, mcf = 13)
- rec_3x20_D322.npy: classes 20,20,20, D 322, L 7242, G 7842, mcf 13 (mp40).
- rec_22_20_18_D322.npy: 22,20,18, D 322, L 7250, mcf 13; class residual only ~3e-9 (continuation endpoint, loose) -> not a record.
- Exact-centre path solver (cen30.py): generic GP configurations with THREE path classes of 19 edges at one vertex
  exist (g_19_19_19_10_8, D 54, L 1533, mcf 4, mp40). So "at most 2 classes >= 19" is false without the D/poor hypotheses.
  The point-only formulation (lib30.py) is attracted to the collinear degeneracy; the tangent-normal (exact-centre)
  parametrisation avoids it and converges for ~90% of constructive starts.

## Key finding: poor-case merges
The poor-valid D322 base (P17 mid3409) lies on a rectangular conic K1 through a with 24 points = a + 11 symmetric pairs
+ a* (centre-free 12). P24/P28 saw every merge raise mcf to 13, because Gauss-Newton moves break a symmetric pair
(P31 explains the mechanism). mirror30.py imposes the 12 mirror pairs of K1 (common midpoint) explicitly in the Newton
system; merge30.py (MIRROR=1) plus continuation on the radius gap then accepts merges while mcf stays 12.
So poor-case configurations with 3 classes >= 19 at D = 322 exist; the poor hypothesis does not cap the number of big classes.

## Files
lib30.py (point formulation, LM/homotopy), build30.py (constructive tangent starts), cen30.py (exact-centre model),
run3.py, verify30.py (mp refinement + class/GP/conic checks), mp40b.py (mp LM fallback), merge30.py (targeted merging,
continuation; MIRROR=1 keeps poor structure), mirror30.py, conic30.py (conic/pair diagnostics), batch30.sh, scan30.py
(all-vertex L, D, N19, G, mcf), batch_*.log, *_mp40.txt (37 points, a = row 0, 40 digits).
near_24_24_20_unconverged.npy: classes 24,24,20 only to residual 8e-10, NOT exact; not a record.
