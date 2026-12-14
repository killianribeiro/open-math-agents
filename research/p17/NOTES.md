# Prover 17 (numerics / adversary): maximise the per-vertex quantity of H3

Setup. Invert at a (a -> O). Then 36 points Y; edge {p,q} has parameter rho = dist(O, line pq); a radius class = edges with equal rho
(= lines tangent to one circle about O; class graph = paths + cycles). L(a) = EX + 21*D, EX = sum k(k-12)^+, D = sum_y D_y = #(deg-2 vertices)
= #{(y; {q,q'})}: lines yq, yq' mirror images in line yO (equivalently R(a,y,q)=R(a,y,q')). H3 at a  <=>  L(a) <= 13481.
General position of the 37-set {a} U X (X = 1/conj(Y)) is checked on ALL 7770 triples / 66045 quadruples (min |sin| and min |Im cross-ratio|/|cross-ratio|).
Exactness: classes are polished (Gauss-Newton) to relative 1e-13, the smallest relative gap between DISTINCT classes is >= 5e-6, and the value is the same
for class tolerances 1e-6 ... 1e-12 (verify.py), and re-computed independently from circumradii of triples in the original frame. Doubles, not rational/mpmath (no mpmath on box).

## Results (max over vertices unless stated; all in general position)
| construction | L | EX | D | file |
|---|---|---|---|---|
| greedy constraint-merging from random (build.py) | 1470 | 0 | 70 (= #dof) | results/generic_greedy_D70.json |
| C3-rotation symmetric about a, greedy (build_c3.py), 3 seeds identical | 2142 | 0 | 102 | results/C3symmetric_D102.json |
| jittered tangent 36-cycle (EX=864) + greedy | 2355 | 864 | 71 | results/tangent36cycle_L2355.json |
| near-regular 36-gon (eps=0.03,0.003), greedy merging, thr 1e-8 | 1470-1512 | 0 | 70-72 | results/nearregular_eps0.003_L1512.json |
| p10 cs3450 best vertex (poor-case valid, mcf=12) | 6363 | 0 | 303 | results/D303_poor_valid_cs3450.json |
| p10 mid3409 best vertex (poor-case valid, mcf=12) | 6762 | 0 | 322 | results/D322_poor_valid_mid3409.json |
| mid3409 + greedy merge (build) + relocation (relocate.py) | 7014 | 0 | 334 | results/D334_gp_only_mcf13.json |
| cs3450 + merge | 6699 | 0 | 319 | (pipe_cs.npy) |
The D334 / D319 sets have a centre-free subset of 13 on a rectangular conic (p10 mcf=13), i.e. they are NOT in the poor case; the best poor-case-valid values are 322 (mid3409) and 303 (cs3450).
Best value overall: L = 7014 (D = 334) vs threshold 13481.  **No general-position set violates the bound.** A violation needs EX + 21 D > 13481: with EX = 0 that is D >= 642 > 612 = 36*17 (the max possible), and with EX <= 864*k it needs k >= ~9 near-full 36-cycle classes, or D ~ 600 on top of 1-2 big cycles. Max D found 334 (poor-case valid 322); every set with big classes had D <= ~71.
Greedy/dof principle: each merged equality costs one of the 70 dofs, so unstructured searches give D ~ 70 (C3 symmetry: 102). Only the algebraic structures (rectangular conics, centrally symmetric) beat this, to ~320-334, always with EX = 0.

## Key risk: perturbations of the concyclic regular 36-gon (value 27540 at the centre: 17 step classes, each a 36-cycle, 17*1620)
1. First-order rigidity (jac36.py, subsets36.py). Retention of class j (all 36 chords of step j equidistant from O) is 35 linear conditions on the 72-dim displacement space.
   Keeping all 17 classes: nullspace = {rotation, scale} only (dim 2). Any 6 randomly chosen classes: already only 2. The subsets of the 17 classes admitting a nontrivial first-order deformation
   have size <= 9 (exactly the 9 odd steps {1,3,...,17}, nullity 5 = trivial + ratio r_even/r_odd + opposite translations of the two 18-gons) and deformations of 2..9 retained classes are
   concyclic-preserving on large sets: (subsets_gp2.py) for EVERY subset of >= 2 classes with a nontrivial deformation, at least 90 (k=2,3), 504 (k=4), 6120 (k>=5, = 2*C(18,4), the two 18-gons) quadruples have
   concyclicity derivative identically 0 on the deformation space (so they stay concyclic to first order). Only a SINGLE retained class (nullity 37) has no forced concyclic quadruple. Hence to first order a
   general-position perturbation of the regular 36-gon keeps at most ONE full 36-cycle class, i.e. L <= ~1620 + small, far below 13481 (the 17 step classes cannot be partly kept: 9 would be needed, 14580).
   Also the 18 diameters (rho = 0, collinear with a) must be broken.
2. Numerics: greedy retention near the polygon (runreg.py: eps = 0.03 and 0.003, 2 seeds each, gp threshold 1e-8): L = 1470-1512, D = 70-72, largest class 6. No big class survives.
3. Not done (stated honestly): first-order analysis for retaining PARTIAL classes (subsets of chords); my randomized version (greedy_fo.py) was too slow and was stopped. Higher-order tangency to the concyclic locus is also not excluded by the first-order test.
Conclusion: the answer to "does a general-position perturbation of the 36-gon keep L above 13481" is no, with first-order proof for the full-class case and numerical evidence otherwise; L drops from 27540 to ~1.5-2.4k immediately.

## Reproduce
lib.py (rho, value), build.py (constraint-merging Gauss-Newton + GP check), relocate.py (point relocation to mirror-line intersections), build_c3.py, runreg.py, runtan.py, runfrom.py, jac36.py, subsets36.py,
subsets_gp2.py, fo.py (G36.npy regenerated by 'python3 fo.py', 34MB, not committed), verify.py, poorcheck.py (uses ../p10/t.py), export*.py. Logs: *.log.
