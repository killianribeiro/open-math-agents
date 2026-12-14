# Prover 25: how many Hamiltonian radius classes fit at one vertex? (small analogues, H3 of prover 16's split)

STATUS: PARTIAL. H3 is not proved. One new sorry-free Lean theorem (n = 5 case), plus numerics for odd n = 7..13 and even n = 6, 8, 10, 12.
New finding: for odd n, two Hamiltonian classes come in 1-parameter families with a FIXED radius ratio (n = 9: exactly 2).
These are excess solutions, beyond what the dimension count predicts. Triples were never found.

Setup (a = 0, class 1 normalised to r = 1): class 1 = chord chain o_k on the unit circle, x_k = o_k + o_{k+1}.
For odd n, another Hamiltonian class with cyclic order s has its centres FORCED: c_j = (1/2) sum_i (-1)^i x_{s(j+i)} (prover 23).
So the class exists iff |c_j| is independent of j. That gives n-1 equations on the n-1 angles, a square system (odd.py).
For even n, c_0 is free, with closure plus |c_j| = |c_0| (even.py). Inverted picture (lib.py/fast.py): a class is a polygon on Y
whose side lines are all tangent to one circle about O. GP checks use all triples and quadruples of {a} ∪ Y (lib.gpmeas: min |sin|,
normalised lifted det). "conv" means equation residual < 1e-10. "GP" means also min sin, min conc > 1e-4 (odd.py), or > delta/2 (pen.py/even.py), and distinct radii.

## Lean: research/Erdos827.n_five_le.prover25_pentagram.lean (namespace OMA.Prover25_827)
Compiled with lake env lean. Axioms: [propext, Classical.choice, Quot.sound]. No sorry, no native_decide.
- key: for unit u,v,p,q, ‖u+p-v‖ = ‖q+v-u‖ ⇒ (u-v)(p+q)(uv-pq) = 0.
- parallel: hence uv = pq unless u = v or p+q = 0 (chord o_k o_{k+3} ∥ chord o_{k+1} o_{k+2}).
- shift: a·d = b·c and units ⇒ a·conj b = c·conj d.
- pentagram_forces_equidistant: o0..o4 units, pentagram centres c0..c4 (c_j + c_{j+1} = x_{2j}, ‖c_j‖ = r').
  Nondegenerate means every x_k ≠ 0 (a point = a) and o_k ≠ o_{k+3} (two points coincide).
  Conclusion: ‖x_0‖ = ‖x_1‖ = ... = ‖x_4‖, i.e. all 5 points lie on one circle centred at a, so 4 are concyclic.
  Paper proof: |f_k| = |f_{k+2}| ⇔ parallel chords ⇒ q_k := o_k conj o_{k+1} satisfies q_k = q_{k+2}. Since 2 generates Z/5, all
  q_k are equal (the o's form a regular pentagon) and |x_k|^2 = 2 + 2 Re q_k. Hence **t(5) = 1** (combinatorial max 2).

## Table: max number t(n) of Hamiltonian classes at a in general position (numerical unless stated)
| n | comb. max | t(n) | evidence |
|---|---|---|---|
| 5 | 2 | 1 (PROVED, Lean) | pentagram forces a regular pentagon about a |
| 6 | 2 | 1? | order (0,2,4,1,5,3): 64 penalised runs, best residual 1.7e-4, no GP solution (inconclusive) |
| 7 | 3 | 1 | steps 2, 3: ~20k LM runs each, all solutions degenerate (r'=1, points coincide). 3 random orders (pen): none. Triple: none |
| 8 | 3 | 2 | step 3: isolated GP solutions, radii 1.57/1.35/1.26 (even.py). Triple (random decomposition): none in 29 runs |
| 9 | 4 | 2 | step 2: 415 GP solutions on a 1-parameter family (Jacobian nullity 1), r'/r = 2.000000000000 EXACTLY; step 4: r'/r = 1/2. Triple {1,2,4}: 18.9k runs, all degenerate |
| 10 | 4 | ≥2 | step 3: GP solutions (radii 1.16/1.28/1.51) |
| 11 | 5 | 2 | step 2: 1708 GP solutions, a 1-param family with r'/r = 1.361103080529 (candidate root of x^3-4x^2+8x-6). Step 5: 0.734698 = reciprocal. Steps 3, 4: only degenerate. Triple {1,2,5}: none (14.5k) |
| 12 | 5 | ≥2 | prover 23 (step 5). My triple run (steps 5,7) is weak: 8 runs, none |
| 13 | 6 | 2 | step 2: 1369 GP solutions, r'/r = 1.196839403417 (family, nullity 1). Step 6: 3 marginal solutions (GP margin 3e-4), r' = 0.30643. Steps 3, 4, 5: degenerate only. Triples {2,4}, {2,6}: none |
Prover 24 independently found no GP solutions for {1,3,5}/{1,3,5,7} triples at n = 36. Pattern: t(n) = 1 for n ≤ 7 (n = 6 unclear) and t(n) = 2 for 8 ≤ n ≤ 13.
3 was never observed.

## Mechanism
1. n = 5 (proved): "equal centre norms" factor into PARALLEL-CHORD relations o_k o_{k+3} = o_{k+1} o_{k+2}. Their consistency around Z/5
   forces an arithmetic progression of angles, i.e. concyclic points about a. For n = 7 step 2, two of the six difference equations factor the same way
   (factor.py: (z1+1)(z1-z3 z5)(z3-z5), (z1-z3)(z5+z6)(z1 z3-z5 z6)). The others do not factor, but numerically every solution is degenerate.
2. Odd n ≥ 9: the square system for a pair is NOT generic. Real GP solutions form curves (nullity 1) on which the radius ratio
   ρ_n(s) = r_s / r_1 is CONSTANT (n=9: 2 and 1/2; n=11: 1.3611 and 1/1.3611; n=13: 1.19684). Relabelling x_i -> x_{s i} maps the pair (1, s) to
   (s, s^2), so a triple {1, s, s^2} needs ρ(s)^2 = ρ(s^2). At n = 9: ρ(2)^2 = 4 but ρ(4) = 1/2, so {1,2,4} is impossible IF the ratio is rigid.
   That is consistent with no triple ever being found. Conjecture (ratio rigidity): every GP pair of Hamiltonian classes on an odd n-set has radius
   ratio among finitely many algebraic numbers ρ_n(s). Unproved: n = 13 step 6 gave a second value (0.306, marginal).
3. Even n: the pair system is square with isolated solutions (radius varies by solution). No excess family was seen. Triples are overdetermined by n-1
   and none was found (here at n = 8, 12; prover 24 at n = 36).
Implication for H3: the small cases support "at most 2 near-Hamiltonian classes per vertex in GP", far below the ~9 needed (prover 19/20).
Prover 20 notes that failure only needs ~5 classes of size ≥ 19, so the open analogue is long PATHS, not cycles. I ran a short path test (below), and it is INCONCLUSIVE.

## Path test (paths.py, added late; inconclusive)
Class 1 is a Hamiltonian cycle. Classes 2 and 3 are paths with n-2 edges on n-1 of the points, given by orders from mkpaths.py, with centres c_0 free and |c_j| = |c_0| for j = 1..n-1.
Runs used the trf solver with GP penalty (delta 1e-3) for 600 s: n=8 (91 runs), n=9 (2 orders, 76 each), n=10 (61). Every run gave 0 GP solutions, with best residual 3e-3 to 1e-2 at the GP boundary.
BUT the n=9 control (cycle plus ONE 7-edge path, underdetermined by 2, so solutions should exist) also gave 0 in 44 runs (best 2.8e-3).
The penalised solver is therefore too weak for paths, and these runs say nothing. A path version should use the exact-centre parametrisation with a better (Newton-on-manifold) solver.

## Files
lib.py (gpmeas), fast.py, ham.py/ham2.py (inverted-plane general solver; slow, superseded), odd.py (odd-n exact-centre LM),
pen.py (odd-n with GP penalties), even.py (even n), factor.py (sympy factorisation of centre-norm differences), grob5.py (n=5 Gröbner: not 0-dim,
degenerate components), verify9.py/insp9.py (independent circumradius check of the n=9 family: class radii spread ≤ 8e-15; nullity), logs *.log, odd_*.json.
