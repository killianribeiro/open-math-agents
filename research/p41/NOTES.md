# Prover 41: R1.H2, joint par/orth resources and two-matching rigidity

STATUS: PARTIAL. R1.H2 is not closed. Two sorry-free Lean files: prover41_joint.lean (orth/par side lemmas) and
prover41_corner.lean (the two-matching corner count). There are also negative findings about joint counting.

## Lean: research/Erdos827.n_five_le.prover41_joint.lean (namespace OMA.Erdos827P41)
This is prover 32's file verbatim plus a P41 addendum. lake env lean: rc 0 (p41/compile.log, 07:46 KST). It has no sorry,
and the axioms are propext, Classical.choice and Quot.sound.
- Cross x y b c := (x0-y0)(b1-c1) - (x1-y1)(b0-c0).
- lagrange: |x-y|²·|b-c|² = dot² + Cross².
- **perp_not_parallel**: x ≠ y, b ≠ c, Perp x y b c ⇒ Cross x y b c ≠ 0.
- **orth_no_parallel**: in an orthocentric 4-set, no two complementary segments are parallel (for all 3 pairings).
- **par_sides_parallel**: p + r = q + s ⇒ Cross p q r s = 0.
So, in the double count over unordered pairs of disjoint segments, parallelograms (2 parallel side-pairs each) and
orthocentric sets (3 perpendicular pairs each) use disjoint resources, and each pair of segments belongs to at most one 4-set.

## Corner count: research/Erdos827.n_five_le.prover41_corner.lean (VERIFIED in Lean)
This is a standalone file that copies P27's NoAP3 definition verbatim. lake env lean: rc 0 in 100 s, with no errors and no sorry
(p41/mini.log). Axioms: propext, Classical.choice, Quot.sound. Theorems: not_both_partners, corner_count
(2|cov v ∩ cov w| ≤ |X| + |corners|), and corner_count' (2(|cov v| + |cov w|) ≤ 3|X| + |corners|), for NoAP3 X with v ≠ w and v ≠ -w.
The earlier timeouts happened because the box was under heavy load (load average 59) and a test header was malformed. They were not proof problems.
The step corners → t_{v±w} below is paper only.
Setup: X has no 3-AP, v ≠ ±w, cov(u) = {x ∈ X : x ± u ∈ X} (|cov u| = 2 t_u), D = cov v ∩ cov w, and
corner = x ∈ X with x+a, x+b, x+a+b ∈ X for some a = ±v, b = ±w.
- not_both_partners: let x ∈ D be a non-corner with v-partner x+a and w-partner x+b. Then they are not both in D:
  otherwise x+a-b, x+b-a ∈ X, and x is their midpoint, a 3-AP.
- Injection D \ corners → X \ D, x ↦ (v-partner unless it lies in D, else w-partner). It is injective because two
  same-type partners at one z form a 3-AP, and mixed types would put z in D. Hence 2|D| ≤ |X| + |corners|, and
  **|corners| ≥ 4 t_v + 4 t_w - 3|X|**.
- Each corner is a vertex of a v,w-parallelogram {x, x+a, x+b, x+a+b}, whose diagonals have difference ±(v+w) and ±(v-w).
  So 2(t_{v+w} + t_{v-w}) ≥ |corners| ≥ 4t_v + 4t_w - 111 for |X| = 37.
  Example: t_v = t_w = 18 forces t_{v+w} + t_{v-w} ≥ 17; t_v = t_w = 16 forces ≥ 9 (the cube has 16 = 8 + 8).
- Structure behind it (paper): the union of two translation matchings is a disjoint union of 4-cycles (parallelograms)
  and paths with ≤ 3 edges. A 4-step alternating walk always creates a 3-AP.
Use: large difference multiplicities propagate to v ± w, and these eat into Σ t = 666. This is the first rigidity statement
that could push #par below the trivial 2830, but turning it into a global bound needs a weighting that handles
coincidences v+w = v'+w'. Not done.

## Negative / false shortcuts (checked on paper)
- **Separate bounds cannot close R1.H2 even in principle**: the best proved bound 2·par ≤ 5660 already exceeds 4661.
  Any joint argument must in particular prove par ≤ 2330, i.e. an additive-energy improvement
  Σ_v t_v² ≤ 9986 versus the trivial 11988 from t_v ≤ 18. So a "joint" argument is really a par (energy) theorem plus coupling.
- Per-pair joint count: for a pair {a,c}, its translates (parallelogram sides) form a matching T and its perpendicular
  complements form a matching O. T ∪ O has max degree 2 on 35 points, so |T| + |O| ≤ 35, which is no better than 17 + 17.
  Per-pair coupling of par and orth gives nothing (4par + 6orth ≤ 666·34).
- Direction-group count: grouping directions d with d⊥ (≤ 36 segments per group) gives 2par + 3orth ≤ Σ C(M_g,2) ≤ 11655.
  That is WORSE than the separate bounds (5660 + 5661).
