# Prover 1 (structural / inversion approach): numerical findings, 2026-12-14

Question: does a vertex a with two dense radius classes r != s (>= 13 chords each) force many points
onto a rectangular conic (contradicting the no-rich-conic hypothesis, <= 12)?

Answer: NO. The dense-radii hypothesis carries no conic information at all.

Inversion picture (verified): invert about a (x -> x/|x|^2). A triangle abc has circumradius r iff
b', c' lie on one tangent line of the circle K_r of radius 1/(2r) about a. The radius-r chords at a form a
graph of max degree 2 (paths/cycles = a polygon circumscribed about K_r). Any choice of tangent
lines gives such a polygon, so the fans are free objects.

Experiment 1 (scratch_p1_disjoint.py): two disjoint circumscribed open polygons (15 tangent lines each,
about K_1 and K_{1.7}), inverted back, plus 8 random points. 37 points, general position
(min |collinear det| 5.5e-4, min |concyclic det| 3.1e-5), radius classes at a: r=1 (13 chords),
s=1.7 (13 chords). Max points on any rectangular conic: 4 (generic).

Experiment 2 (scratch_p1_shared.py): both fans on the SAME 14 points: the r-chords are the path
v1..v14 circumscribed about K_r, the s-chords are v_i v_{i+2} (i=1..12) plus v1 v14, all tangent to one
circle K_s (solved by Gauss-Newton, 13 equations in 16 unknowns, residual < 1e-13). Plus 22 random
points. r=1, s=1.0559, 13 chords each, general position, max points on any rectangular conic: 4.

Consequence: any proof of the leaf H2 must use the counting hypotheses (count/hull/energy/fan) or the
negated goal (every 5-subset has a radius repetition) in an essential way; a lemma of the form
"two dense radii + no rich conic => contradiction" is false. The hyperbola y=1/x is just one of many
configurations with dense fans.
