# Prover 19: bounding D (mirror pairs at a vertex) for H3 of prover 16's split

STATUS: PARTIAL. H3 is not proved, and no D bound below the known D ≤ 612 was obtained. One new sorry-free Lean
lemma, plus an analysis of why curve-counting cannot bound D and what the real crux is.

## Lean: research/Erdos827.n_five_le.prover19_poor24.lean (namespace OMA.Erdos827P19)
- Poor X: the poor-case hypothesis copied verbatim from H3.
- rconic_card_le_24: Poor X -> (A,B) ≠ 0 -> S ⊆ X on the rectangular conic A(x²-y²)+2Bxy+Dx+Ey+F=0 -> |S| ≤ 24.
  Proof: split S by a lexicographic half-plane through the centre (2K p0 < α, or 2K p0 = α and 2K p1 ≤ β, with
  K = A²+B², α = -(AD+BE), β = AE-BD). Neither half contains a distinct symmetric pair, so each half has ≤ 12 points.
  Axioms: propext, Classical.choice, Quot.sound. No sorry, no native_decide. Compiled with lake env lean.

## The cubic / hyperbola picture (a = origin, original plane, complex coordinates)
- Mirror at y for {x,z} (R(a y x) = R(a y z), not concyclic) <=> Im[x z (ȳ - x̄)(ȳ - z̄)] = 0. This is a
  RECTANGULAR HYPERBOLA H_xz through a, x, z, CENTRED AT (x+z)/2: expanding gives Im(q ȳ²) - Im(q(x̄+z̄) ȳ) = 0
  with q = xz, centre c̄ = (x̄+z̄)/2. Prover 11's mirror_rect_conic (edge {a,y}, apexes x,z) is the Lean form.
  In the inverted plane this is the circular cubic Im(xz ȳ²) = |y|² Im((x+z) ȳ) through O, x, z that prover 18
  suggested. Inversion turns it into the conic.
- D = Σ_{pairs {x,z}} n_xz with n_xz = |Y ∩ H_xz \ {x,z}|. Group by hyperbola H with m_H points of Y and p_H
  symmetric pairs (about its centre): D = Σ_H p_H (m_H - 2). With rconic_card_le_24 we get m_H ≤ 23, n_xz ≤ 21 and
  p_H ≤ 11 (orbit count m_H + 1 - p_H - ε ≤ 12).
- For fixed y, w ∈ Y, the pairs {x,z} with y, w ∈ H_xz have midpoint on the NINE-POINT CIRCLE of triangle a y w
  (the centres of rectangular hyperbolas through a, y, w). x determines the hyperbola (unique rectangular conic
  through 4 non-orthocentric, non-concyclic points), so at most one pair per x.

## Why curve-point counting CANNOT give D ≤ 560
D ≤ 612 = 36·17 (parity) already means an average of 612/630 < 1 point per curve H_xz. Any per-curve upper bound
(Bézout, ≤ 24 per conic, KST via two conics through a sharing ≤ 3 more points) is ≥ 1 per curve, so it is weaker
than the trivial bound. Equivalently, D = 630 - ΣP (ΣP = number of path components over the radius classes, and
Σ_y u_y = 2ΣP where u_y = number of partners unpaired at y). D ≤ 560 <=> ΣP ≥ 70 <=> at least 140 ordered
"unpaired" pairs (y,x). This is a LOWER bound on non-incidences, which needs rigidity, not Bézout.

## D alone is not enough
Trivially EX ≤ 14796 (17 classes of 36 + one of 18, from k ≤ 36, Σk = 630). With L = Σ_c [k(k-12)^+ + 21(k - P_c)]:
H3 fails at a <=> Σ_c k_c(k_c - 12)^+ ≥ 252 + 21·ΣP. So failure needs BOTH big classes and few path components,
i.e. roughly ≥ 9 classes that are 2-regular (cycles) on almost all 36 points. A pure D bound must be ≤ 13481/21 - EX/21.
With no EX bound, nothing below D ≤ (13481 - 14796)/21 < 0 suffices on its own. A JOINT statement is needed.

## Chord-chain picture of a class (useful for rigidity)
Class r at a = midpoints of a chain of chords of the circle C(a,r): x = o + o' - a with |o-a| = |o'-a| = r, so
(a+x)/2 is the midpoint of chord oo'. For each x and r the chord is UNIQUE (perpendicular to a(a+x)/2, half-length
sqrt(r² - |x-a|²/4)). Two points are adjacent in class r iff their chords share an endpoint. A 36-cycle class =
closed 36-gon inscribed in C(a,r) whose edge midpoints are exactly (a+Y)/2. Equal-length chords have midpoints
on one circle centred at a, so at most 3 chords of each length per class (no 4 concyclic). Even cycle: alternating
sum of the points = 0 (prover 13, alt_sum_even_cycle).

## Suggested crux for the next prover
Prove that at most ~8 radii r admit a closed inscribed polygon in C(a,r) with edge-midpoint set ⊆ (a+Y)/2 covering
≥ ~30 points (or a weighted version: Σ_c k_c(k_c-12)^+ < 252 + 21ΣP). Generic count: one 36-cycle costs 35 conditions
on 70 dof, so expect ≤ 2. The proof must use non-genericity carefully: the regular 36-gon around a attains 17
Hamiltonian classes but has all points concyclic.
