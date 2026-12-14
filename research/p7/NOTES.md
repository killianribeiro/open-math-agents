# Prover 7 notes: Erdos 827 n_five_le, poor-case leaf (R1.H3.R3.H1.R1.H2.R1.H3.R2.H2)

Target: Sord X <= 9323 (Sord = sum over edges B of ordered equal-radius pairs, = 2M) for 37 points in
general position and the poor case (centre-free subsets of rectangular conics <= 12).

## 1. Complex criterion (checked numerically, 2000+2000 random trials, 0 failures: crit.py)
Apexes x,y over edge bc, not concyclic:
  R(bcx) = R(bcy)  <=>  Im[ (b-x)(b-y) * conj((c-x)(c-y)) ] = 0.
So for a fixed apex pair {x,y}, put phi(z) = (z-x)(z-y). Then b ~ c iff phi(b), phi(c), 0 are collinear.
This is an equivalence relation on the other 35 points. Its classes are the members of the pencil of
rectangular conics centred at (x+y)/2 through x and y. So
  M = sum over pairs {x,y} of sum over classes of C(k,2) = sum over conics H of p_H * C(n_H - 2, 2)
(agrees with Prover 4).

## 2. Single-centre model (exact)
Centre 0, with u = w^2: the rectangular conics centred at 0 become lines in the u-plane, and an antipodal
pair becomes a double u-point. With q antipodal pairs, M_0 = sum over lines of k(k-1)(2k-3), where
k = #double u-points on the line and k <= 12 by the poor case.
Best found: 18 pairs with a 12-line and a 7-line sharing a u-point, plus one extra point on the 7-line.
That gives M = 3450 (Sord = 6900), verified numerically in centred.py: gp True, M 3450.
Other examples:
- 24 symmetric points on one hyperbola: 2772.
- 24 + 13 on two hyperbolas: 3102 (concentric: 3246).
- Random points: 0.
All are below 4661. (The 24-point geometric-progression set gives 4530, but it is not in general
position: it has 307 concyclic quadruples. After perturbation it gives 2772.)

## 3. Refutation of the incidence-only route
Abstract model: a large set of STS(37) (Lu/Teirlinck; it exists for v = 37). It splits K_37^(3) into
35 disjoint STS. Pairing them gives 17 twofold triple systems plus 1 STS, and each one is coloured
as one radius. Then:
- every edge has exactly 17 equal-radius apex pairs, so E(B) = 34, Def' = 0 and Sord = 22644 (the maximum);
- at each vertex, the 17 classes are 2-regular graphs of size 36 and one class has size 18;
- N = 37*(17*36*35 + 18*17) = 803862, so the fan bound is met with EQUALITY;
- the count holds (EX = 37*(17*36*24 + 18*6) >= 23310), energy holds since N >= 778554, and two dense radii exist;
- every combinatorial / incidence constraint holds: <=2 apexes per edge and radius, max degree 2 per class,
  K_{2,3}-freeness of equal-radius circles (t_r <= 444 is attained), 5 points on <=1 conic, and Bezout
  (each mirror 4-set may sit on its own 4-point conic).
So no bound that uses only incidence / KST / Bezout / unit-circle facts can give Sord <= 9323.
A proof must use real algebraic rigidity, such as realisability of the radius function (Elekes-Szabo type).
The only extra combinatorial constraint found is transitivity of the pencil relation b~c for fixed {x,y};
whether the design can satisfy it is untested.
