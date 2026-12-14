# Prover 9 notes: Erdos 827 n_five_le, poor-case target M <= 4661

Status: FAILED (no proof, no counterexample). Here is what was established.

## 1. Edge bound (rigorous, elementary; probably already known)
Fix the edge bc. For an apex x, R(bcx) = r means x lies on one of the two circles of radius r through b and c (mirror images across line bc).
No 4 points are concyclic, so each such circle has at most one apex. So every radius class on bc has at most 2 apexes.
In the coordinates b=-1, c=1, put t(x) = (|x|^2-1)/(2 Im x) (the centre (0,t) of circle bcx). Then x,y form a mirror pair iff t(x) = -t(y).
Hence M_bc <= floor(35/2) = 17 and M <= 666*17 = 11322 (Sord <= 22644). Prover 7's Steiner model attains this bound,
so it is the exact limit of incidence-only reasoning.

## 2. Configurations on a parabola (exact, verified numerically: research/p9/parabola.py)
X = {(t, t^2) : t in T}. Then no 3 points are collinear, X has 4 concyclic points iff 4 parameters sum to 0, and every
rectangular conic meets X in <= 4 points, so the POOR CASE IS AUTOMATIC.
Mirror relation: for the pair {x,y} and the edge {b,c},
   R(bcx)=R(bcy)  <=>  2bc + (x+y)(b+c) + x^2 + y^2 + 2 = 0  <=>  (2b+x+y)(2c+x+y) = -((x-y)^2 + 4).
(Derivation: arg((z-x)(z-y)) = arctan(z+x) + arctan(z+y) mod pi, then the tangent addition formula.)
So for each pair {x,y} the map b -> c is the elliptic involution of RP^1 that fixes
tau_xy = -(x+y)/2 + (i/2) sqrt((x-y)^2+4) in H^2 (a half-turn). Hence
   M = #{ ({x,y},{b,c}) : the geodesic bc passes through tau_xy },
which is a point-line incidence count in the Klein model (666 points and the 666 chords of T).
Integer searches:
 - With T = lambda*(K + alpha), alpha irrational and alpha^2 rational: solutions force B+C+X+Y = 0 and (B-C)^2-(X-Y)^2 = N.
   Each pair then gives at most 1 solution, so M <= 666.
 - With K in 5Z+1 (no 4-sum is 0) and t = lambda*k: the best found is M = 263 (D=142).
Parabola constructions are far below 4661.

## 3. Orthocentric 4-sets on xy=1 (combinatorial search)
For points t on xy=1: a 4-set is concyclic iff t1t2t3t4 = +1, and orthocentric iff the product is -1.
Every orthocentric 4-set adds up to 6 to M. With p pairs (t,-t) on the hyperbola, a zero-sum 4-set that contains one point
of a pair without its partner also yields a concyclic 4-set (swap the sign). So orthocentric 4-sets need singles,
and singles cost the H-term p*C(2p+q-2,2). A hill-climb over 12 slots (pairs or signed singles, exponents up to 16)
always returned the 12-pair hyperbola (2772) with 0 orthocentric sets.

## 4. Why a proof is out of reach with the suggested tools
- The per-centre arrangement bound at a centre with k_m = 1 is exactly the naive per-pair bound (166). This gives about 110k.
  For k_m >= 2 the line arrangement gives a bound per double point d: sum over lines through d of C(2a+b,2), with a+b <= 11.
  This is convex, so it is maximised by concentrating onto one line. Even then it does not beat the edge bound globally.
- The parabola reformulation shows that, even restricted to a conic, M is a Szemerédi-Trotter-type incidence count
  (666 points vs 666 lines). The general ST bound (about 2.5*666^{4/3} + 1332, roughly 16k) is weaker than the edge bound,
  so no off-the-shelf incidence theorem gives 4661.
- Any proof of M <= 4661 needs an Elekes-Szabo-type rigidity statement with explicit small constants at n = 37.
  I do not know such a result.
Recommendation: treat M <= 4661 as unproved. Prefer a route that uses the leaf's other hypotheses
(count/hull/energy/fan) together with geometry, or re-split the leaf.
