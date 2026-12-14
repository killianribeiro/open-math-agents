# Prover 4: mirror pairs on shared edges (Erdos 827 leaf H2)

Compiled: research/Erdos827.n_five_le.prover4_mirror.lean (no sorry), namespace OMA.Erdos827Mirror.
- centres_add: two distinct radius-r centres through chord bc satisfy o1 + o2 = b + c.
- mirror_or_same / onCircle_mirror: equal radius on a shared chord means same circle, or b+c-y lies on circle(b,c,x).
- mirror_factor (exact ring identity): with apexes x, -x, cleared R^2(bcx) - R^2(bc(-x)) = rectConic * concyc.
  So a mirror pair means x and y are symmetric about the centre of a rectangular conic through b, c, x, y.
- energy_fan_contra / count_fan_contra / class_ratio: numeric target.

Numeric target: Def = 22644 - 2M (M = mirror pairs; per edge, radius classes have at most 2 apexes, so at most 17 pairs), D4 <= M.
Energy + fan then give Def <= 13320. So the leaf follows from **M <= 4661**. The count route with 35EX <= 24N gives the weaker M <= 3405 target.
Examples: hyperbola 37 points (rich): M = 10710. Poor-case-eligible 24 points (12 +/- pairs on xy=1) plus 13 points on a second rectangular hyperbola: M = 3102. Random sets: M = 0.
Still to formalise: Def = 22644 - 2M, D4 <= M, and the geometric bound M <= 4661 in the poor case (an incidence bound over rectangular conics: M = sum over conics H of p_H * C(n_H - 2, 2), with p_H + q_H <= 12).
