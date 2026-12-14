# Prover 37: Lean link "actual radius classes → E" (Goal A) and the remaining budget (Goal B)
Leaf H3 at a, poor case (D ≥ 250), Erdos827.erdos_827.variants.n_five_le. Base 39dd2ffc648.

STATUS: Goal A DONE (Lean, sorry-free, no native_decide). Goal B NOT achieved: H3 is now reduced in Lean to the
purely combinatorial inequality **27·E4 + 21·D ≤ 13481** (E4 = 4E, E = Σ_{classes k≥13} (k − 1 − 3q)), but no
rigorous bound on E (merges) exists; reasons below. All known poor configurations satisfy it (max 9138).

## Lean: research/Erdos827.n_five_le.prover37_link.lean (namespace OMA.Erdos827P37)
Lines 1-1435: verbatim copy of prover36_cycles.lean, namespace OMA.Erdos827P36 → OMA.Erdos827P37 (sed).
Appended (also in p37/append37.lean.txt). Compiled from .oma/formal-conjectures with lake env lean: exit 0, no errors
(p37/compile.log). #print axioms: all new theorems [propext, Classical.choice, Quot.sound]
(class_excess_le_27: [propext, Quot.sound]). No sorry, no native_decide (grep clean).

Definitions (combinatorial, on the real classes cls X a T0):
- Cyc4 C a T :⇔ ∃ x y x' y', T = {a,x,y} ∧ {a,x',y} ∈ C ∧ {a,x',y'} ∈ C ∧ {a,x,y'} ∈ C ∧ x ≠ x' ∧ y ≠ y'
  (T is an edge of a 4-cycle x–y–x'–y' of the class graph).
- F4 C a = #{T ∈ C | Cyc4 C a T};  E4c C a = 4|C| − 4 − 3·F4 C a  (ℕ subtraction).
- classes X a = image of cls X a over the triples at a;  E4 X a = Σ_{C ∈ classes, 13 ≤ |C|} E4c C a.
  Since 4-cycle components are disjoint with 4 edges each, F4 = 4q and E4c = 4(k − 1 − 3q) = 4(q + e − 1)
  (E4c_eq_of). P36's E_c = (components − 1) + (degree-2 vertices outside 4-cycles) = (q+e−1) + (#cycle components of
  length ≠ 4) ≥ E4c/4, so the Lean statement is the P36 link in a STRONGER form.
Theorems:
- F4_le_card : F4 C a ≤ C.card.
- E4c_eq_of : F4 C a = 4q → |C| = 4q + e → 1 ≤ q + e → E4c C a = 4(q + e − 1).
- class_excess_le_27 (k F : ℕ) : k ≤ 36 → 13 ≤ k → F ≤ k → k(k−12) ≤ 27(4k − 4 − 3F).  (k² − 39k + 108 ≤ 0 on [3,36]).
- cls_excess_le_E4c : X.card = 37, GP, a ∈ X, T0.card = 3, 13 ≤ |cls X a T0| ⇒
  |cls X a T0|·(|cls X a T0| − 12) ≤ 27·E4c (cls X a T0) a.   (per-class bound, real classes)
- fiber_sum : the EX-summand over the fibre of a class C equals |C|(|C| − 12).
- **EX_le_27_E4** : X.card = 37, GP, a ∈ X ⇒ EX X a ≤ 27·E4 X a   (i.e. EX ≤ 108·E for real classes).
- **H3_at_of_E4** : 54·E4 X a + 21·S X a ≤ 26963 ⇒ verbatim H3 conclusion at a. In D terms: 27·E4 + 21·D ≤ 13481,
  i.e. 108·E + 21·D ≤ 13481.
- H3_at_of_rank_budget' : E4 X a ≤ 4E, E + c ≤ 90, S X a ≤ 14c ⇒ H3 (P36's reduction with hEX discharged).
- ne_of_card3, no_four (NoFourConcyclic helper).
- **cyc4_parallelogram_conic** : GP, T0.card = 3, T ∈ cls X a T0, Cyc4 (cls X a T0) a T ⇒ ∃ x y x' y', T = {a,x,y},
  x ≠ x', y ≠ y', x + x' = y + y', and a, x, x', y, y' lie on one rectangular conic A(p0²−p1²)+2B p0p1+Dp0+Ep1+F = 0
  (A≠0 ∨ B≠0) on which {x,x'} and {y,y'} are centre-symmetric (exact P34 format). Uses radius_unique, NoFourConcyclic,
  P34's four_cycle_parallelogram_conic.

Honest remark on Goal A: the per-class bound needs ONLY k ≤ 36 (deg ≤ 2 via three_insert_impossible, through
cls_card_le_36) and F4 ≤ k. The path/cycle structure and even_cycle_alt_sum are not needed for EX ≤ 108·E;
they only matter for interpreting E (cyc4_parallelogram_conic ties the 4-cycle edges to conic pairs).

## Numerics (p37/census37.py → census37.log; an34 loader, 40-digit files from p30/p31/p33 etc.)
| config | D | EX | E = E4/4 | P36 E_big | 27E4 + 21D (≤ 13481) | EX + 21D |
| poor_3big_30_30_22 | 322 | 1300 | 22 | 22 | 9138 | 8062 |
| poor_26_20_20 | 322 | 684 | 21 | 21 | 9030 | 7446 |
| poor_3big_22_22_20 | 322 | 600 | 19 | 19 | 8814 | 7362 |
| poor_30_28 | 322 | 988 | 17 | 17 | 8598 | 7750 |
| poor_24_D322 | 320 | 288 | 8 | 8 | 7584 | 7008 |
| p31_c20 | 297 | 160 | 4 | 4 | 6669 | 6397 |
| p31_merge4 | 322 | 64 | 3 | 3 | 7086 | 6826 |
| rec33_D351 / D349 / D346 | 351/349/340 | 0 | 0 | 0 | 7371/7329/7140 | same |
E4/4 = P36's E_big in every file (no cycle components of length ≠ 4 in big classes). Margin ≥ 4343 in all known
poor configurations. (Older p24/p28 files, e.g. mb_cont_7 / third_s7_d50, load with D/EX different from their own
notes under this loader; ignore those rows in census37.log, they are not poor anyway.)
Budget table from H3_at_of_E4 (E ≤ (13481 − 21D)/108): D 250 → E ≤ 76.2; D 322 → 62.2; D 351 → 56.6;
D 400 → 47.1; D 500 → 27.6; D 612 → 5.8.

## Goal B: why no rigorous "E + c ≤ 90, c ≥ D/7" (or any E-bound) was obtained
1. c (rank of the incidence equations) is not a combinatorial quantity of X; "E + c ≤ 70 (+slack)" is a transversality
   claim: the merge equations, the non-conic incidences and the conic incidences are jointly independent at the
   configuration. This is FALSE in general for incidences (P31/P34: a rectangular conic with p symmetric pairs gives
   C(p,2) four-cycles = 4·C(p,2) incidences at the cost of ~p + 3 conditions; rec33_D351 has 351 incidences at rank 70).
   So any rigorous version must prove that merges are NOT among the "free" (dependent) equations for every real
   configuration, including special ones. No local/Jacobian argument gives this; it would need an algebraic
   classification of the degenerate loci (or a Bezout/incidence bound with explicit constants at n = 37), far beyond
   what is formalised.
2. Pure counting from all proved constraints cannot close H3 (explicit): the relaxation
   {k_c ≤ 36, 4q_c ≤ k_c, Σ_c 4q_c ≤ D ≤ 612, 4-cycles vertex-disjoint in a class} admits 17 classes of 9 disjoint
   4-cycles: E = 17·8 = 136, D = 612, EX = 17·864 = 14688, EX + 21D = 27540 > 13481. Even assuming D ≤ 351 and
   Q4 ≤ 83 (both unproved, best known), 9 classes of 9 four-cycles give EX + 21D = 7776 + 7371 = 15147 > 13481.
   The proved conic facts (p_H ≤ 11, p_H(m_H−2) ≤ 231, ≤ 3 common points, pairing exclusivity) bound 4-cycles per conic,
   not how many classes share them (P36 template count: L ≈ 13.5k). So E must be bounded by geometry, not counting.
3. Useful geometric reformulation (pen and paper, not formalised): with a = 0, for radius r every y ∈ X\{a} with
   |y| ≤ 2r gives a chord {o, y − o} of the circle C_r = {|o| = r} (the two centres of radius-r circles through 0, y).
   The class graph of radius r is the "shared-endpoint" graph of these 36 chords; GP ⇔ no endpoint used by 3 chords.
   A 4-cycle = inscribed quadrilateral o1o2o3o4 with X ∋ o1+o2, o2+o3, o3+o4, o4+o1 (a parallelogram, centre
   (o1+o2+o3+o4)/2 = centre of the conic). A merge in class r = two disjoint inscribed polygons on the same C_r.
   Also (classical, Feuerbach for rectangular hyperbolas): for a 4-cycle on conic H with centre c, R(a,x,y) = R(a*,x,y),
   a* = 2c − a. Bounding E means bounding how many radii r carry ≥ 2 inscribed quadrilaterals whose edge-sums lie in X.
   I found no argument that bounds this without dof counting.

## Claims checked
- P36 "k(k−12)^+ ≤ 108·E_c per class, E_c = (components − 1) + deg-2 vertices outside 4-cycles": TRUE, now Lean
  (stronger form, E4c/4 ≤ E_c), and it needs only k ≤ 36.
- P36 "Q4 ≤ D/4": TRUE (each 4-cycle vertex is a degree-2 incidence of its class; 4-cycles in one class are disjoint).
  Not formalised.
- No new false claims found; the rank-budget route remains heuristic.

## Remaining gap (cleanest form, Lean-ready)
At a with D ≥ 250 in the poor case prove   **108·E + 21·D ≤ 13481**,   E = Σ_{radius classes k ≥ 13} (k − 1 − 3q)
(q = # 4-cycle components; Lean: 54·E4 X a + 21·S X a ≤ 26963 ⇒ H3 via H3_at_of_E4). Known max LHS 9138.
Sufficient: (D ≤ 351 ∧ E ≤ 56), (D ≤ 400 ∧ E ≤ 47), (D ≤ 500 ∧ E ≤ 27). Needs a rigidity theorem on merges.

## Files
append37.lean.txt (appended Lean), compile.log, census37.py, census37.log.
