# Prover 16 (splitter): per-vertex reduction of the poor-case leaf

Reduction: reductions/Erdos827.erdos_827.variants.n_five_le.R1.H3.R3.H1.R1.H2.R1.H3.R2.H2.R2.lean
- H1 edge fibre (proof: proofs/...R2.H2.R2.H1.lean, prover 3's proof reused), H2 charging (proofs/...R2.H2.R2.H2.lean, prover 3's).
- H3 OPEN: poor case + Def' <= 13320 + hull + two dense radii + no rainbow 5-set  =>  for every vertex a,
  2*EX_a + 21*S_a <= 26963, where EX_a = sum_{T ∋ a} (m_a(T) - 12)^+ and S_a = sum_{B ∋ a} pairCount(B).
- Glue (sorry-free, in main): sum_a S_a = 2*Sord (pair_double_count), count => 2EX + 42 Sord >= 997668 > 37*26963.

In terms of the radius classes at a (class graph = paths + cycles, k edges, P path components, d2 = k - P):
  L(a) := EX_a + 21*d2sum = (Lean quantity)/2, threshold 13481.
  sum_classes [k(k-12)^+ + 21(k - P)] <= 13481. Since sum k = 630, L <= 13230 + sum k(k-12)^+ - 21 sum P.
  Reflection parity: the two tangents from b to a circle centred at a (inverted plane) are mirror images across line ab;
  35 is odd so each b is an endpoint in some class: sum P >= 18. So H3 can only fail at a vertex with EX_a >= 630.
Numerics (research/p16/local.py, tangent.py), max over vertices of L(a):
  cs3450 6363, mid3409 6762, cube 2079, build_* <= 798, one full tangent-36-cycle class at a: 1620. Threshold 13481.
Generic dimension count: 70 local dof; a class of size k costs k-1 conditions, so >= 560 classes, sum P large.
Failure needs Poncelet-type structure (many concentric circles each with a closed tangent cycle through the same 36
inverted points), e.g. the regular 36-gon (L = 27540) which violates no-4-concyclic.
