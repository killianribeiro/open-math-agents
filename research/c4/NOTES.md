# C4 (credit/potential accounting) — status: PARTIAL (leaf assessed Collatz-hard)

Files (both compile sorry-free; axioms: propext, Classical.choice, Quot.sound only):
- c4_lemmas.lean   — core lemmas (collatzStep copied verbatim from FormalConjectures/Wikipedia/CollatzConjecture.lean; olean not built locally)
- c4_sandwich.lean — c4_lemmas + verbatim copy of leaf H2 + the two sandwich theorems + #print axioms
Compile: cd /workspace/open-math-agents/.oma/formal-conjectures && lake env lean <abs path>

Theorems (namespace C4):
- tail_of_reaches_one: (∃k, collatzStep^[k] x = 1) → ∃ m, 27m+10 ≤ 44·E x m   (1→4→2 cycle earns +7/lap)
- invariant: while all orbit values ≥ N:  N^O·2^E·x_m ≤ (3N+1)^O·x
- key_ineq: n ≥ 1000 → (3n+1)^17 < 2^27·n^17
- drop_of_score: n ≥ 1000, 2y ≤ 3n+1, 27m+10 ≤ 44·E y m → ∃ i ≤ m, collatzStep^[i] y < n
- stopping_of_tail: odd n ≥ 1000 + H2-conclusion for n → ∃ t, collatzStep^[t] n < n
- tail_of_collatz: odd n > 1 whose orbit reaches 1 → H2-conclusion for n
- H2_implies_stopping: H2 → every eligible n (≥32768, residue filters) has finite stopping time
- collatz_implies_H2: Collatz conjecture → H2

Assessment: Collatz ⟹ H2 ⟹ "every eligible n has finite stopping time". The latter is open
(e.g. it contains all n ≡ 27 mod 1024, n%3≠2, n ≥ 32768). H2 is NOT true for trivial reasons:
the long even run (power of 2) only happens if the orbit reaches 1, which is Collatz itself.
Score threshold 27/44 even-density ⇔ E/O ≥ 27/17 = 1.5882 > log2 3 = 1.58496, i.e. net descent.
Forced evens (each odd step of collatzStep is followed by an even) give only E ≥ O ⇒ 22m < 27m;
the remaining ≈0.588·O "free" evens are exactly the descent condition, no 2-/3-adic argument
can supply them uniformly. Hard family n = 2^k·u − 1: x=(3n+1)/2 = 3·2^(k-1)u − 1 starts with k−1
odd/even pairs, each scoring 44−54 = −10, so the deficit ≈10k is unbounded; numerically the
witness m grows ~9–13·k (k=20..100). Empirical: all 73,567 eligible n in [32768, 2,032,768)
satisfy H2, max witness m = 363 (n = 1126015).
