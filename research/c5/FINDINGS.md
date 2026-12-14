# C5 findings: counterexample search and statement audit (no Lean)
Leaf: CollatzConjecture.collatz_conjecture.R2.H2.R1.H3.R2.H2.R1.H2

## Scan (scan.c, 128-bit with overflow guard)
- Range: every eligible n in [32768, 1e11). There are 452 eligible classes mod 12288; 3,678,385,411 n were checked.
- For each n: the smallest m with 27m+10 <= 44*#evens in the first m steps from (3n+1)/2, i.e. 17E-27O >= 10.
- Result: no counterexample, no candidate, no overflow. Max m = 907 at n = 14500812391.
- Per-chunk max m: 899 (n=12235060455), 907, 873 (26130934783), 796 (45307385919), 866 (52261869567), 741 (70141259775), 873 (83987887551), 824 (99870534687).
- Max m below 1e7 is 493 (n=6649279).
## Hard family n = 2^k*u - 1 (u odd, < 200, eligible), big ints
- Worst m per k: k=15: 247; 20: 268; 30: 384; 50: 472; 100: 860; 200: 1634; 500: 3578; 1000: 7168; 2000: 13695; 4000: 26608 (u=43).
- m/k falls toward about 6.6. All of these terminate.
- The needed m is UNBOUNDED, growing about linearly in log2 n. There is no uniform bound on m over any residue structure.
- n ≡ -1 (mod 2^K) is eligible for every K >= 12 (n%1024=1023, n%4096=4095, not excluded) and begins with K odd steps, so no finite sieve mod 2^K certifies every class. This confirms @ilakkmanoharan's note.
## Audit
- Arithmetic of the parent main is correct: count_shift gives evens(2+m) = 1 + E'(m), so 27(2+m) <= 44(1+E') ⇔ 27m+10 <= 44E'.
- Collatz ⇒ H2: once the orbit reaches 1, each 3-step cycle 1→4→2 adds 17*2-27 = +7 to 17E-27O, so any finite deficit is recovered.
- H2 ⇒ descent: 17E-27O >= 10 gives 2^E >= 2^(10/17) * (2^(27/17))^O, and 2^(27/17) ≈ 3.0063 > 3. So x_m < x_0 whenever the orbit stays above about 160. H2 therefore implies a finite stopping time for all eligible n, an open Collatz-type statement (Terras/Everett give only density 1).
- Verdict: the leaf is Collatz-hard, research-level. This matches C4's sandwich proof.
