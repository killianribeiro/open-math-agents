# C1 — residue sieve, variable-length prefix (FAILED: sieve provably never terminates)
Setup: n odd, x=(3n+1)/2. n mod 2^k fixes x mod 2^(k-1), so the first k-1 shortcut parities of x.
Prefix after j shortcut steps with o odd: m=j+o standard steps, #even=j; 27m+10<=44*#even <=> 27o+10<=17j.
Sieve (sieve.py): start = 226 classes mod 4096 (whitelist mod 1024 minus blacklist mod 4096; n%3 is CRT-independent of 2-adic parity, so it removes no 2-adic class; n>=32768 removes none).
Surviving (unclosed) classes mod 2^k:
k=13:367 14:734 15:1295 16:2114 17:4228 18:7495 19:14990 20:27328 21:46611 22:93222 23:168807 24:286581 (density 4.5e-2 -> 1.7e-2, count grows ~2^0.8k).
Non-termination is provable: n = -1 mod 2^k is whitelisted (1023 mod 1024) and not blacklisted (4095 mod 4096); then x = 3*2^(k-1)u - 1 = -1 mod 2^(k-1), so the first k-1 shortcut steps are all odd (o=j), and 27j+10<=17j never holds. So every depth k leaves the class 2^k-1 open: no finite residue certificate exists.
The "28 classes mod 294912" claim was not reproduced under this (exact, variable-length) definition: 1295 classes survive mod 2^15 (mod 9 adds no 2-adic information).
Conclusion: consistent with C4 (Collatz => H2 => finite stopping time): the leaf is Collatz-hard; no Lean certificate written.
