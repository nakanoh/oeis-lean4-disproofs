# oeis-lean4-disproofs

Standalone, kernel-verified **pure Lean 4** formal disproofs (counterexamples and infinite-family refutations) of previously unproved conjectures in the [On-Line Encyclopedia of Integer Sequences (OEIS)](https://oeis.org/).

- **Zero external dependencies** (no Mathlib)
- **Zero `sorry`**, **zero `native_decide`**, **zero compiler warnings**
- Every file is self-contained and verified directly with `lean <file>.lean` (Lean 4.37.1)

## Substantive Disproofs (13)

Counterexamples beyond published `DATA`/b-file limits, modular prime-square factorizations of huge terms, and universal infinite-family disproofs.

| # | OEIS | Conjecture Disproved | Counterexample / Refutation | File |
|---|------|----------------------|-----------------------------|------|
| 1 | [A308644](https://oeis.org/A308644) | Zhi-Wei Sun (Jun 13 2019), Conjecture 2 ($r = 3$, verified to $10^6$): every $n > 0$ is $(3^a 4^b)^2 + c(3c+1)/2 + d(7d+3)/2$ | `n = 7654105` has zero representations | [`A308644_Conjecture2_Disproof.lean`](A308644_Conjecture2_Disproof.lean) |
| 2 | [A115026](https://oeis.org/A115026) | Harvey P. Dale (Jun 08 2022): *"no term is greater than 370"* | `a(119) = 371` (`119 → 731 → 371 → 371`; also `a(147) = 18829`, `a(177) = 58618`) | [`A115026_Disproof.lean`](A115026_Disproof.lean) |
| 3 | [A294646](https://oeis.org/A294646) | Robert Israel & Thomas Ordowski (Nov 05 2017): *"a(n) is never 2 or 2*n or 2*n-2"* (remaining `2*n-2` case) | `n = 7415591117631239749665` (`2*n+1 = 67 * (3*2^66 + 1)`), `a(n) = 2*n - 2` | [`A294646_Disproof.lean`](A294646_Disproof.lean) |
| 4 | [A337830](https://oeis.org/A337830) | Chai Wah Wu (Oct 07 2020): *"a(n) == 1 mod 406 for n > 5"* | Prime `k = 10741127108027` (`(k-1)/2 = 7^8 * 197 * 4729`), `k ≡ 239 (mod 406)`, `n ≥ 7` | [`A337830_Disproof.lean`](A337830_Disproof.lean) |
| 5 | [A001566](https://oeis.org/A001566) | Gerald McGarvey (Aug 08 2004): *"Every a is squarefree"* for `40a+7` (also literal `8a+7`) | At `n = 10`, `A001566(10) ≡ 7 (mod 40 * 19^2)`, so `19^2 = 361` divides `(a(10)-7)/40` and `(a(10)-7)/8` | [`A001566_Disproof.lean`](A001566_Disproof.lean) |
| 6 | [A225662](https://oeis.org/A225662) | Clark Kimberling (May 12 2013): *"if a(n) > 6, then a(n) is odd"* (base 4) | `n = 16815` (base-4 `10012233`): `a(16815) = 8 > 6` (even) | [`A225662_Disproof.lean`](A225662_Disproof.lean) |
| 7 | [A225663](https://oeis.org/A225663) | Clark Kimberling (May 12 2013): *"if a(n) > 8, then a(n) is odd"* (base 5) | `n = 1976724` (base-5 `1001223344`): `a(1976724) = 10 > 8` (even) | [`A225663_Disproof.lean`](A225663_Disproof.lean) |
| 8 | [A225664](https://oeis.org/A225664) | Clark Kimberling (May 12 2013): *"a(n) is odd for only finitely many n"* (base 10) | **Infinite family**: for every `k ≥ 3`, `a(10^k) = 2k - 3` (always odd) | [`A225664_Disproof.lean`](A225664_Disproof.lean) |
| 9 | [A225665](https://oeis.org/A225665) | Clark Kimberling (May 12 2013): *"a(n) is odd for only finitely many n"* (base 16) | **Infinite family**: for every `k ≥ 3`, `a(16^k) = 2k - 3` (always odd) | [`A225665_Disproof.lean`](A225665_Disproof.lean) |
| 10 | [A376360](https://oeis.org/A376360) | Clark Kimberling (Sep 25 2024): *"{a(n+1)-a(n)} = {4..11,13}, not 12 for 1≤n≤300000"* | Consecutive `336391 → 336403` (`diff = 12`); also `diff = 14`, `diff = 16` | [`A376360_Disproof.lean`](A376360_Disproof.lean) |
| 11 | [A376359](https://oeis.org/A376359) | Clark Kimberling (Sep 25 2024): *"{a(n+1)-a(n)} = {3,4,5,6,7,8,9,10}"* | Consecutive `274332960 → 274332971` (`diff = 11`) | [`A376359_Disproof.lean`](A376359_Disproof.lean) |
| 12 | [A376358](https://oeis.org/A376358) | Clark Kimberling (Sep 25 2024): *"{a(n+1)-a(n)} = {2,3,4,5,6,7}"* | Consecutive `4425078149918885279096870717 → +8` (`diff = 8`) | [`A376358_Disproof.lean`](A376358_Disproof.lean) |
| 13 | [A376452](https://oeis.org/A376452) | Clark Kimberling (Sep 28 2024): complement `b = A376453` has *"{b(n+1)-b(n)} = {2,3,4,5}"* | **Infinite family**: every gap `h + 2` (`h ≥ 0`) occurs (unbounded; `h = 4` gives `210066388895 → 210066388901`, `diff = 6`) | [`A376452_Disproof.lean`](A376452_Disproof.lean) |

## Small-`n` / Boundary & Comment-Errata Disproofs (4)

Counterexamples visible within small known `DATA` terms or refuting an auxiliary cycle/ratio/boundary claim.

| # | OEIS | Conjecture / Claim | Counterexample | File |
|---|------|--------------------|----------------|------|
| 1 | [A113610](https://oeis.org/A113610) | Amarnath Murthy (Nov 09 2005): *"For n > 9 if a(n) > a(n+1) < a(n+2) then prime(n) and prime(n+1) form a twin prime pair"* | `n = 21` (`p_21=73, p_22=79, p_23=83, p_24=89`): `a(21)=65 > a(22)=27 < a(23)=70`, yet gaps are `6` and `4` (`≠ 2`) | [`A113610_Disproof.lean`](A113610_Disproof.lean) |
| 2 | [A323274](https://oeis.org/A323274) | Clark Kimberling (Jan 11 2019): *"Let b(n) = a(n)/a(n+1). If n > 3, then n+1 < b(n) < n+2"* | `n = 4`: exact rational Maclaurin bounds pin `a(4)=101, a(5)=620`; fails both literally (`101/620 < 5`) and inverted (`620/101 > 6`) | [`A323274_Disproof.lean`](A323274_Disproof.lean) |
| 3 | [A069218](https://oeis.org/A069218) | Benoit Cloitre (Apr 11 2002): *"if a(1)=1 and a(2)=5 sequence is cyclic = (5,2,7,3)"* (also on A069197–A069199) | True eventual cycle from `n = 6` is `(5, 4, 3, 7)` for all `k ≥ 0` (`a(7) = 4 ≠ 2`) | [`A069218_Disproof.lean`](A069218_Disproof.lean) |
| 4 | [A270919](https://oeis.org/A270919) | Peter Bala (Apr 18 2023): *"the supercongruence a(p) == 2*p + 2 (mod p^2) holds for all primes p"* (omits `odd` restriction) | `p = 2`: `a(2) = 12 ≡ 0 ≢ 2 ≡ 6 (mod 4)` (holds for odd primes tested) | [`A270919_Disproof.lean`](A270919_Disproof.lean) |

## Verification

```bash
for f in A*_Disproof.lean; do lean "$f"; done
```

## Notes

- Author: Hirofumi Nakano ([OEIS User Page](https://oeis.org/wiki/User:Hirofumi_Nakano))
- Companion repository for formal proofs: [`nakanoh/oeis-lean4-proofs`](https://github.com/nakanoh/oeis-lean4-proofs)
- Formalization and verification assisted by Google Gemini.
