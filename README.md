# oeis-lean4-disproofs

Standalone, kernel-verified **pure Lean 4** formal disproofs (counterexamples and infinite-family refutations) of previously unproved conjectures in the [On-Line Encyclopedia of Integer Sequences (OEIS)](https://oeis.org/).

- **Zero external dependencies** (no Mathlib)
- **Zero `sorry`**, **zero `native_decide`**, **zero compiler warnings**
- Every file is self-contained and verified directly with `lean <file>.lean` (Lean 4.37.1)

## Disproved Conjectures (8)

| # | OEIS | Conjecture Disproved | Counterexample / Refutation | File | Axioms |
|---|------|----------------------|-----------------------------|------|--------|
| 1 | [A115026](https://oeis.org/A115026) | Harvey P. Dale (Jun 08 2022): *"no term is greater than 370"* | `a(119) = 371` (`119 → 731 → 371 → 371`; also `a(147) = 18829`, `a(177) = 58618`) | [`A115026_Disproof.lean`](A115026_Disproof.lean) | `[propext]` |
| 2 | [A294646](https://oeis.org/A294646) | Robert Israel & Thomas Ordowski (Nov 05 2017): *"a(n) is never 2 or 2*n or 2*n-2"* (remaining `2*n-2` case) | `n = 7415591117631239749665` (`2*n+1 = 67 * (3*2^66 + 1)`), `a(n) = 2*n - 2` | [`A294646_Disproof.lean`](A294646_Disproof.lean) | `[propext, Classical.choice, Quot.sound]` |
| 3 | [A337830](https://oeis.org/A337830) | Chai Wah Wu (Oct 07 2020): *"a(n) == 1 mod 406 for n > 5"* | Prime `k = 10741127108027` (`(k-1)/2 = 7^8 * 197 * 4729`), `k ≡ 239 (mod 406)`, `n ≥ 7` | [`A337830_Disproof.lean`](A337830_Disproof.lean) | `[propext, Classical.choice, Quot.sound]` |
| 4 | [A001566](https://oeis.org/A001566) | Gerald McGarvey (Aug 08 2004): *"Every a is squarefree"* for `40a+7` (also literal `8a+7`) | At `n = 10`, `A001566(10) ≡ 7 (mod 40 * 19^2)`, so `19^2 = 361` divides `(a(10)-7)/40` and `(a(10)-7)/8` | [`A001566_Disproof.lean`](A001566_Disproof.lean) | `[propext, Classical.choice, Quot.sound]` |
| 5 | [A225662](https://oeis.org/A225662) | Clark Kimberling (May 12 2013): *"if a(n) > 6, then a(n) is odd"* (base 4) | `n = 16815` (base-4 `10012233`): `a(16815) = 8 > 6` (even) | [`A225662_Disproof.lean`](A225662_Disproof.lean) | `none` |
| 6 | [A225663](https://oeis.org/A225663) | Clark Kimberling (May 12 2013): *"if a(n) > 8, then a(n) is odd"* (base 5) | `n = 1976724` (base-5 `1001223344`): `a(1976724) = 10 > 8` (even) | [`A225663_Disproof.lean`](A225663_Disproof.lean) | `none` |
| 7 | [A225664](https://oeis.org/A225664) | Clark Kimberling (May 12 2013): *"a(n) is odd for only finitely many n"* (base 10) | **Infinite family**: for every `k ≥ 3`, `a(10^k) = 2k - 3` (always odd) | [`A225664_Disproof.lean`](A225664_Disproof.lean) | `[propext, Classical.choice, Quot.sound]` |
| 8 | [A225665](https://oeis.org/A225665) | Clark Kimberling (May 12 2013): *"a(n) is odd for only finitely many n"* (base 16) | **Infinite family**: for every `k ≥ 3`, `a(16^k) = 2k - 3` (always odd) | [`A225665_Disproof.lean`](A225665_Disproof.lean) | `[propext, Classical.choice, Quot.sound]` |

## Verification

```bash
for f in A*_Disproof.lean; do lean "$f"; done
```

## Notes

- Author: Hirofumi Nakano ([OEIS User Page](https://oeis.org/wiki/User:Hirofumi_Nakano))
- Companion repositories:
  - Formal proofs: [`nakanoh/oeis-lean4-proofs`](https://github.com/nakanoh/oeis-lean4-proofs)
  - Small-`n` / boundary & comment-errata disproofs: [`nakanoh/oeis-lean4-boundary-disproofs`](https://github.com/nakanoh/oeis-lean4-boundary-disproofs)
- Formalization and verification assisted by Google Gemini.
