# oeis-lean4-disproofs

Standalone, kernel-verified **pure Lean 4** formal disproofs (counterexamples) of previously unproved conjectures in the [On-Line Encyclopedia of Integer Sequences (OEIS)](https://oeis.org/).

- **Zero external dependencies** (no Mathlib)
- **Zero `sorry`**, **zero `native_decide`**, **zero compiler warnings**
- Every file is self-contained and verified directly with `lean <file>.lean` (Lean 4.37.1)

## Disproved Conjectures

| # | OEIS | Conjecture Disproved | Counterexample | File | Axioms |
|---|------|----------------------|----------------|------|--------|
| 1 | [A115026](https://oeis.org/A115026) | Harvey P. Dale (Jun 08 2022): *"no term is greater than 370"* | `a(119) = 371` (`119 → 731 → 371 → 371`; also `a(147) = 18829`, `a(177) = 58618`, and all base-10 narcissistic numbers `> 370`) | [`A115026_Disproof.lean`](A115026_Disproof.lean) | `[propext]` |
| 2 | [A294646](https://oeis.org/A294646) | Robert Israel & Thomas Ordowski (Nov 05 2017): *"a(n) is never 2 or 2*n or 2*n-2"* (remaining `2*n-2` case after Robert Israel's Dec 20 2026 proof for `2` and `2*n`) | `n = 7415591117631239749665` (`2*n+1 = 67 * (3*2^66 + 1) = 14831182235262479499331`), where `a(n) = 14831182235262479499328 = 2*n - 2` | [`A294646_Disproof.lean`](A294646_Disproof.lean) | `[propext, Classical.choice, Quot.sound]` |

## Verification

```bash
lean A115026_Disproof.lean
lean A294646_Disproof.lean
```

## Notes

- Author: Hirofumi Nakano ([OEIS User Page](https://oeis.org/wiki/User:Hirofumi_Nakano))
- Companion repository for formal proofs: [`nakanoh/oeis-lean4-proofs`](https://github.com/nakanoh/oeis-lean4-proofs)
- Formalization and verification assisted by Google Gemini.
