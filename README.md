# oeis-lean4-disproofs

Standalone, kernel-verified **pure Lean 4** formal disproofs (counterexamples) of previously unproved conjectures in the [On-Line Encyclopedia of Integer Sequences (OEIS)](https://oeis.org/).

- **Zero external dependencies** (no Mathlib)
- **Zero `sorry`**, **zero `native_decide`**, **zero compiler warnings**
- Every file is self-contained and verified directly with `lean <file>.lean` (Lean 4.37.1)

## Disproved Conjectures

| # | OEIS | Conjecture Disproved | Smallest Counterexample | File | Axioms |
|---|------|----------------------|-------------------------|------|--------|
| 1 | [A115026](https://oeis.org/A115026) | Harvey P. Dale (Jun 08 2022): *"no term is greater than 370"* | `a(119) = 371` (`119 → 731 → 371 → 371`; also `a(147) = 18829`, `a(177) = 58618`, and all base-10 narcissistic numbers `> 370`) | [`A115026_Disproof.lean`](A115026_Disproof.lean) | `[propext]` |

## Verification

```bash
lean A115026_Disproof.lean
```

## Notes

- Author: Hirofumi Nakano ([OEIS User Page](https://oeis.org/wiki/User:Hirofumi_Nakano))
- Companion repository for formal proofs: [`nakanoh/oeis-lean4-proofs`](https://github.com/nakanoh/oeis-lean4-proofs)
- Formalization and verification assisted by Google Gemini.
