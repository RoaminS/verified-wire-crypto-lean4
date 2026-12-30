# Wire primitives in Lean, C11 and Rust

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25813939.svg)](https://doi.org/10.5281/zenodo.25813939)

How much of a byte parser can a round-trip test miss? A permissive decoder
can accept both `00` and `80 00` for zero and still pass every encoder test.
Here the inverse proof reconstructs the exact prefix of each successful
parse. A second zero byte after a continuation cannot terminate a valid word.

## Reproduce the executable checks

From the repository root with Python 3.10+, Clang with ASan/UBSan and rustc
(2021 edition), run

```sh
python3 -I -B deliverable/differential_check.py
```

The script compiles both implementations, including the Rust `no_std` library,
and checks 1,024 records with seed 8439 against Python. Each record includes
a quarter round, a 64-byte block, five limbs, byte equality, a conditional
swap, an encoding and two parses. The first includes the
[RFC 8439 test vectors](https://www.rfc-editor.org/rfc/rfc8439.html#section-2.3.2).
Each of four separate C mutants must exit with its own diagnostic and status 2.

## Formal checks

In a provisioned Lean 4.36.0 environment with the pinned dependencies and
comparator installed, run `lake build && lake comparator --config comparator.json`.
Use a sandbox-capable host.
The two roots are deliberately independent. Challenge states the five goals.
Solution exports the proofs and imports the counterexamples and witnesses.
Semantics contains the carry identity, trace induction and two codec directions.

See [TRUST.md](TRUST.md) for what the model observes and where the machine
implementations have a narrower domain. The connection to compiled code is
differential testing. No claim of production suitability is made.

## Toolchain & Comparator Verification

- **Lean toolchain:** `leanprover/lean4:v4.36.0`
- **Pinned Mathlib4 commit:** `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` (`fc4f59e5` in `lake-manifest.json`)
- **Kernel check:** run `lake build && lake comparator --config comparator.json` from the repository root.
- **Specification surface:** `Challenge.lean` deliberately contains five `sorry` theorem stubs (zero `sorry` in definitions and zero `sorry` in `Solution.lean` or any proof module); permitted axioms are strictly `[propext, Classical.choice, Quot.sound]`.

## Related Formalizations & References

- [RFC 8439](https://www.rfc-editor.org/rfc/rfc8439.html) — IETF ChaCha20 and Poly1305 specification.
- [HACL*](https://github.com/hacl-star/hacl-star) (Zinzindohoué et al., CCS 2017) — verified cryptographic library in F*/Low*.
- [Fiat-Crypto](https://github.com/mit-plv/fiat-crypto) (Erbsen et al., IEEE S&P 2019) — verified finite-field limb arithmetic in Coq/Rocq.
- LeanCrypto community efforts & [`google-deepmind/code-verification`](https://github.com/google-deepmind/code-verification) — Lean 4 cryptographic and machine-code verification.
- [`google/anneal`](https://github.com/google/anneal) & [Verina](https://arxiv.org/abs/2505.23135) — Lean 4 Rust and verified code generation frameworks.
