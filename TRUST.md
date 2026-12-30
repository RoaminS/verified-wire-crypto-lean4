# Trust boundary

## Formal claims
Lean 4.36.0 checks terms over the definitions in VerifiedWireCrypto/Model.lean.
Challenge.lean is the specification. Its five placeholders are never imported
by Solution.lean. Check the names and statements with the comparator.
Trust the kernel, its build and runtime, the host and the intended interpretation
of the definitions. Permitted axioms are propext, Classical.choice and Quot.sound.
The comparator and the audit tooling are trusted for reporting what was checked.
The recorded remote comparison returned zero after the runner fell back to
unsandboxed execution. It provides no isolation against a hostile build.
Use a sandboxed comparator for independent validation of untrusted submissions.

* The quarter round matches one [RFC 8439 §2.1.1](https://www.rfc-editor.org/rfc/rfc8439.html#section-2.1.1) vector.
* One carry pass preserves the residue for five natural numbers. The result
  need not be fully reduced. This is only one operation in [Poly1305](https://www.rfc-editor.org/rfc/rfc8439.html#section-2.5).
* For equal lengths the comparison returns exact equality and emits a fixed
  list of loop indices and a final event. The return value is observable.
  Swap has a functional theorem only. There is no swap trace.
* Unsigned minimal LEB128 over naturals round-trips with any suffix.
  Successful parsing determines the consumed prefix uniquely.
* Four synthetic mutations have concrete counterexamples. These are
  regression examples without assigned CVE identifiers.

## Executable evidence
Python generates records and expected bytes. Clang with ASan and UBSan
and optimized rustc execute the same records. Trust these compilers,
the generated drivers, Python, the platform and the manual model mapping
for this evidence. The test does not run Lean or verify source translation.
Inputs use valid buffers, distinct word indices, separate swap destinations,
equal comparison lengths, a Boolean swap bit and five unsigned 64-bit limbs.
Both decoders impose a 64-bit limit. For example nine 80 bytes followed by
02 (hex) represent 2^64 in Lean and must fail in both implementations.
Full blocks and rejection at the machine limit have test coverage only.

## Exclusions
No guarantee about compiled control flow, caches, timing, pointer safety,
compiler correctness, all possible UB, complete AEAD or cryptographic security.
For different verification scopes see [machine-code verification](https://github.com/google-deepmind/code-verification)
and [Anneal](https://github.com/google/anneal). Neither tool verifies these sources.
