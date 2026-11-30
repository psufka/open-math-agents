# T. D. Noe's fourth powers of distinct primes

**340,250,525,752** is the largest positive integer that cannot be written as a sum of fourth powers of distinct primes. Exactly **31,332,338,304** positive integers have no such representation.

The complete local Lean theorem is `NoeCertificate.complete`. It proves the original Left to Solve problem statement and depends on `propext`, `Classical.choice`, and `Quot.sound`. The archive contains the full Lean sources, a dependency-ordered replay program, the mathematical argument, the 240 residue counts, and two independent counting programs. [Read the mathematical proof](PROOF.md) · [Download the proof bundle](A121571-proof.zip) · [Read the final Lean declaration](NoeComplete.lean)

To reproduce the formal proof, unpack the bundle, then unpack `A121571/full-lean.zip` and follow its `README.md`. The counting programs and their input data are also available directly in this directory. Follow the reproduction instructions in [the mathematical proof](PROOF.md). The bundle's SHA-256 is `56ee1f28a3a4eb9644b8b84c0cda15b542377f1f135072ee0f11b49298f0b68b`.

GitHub Actions checked all 9,052 Lean modules from this bundle in two jobs on the contributor’s fork. Lean confirmed that `NoeCertificate.complete` proves the original problem statement and uses only `Classical.choice`, `Quot.sound`, and `propext`. [GitHub run](https://github.com/psufka/open-math-agents/actions/runs/46360409236/attempts/1) · [Verification receipt](hosted-proof-receipt.json) · [Module checksums](hosted-proof-modules.tsv.gz)

This branch makes the full modular proof available for independent verification. Left to Solve records its own acceptance on the upstream repository. [OEIS A121571](https://oeis.org/A121571) · [Left to Solve problem](https://lefttosolve.com/p/oeis-a121571) · [Upstream upper-bound submission](https://github.com/lefttosolve2/open-math-agents/pull/118096) · [Upstream count submission](https://github.com/lefttosolve2/open-math-agents/pull/122958)
