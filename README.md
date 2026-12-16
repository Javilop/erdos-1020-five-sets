# Five-sets with no five, six or seven pairwise disjoint members

**Javi Lopez · [Paper](paper.pdf) · [LaTeX](paper.tex) · [Lean sources](formal/) · [Verification workflow](.github/workflows/lean.yml)**

For each of three parameter pairs of [Erdős problem 1020](https://www.erdosproblems.com/1020), we determine the maximum size of a family of five-element sets with no `k` pairwise disjoint members. We classify every family attaining that maximum, up to relabelling. The result holds for every ground-set size `n`. The paper makes no claim to a solution for general set size and matching number.

## The answer

Let `C(a,b)` denote a binomial coefficient, taken to be zero for `a < b`. In the first range the family consists of all five-sets in a fixed set of `min(n,5k−1)` points. In the second it consists of all five-sets meeting a fixed set of `k−1` points.

| Forbidden matching size k | Last n of the first range | First maximum at that boundary | First n of the second range | Maximum there |
|---:|---:|---:|---:|---:|
| 5 | 26 | 42,504 | 27 | 47,081 |
| 6 | 31 | 118,755 | 32 | 120,646 |
| 7 | 37 | 278,256 | 38 | 300,566 |

The two formulas are `C(min(n,5k−1),5)` and `C(n,5) − C(n−k+1,5)`, respectively. In the notation of the Erdős problem, the set size is 5 and the number of disjoint sets excluded is `k`. In the convention where `s` is the maximum matching number, these are `s = 4, 5, 6`.

## For reviewers

This version adds `(5,7)` to [version 1](https://github.com/Javilop/erdos-1020-five-sets/releases/tag/v1.0.0), which treated `(5,5)` and `(5,6)`. When comparing with Frankl's 2013 range, the intervening intervals between `n = 5k` and that range are **26–40**, **31–49** and **36–58**, respectively. The theorems below cover every `n`. The paper makes no assertion that each number in those intervals was previously unknown.

* [Check the statement](review/Check1020.lean). The only added restrictions on the [pinned Formal Conjectures statement](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/ErdosProblems/1020.lean#L73-L76) are `r = 5` and `k = 5 ∨ k = 6 ∨ k = 7`. The comparison script checks this and the three definitions against the original files. The Lean proof imports only the completed local results.
* [Read the twenty-one theorem statements and axiom lists](evidence/rebuild/five-sets.txt), [the bridge](evidence/rebuild/Check1020.txt), and [its kernel replay](evidence/rebuild/Check1020-replay.txt). The [second local build](evidence/rebuild/build.json) records every source digest, object digest and axiom list. The [public workflow runs](https://github.com/Javilop/erdos-1020-five-sets/actions/workflows/lean.yml) are separate from these local records.
* [See the rejected values](evidence/rebuild/). Increasing any of the six endpoint values in the table by one causes a Lean type mismatch. The two independent arithmetic checkers also reject eight corrupted certificates per case. These negative controls complement the proof.

For a quick check, run `python3 -B review/check.py` from the repository root with Python 3.11+, a C++17 compiler and internet access. This checks file digests, recomputes both sides at the transitions, compares the two build records, checks the upstream text and runs the arithmetic checks. See below for the full Lean build.

## Where to check the statements

[Enunciado.lean](formal/Enunciado.lean) contains the definitions of the matching predicate and the extremal function. [cotejar.py](formal/cotejar.py) compares them with the pinned Formal Conjectures revision. The following table gives fully qualified names, so readers can query the compiled declarations directly.

| k | Maximum in the conjecture's form for n ≥ 5k−1 | All n | Equality cases |
|---:|---|---|---|
| 5 | [`Five.erdos_1020_5_5`](formal/FiveSets.lean) | [`Five.value55`](formal/Exact55.lean) | [`Five.extremizers55`](formal/Exact55.lean) |
| 6 | [`FiveSix.erdos_1020_5_6`](formal/FiveSixSets.lean) | [`FiveSix.value56`](formal/Exact56.lean) | [`FiveSix.extremizers56`](formal/Exact56.lean) |
| 7 | [`FiveSeven.erdos_1020_5_7`](formal/FiveSevenSets.lean) | [`FiveSeven.value57`](formal/Exact57.lean) | [`FiveSeven.extremizers57`](formal/Exact57.lean) |

The general argument reduces each fixed pair to a weighted inequality on the two levels immediately below and at the set size, on 5k−1 points. See [the formula](formal/Formula.lean), [rigidity without compression](formal/Unshifted.lean), [the transition](formal/Transitions.lean) and [the classification](formal/Answers.lean). These implications require the corresponding local bound. Its proofs here are `Five.local55`, `FiveSix.local56` and `FiveSeven.local57`.

## Reproduce the checks

Use a fresh checkout with Python 3.11 or later, a C++17 compiler and Git. The comparison script reads two upstream files from the pinned revision. The integer tests use the included compressed certificates.

```sh
sha256sum -c SHA256SUMS
python3 -B formal/cotejar.py
python3 -B check.py
python3 -B prepare.py
python3 -B prepare.py --check
python3 -B ci/lean_ci.py plan
```

On macOS use `shasum -a 256 -c SHA256SUMS`. The arithmetic checks accept each of the three certificates and test eight altered versions per certificate with two implementations. The data contain 76,424, 233,067 and 584,540 rows for the three cases. The tests alone do not prove the mathematical reduction.

[prepare.py](prepare.py) regenerates 1,386 Lean files locally and checks the SHA-256 digests of all 1,445 project sources against [verification.json](verification.json). Repeating with `--check` forces fresh generation. The generated inputs take about 860 MiB before compilation, in addition to the toolchain, dependencies and build objects.

For a local build, use elan with the pinned Lean and Mathlib v4.33.1. Run the following in a fresh checkout after preparation. The stack limit is given in KiB.

```sh
cd formal
ulimit -s 65520
lake exe cache get
LEAN_NUM_THREADS=2 lake build +Exact55 +Exact56 +Exact57
for module in FiveSets Exact55 FiveSixSets Exact56 FiveSevenSets Exact57
do
  lake env leanchecker -v "$module" || exit 1
done
```

The Lean data represent integer balances and the inequalities applied to them. [BookNotation.lean](formal/BookNotation.lean) provides a compact input notation for data in the last case. It expands constructor trees, natural number literals and references into definitions checked by the kernel. It supplies no proof of an inequality. The generated proofs check each step and the final signs by definitional equality.

## Evidence and continuous integration

The [workflow](.github/workflows/lean.yml) builds the project sources in disjoint groups, merges the objects from that run, compares the axiom reports with [the inventory](formal/Axiomas.txt), checks the 21 case-specific declarations and runs `leanchecker` on the six modules listed above and the independent statement comparison. It also requires Lean to reject each of the six boundary values increased by one. The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

The [evidence directory](evidence/) contains records from local checks. The public workflow generates a separate report tied to the commit and run identifier. The source digests control reconstruction. Locally compiled object digests identify a particular build and can vary by platform.

## Attribution and licensing

The author used AI for the mathematical work, implementation and writing and takes responsibility for the result. See the [paper](paper.pdf) and [third-party notices](THIRD-PARTY-NOTICES.md) for prior work, sources and adaptations. Original software is under [MIT](LICENSE). The manuscript and original numerical material are under [CC BY 4.0](LICENSE-DATA) where applicable. Third-party terms are preserved. [Citation metadata](CITATION.cff) are provided.
