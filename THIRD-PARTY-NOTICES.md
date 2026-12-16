# Scope and third-party notices

Javi Lopez offers the original software in this repository under the
[MIT License](LICENSE), including the original Lean, Python and C++ source
files. The manuscript, notes and original standalone numerical material
are covered by [CC BY 4.0](LICENSE-DATA) where applicable. These licenses
apply to the respective parts. The terms of third-party works are preserved.

## Compression lemmas

[Reduccion.lean](formal/Reduccion.lean) adapts the left-compression argument
of [Daniel-Antoniu Bence-Muk](https://github.com/bence-muk/erdos-matching-k3/blob/ba22d9910ec26a587a12d1aea72563448c012127/lean/LeanVerifier/Solved/Erdos1020R4K3.lean).
The excerpt uses a narrower import list and minor proof edits. The upstream
[MIT license and copyright notice](formal/LICENCIA-Bence-Muk.txt) are included.

## Formal Conjectures

[Enunciado.lean](formal/Enunciado.lean) extracts three definitions from
[Finite.lean](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjecturesForMathlib/Combinatorics/Hypergraph/Finite.lean)
and [1020.lean](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/ErdosProblems/1020.lean).
Copyright 2026 The Formal Conjectures Authors. The upstream material
is provided under the [Apache License 2.0](formal/LICENCIA-Formal-Conjectures.txt).
This project combines the definitions in a new file, changes the surrounding
imports and adds local proofs. The original source files and their open
statements are not distributed as proofs. [cotejar.py](formal/cotejar.py)
checks all three definitions and the statement against that revision.
[Check1020.lean](review/Check1020.lean) adapts the original statement,
renaming the theorem and specializing its parameters to the three cases
proved here. Its proof uses the theorems of this repository.

## Other dependencies and sources

The Lean toolchain and Mathlib dependencies are obtained separately.
Their license terms remain in effect. The revisions are recorded in
[lean-toolchain](formal/lean-toolchain) and [lake-manifest.json](formal/lake-manifest.json).
External papers and repositories are cited in the [manuscript](paper.pdf).
The comparison scripts use independent calculations. They do not grant rights
in third-party sources or imply endorsement.
