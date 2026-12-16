import Reduction

/-!
The three definitions collected here are copied from Google DeepMind,
Formal Conjectures, revision 9097e2f90e66d2f6244209cb1c07f7120d17ec53.
Copyright 2026 The Formal Conjectures Authors. License Apache 2.0
(see LICENCIA-Formal-Conjectures.txt). This local excerpt contains
only the definitions from the two files below. The proofs are new.
No proof of the open general conjecture is imported.
-/

-- FormalConjecturesForMathlib/Combinatorics/Hypergraph/Finite.lean
namespace Finset
variable {V : Type*} [DecidableEq V]
def HasHypergraphMatching (H : Finset (Finset V)) (k : ℕ) : Prop :=
  ∃ M ⊆ H, M.card = k ∧ (M : Set (Finset V)).Pairwise Disjoint
end Finset

namespace Hypergraph
open scoped Classical in
noncomputable def extremalNumber (n r : ℕ) (P : Finset (Finset (Fin n)) → Prop) : ℕ :=
  (((Finset.univ : Finset (Fin n)).powersetCard r).powerset.filter P).sup Finset.card
end Hypergraph

-- FormalConjectures/ErdosProblems/1020.lean
namespace Erdos1020
noncomputable def f (n r k : ℕ) : ℕ :=
  Hypergraph.extremalNumber n r fun H ↦ ¬ H.HasHypergraphMatching k
end Erdos1020

