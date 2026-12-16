import Exact55
import Exact56
import Exact57

/-!
Reviewer check for the three specializations of Erdős 1020.
The binders and conclusion below are adapted from Google DeepMind,
Formal Conjectures, revision 9097e2f90e66d2f6244209cb1c07f7120d17ec53,
FormalConjectures/ErdosProblems/1020.lean, lines 73–76.
Copyright 2026 The Formal Conjectures Authors. Apache License 2.0.
See formal/LICENCIA-Formal-Conjectures.txt and THIRD-PARTY-NOTICES.md.
The two restrictions on r and k are explicit. No general theorem is imported.
-/

namespace Erdos1020

theorem check_1020 (r : ℕ) (hr : 3 ≤ r) (n k : ℕ) (hk : 0 < k)
    (hrk : r * k - 1 ≤ n) (size : r = 5) (cases : k = 5 ∨ k = 6 ∨ k = 7) :
    f n r k = max ((r * k - 1).choose r)
      (n.choose r - (n - k + 1).choose r) := by
  subst r
  rcases cases with rfl | rfl | rfl
  · exact Five.erdos_1020_5_5 n hrk
  · exact FiveSix.erdos_1020_5_6 n hrk
  · exact FiveSeven.erdos_1020_5_7 n hrk

#print check_1020
#print axioms check_1020
end Erdos1020
