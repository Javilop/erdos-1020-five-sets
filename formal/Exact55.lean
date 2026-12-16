import Transitions
import FiveSets
open Finset Nat
open scoped FinsetFamily
set_option maxHeartbeats 2600000
namespace Five
open TwoLevels

/-- All populations. For small n, every five-set is allowed. -/
theorem value55 (n : ℕ) :
    Erdos1020.f n 5 5 = if n ≤ 26 then (min n 24).choose 5
      else n.choose 5 - (n-5+1).choose 5 := by
  exact transition (p:=4) (k:=5) (b:=26) (by decide) (by decide)
    local55 (by decide) (by decide +kernel) (by decide +kernel) (by decide) n

/-- Rigidity for every population, with no compression assumption. -/
theorem extremizers55 {n : ℕ} (F : Finset (Finset (Fin n)))
    (s : (F : Set (Finset (Fin n))).Sized 5) (no : ¬ F.HasHypergraphMatching 5)
    (sz : F.card = Erdos1020.f n 5 5) :
    (n ≤ 26 → IsComplete F 5 (min n 24)) ∧
    (26 < n → isStar F 5 4) := by
  exact classified (p:=4) (k:=5) (b:=26) (by decide) (by decide)
    local55 (by decide) (by decide +kernel) (by decide +kernel) (by decide) s no sz.ge

theorem before55 : Erdos1020.f 26 5 5 = 42504 := by
  rw [value55]
  decide +kernel
theorem after55 : Erdos1020.f 27 5 5 = 47081 := by
  rw [value55]
  decide +kernel

#print axioms value55
#print axioms extremizers55
#print axioms before55
#print axioms after55
end Five
