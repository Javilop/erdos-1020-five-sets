import Transitions
import FiveSixSets
open Finset Nat
open scoped FinsetFamily
set_option maxHeartbeats 2600000
namespace FiveSix
open TwoLevels

/-- All populations. For small n, every five-set is allowed. -/
theorem value56 (n : ℕ) :
    Erdos1020.f n 5 6 = if n ≤ 31 then (min n 29).choose 5
      else n.choose 5 - (n-6+1).choose 5 := by
  exact transition (p:=4) (k:=6) (b:=31) (by decide) (by decide)
    local56 (by decide) (by decide +kernel) (by decide +kernel) (by decide) n

/-- Rigidity for every population, with no compression assumption. -/
theorem extremizers56 {n : ℕ} (F : Finset (Finset (Fin n)))
    (s : (F : Set (Finset (Fin n))).Sized 5) (no : ¬ F.HasHypergraphMatching 6)
    (sz : F.card = Erdos1020.f n 5 6) :
    (n ≤ 31 → IsComplete F 5 (min n 29)) ∧
    (31 < n → isStar F 5 5) := by
  exact classified (p:=4) (k:=6) (b:=31) (by decide) (by decide)
    local56 (by decide) (by decide +kernel) (by decide +kernel) (by decide) s no sz.ge

theorem before56 : Erdos1020.f 31 5 6 = 118755 := by
  rw [value56]
  decide +kernel
theorem after56 : Erdos1020.f 32 5 6 = 120646 := by
  rw [value56]
  decide +kernel

#print axioms value56
#print axioms extremizers56
#print axioms before56
#print axioms after56
end FiveSix
