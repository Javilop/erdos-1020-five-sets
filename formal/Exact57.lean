import Transitions
import FiveSevenSets
open Finset Nat
open scoped FinsetFamily
set_option maxHeartbeats 2600000
namespace FiveSeven
open TwoLevels

/-- All populations. For small n, every five-set is allowed. -/
theorem value57 (n : ℕ) :
    Erdos1020.f n 5 7 = if n ≤ 37 then (min n 34).choose 5
      else n.choose 5 - (n-7+1).choose 5 := by
  exact transition (p:=4) (k:=7) (b:=37) (by decide) (by decide)
    local57 (by decide) (by decide +kernel) (by decide +kernel) (by decide) n

/-- Rigidity for every population, with no compression assumption. -/
theorem extremizers57 {n : ℕ} (F : Finset (Finset (Fin n)))
    (s : (F : Set (Finset (Fin n))).Sized 5) (no : ¬ F.HasHypergraphMatching 7)
    (sz : F.card = Erdos1020.f n 5 7) :
    (n ≤ 37 → IsComplete F 5 (min n 34)) ∧
    (37 < n → isStar F 5 6) := by
  exact classified (p:=4) (k:=7) (b:=37) (by decide) (by decide)
    local57 (by decide) (by decide +kernel) (by decide +kernel) (by decide) s no sz.ge

theorem before57 : Erdos1020.f 37 5 7 = 278256 := by
  rw [value57]
  decide +kernel
theorem after57 : Erdos1020.f 38 5 7 = 300566 := by
  rw [value57]
  decide +kernel

#print axioms value57
#print axioms extremizers57
#print axioms before57
#print axioms after57
end FiveSeven
