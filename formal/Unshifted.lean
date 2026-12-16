import StarEdges
open Finset Nat Erdos1020Proof
open scoped FinsetFamily
set_option maxHeartbeats 2300000
namespace TwoLevels
variable {n k r p q : ℕ} {F : Family n}

/-- Rigidity can be checked after compression when each model has the linked tails property. -/
theorem lift_rigid {P : Family n → Prop} {value : ℕ} (hr : 0 < r)
    (names : ∀ F : Family n, ∀ σ : Equiv.Perm (Fin n), P (rename σ F) → P F)
    (all : ∀ M : Family n, P M → ∀ i j : Fin n, i ≠ j → Linked M r q i j)
    (last : ∀ M : Family n, Legal M r q → value ≤ #M → IsLeftShifted M → P M)
    (L : Legal F r q) (size : value ≤ #F) : P F := by
  classical
  suffices ∀ w : ℕ, ∀ F : Family n, familyWeight F = w →
      Legal F r q → value ≤ #F → P F from this _ F rfl L size
  intro w
  induction w using Nat.strong_induction_on with
  | _ w ih =>
    intro M hw l m
    by_cases h : IsLeftShifted M
    · exact last M l m h
    · unfold IsLeftShifted at h
      push Not at h
      rcases h with ⟨i,j,ij,A,a,hj,hi,no⟩
      have drop : familyWeight (shift i j M) < w := by
        rw [← hw]
        exact weight_shift_lt i j ij M A a hj hi no
      have dec := ih _ drop (shift i j M) rfl (l.move ij.ne) (by rwa [card_shift])
      exact inverse_general hr names all l ij.ne dec

/-- Equality models for any strict comparison between the two classical examples. -/
theorem shape (hr : 2 ≤ r) (hk : 3 ≤ k) (rn : r*k ≤ n)
    (test : LocalBound r k)
    (s : (F : Set (Finset (Fin n))).Sized r) (nm : ¬ HasMatching F k)
    (sz : max ((r*k-1).choose r) (stars n (n-k+1) r) ≤ #F) :
    (stars n (n-k+1) r < (r*k-1).choose r → IsComplete F r (r*k-1)) ∧
    ((r*k-1).choose r < stars n (n-k+1) r → isStar F r (k-1)) := by
  obtain ⟨p,rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ r by omega)
  rw [Nat.add_comm 1] at *
  obtain ⟨q,rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ k by omega)
  rw [Nat.add_comm 2] at *
  have l : Legal F (p+1) q := ⟨fun _ h => s h,nm⟩
  have hp : 0 < p := by omega
  have hq : 0 < q := by omega
  constructor
  · intro gt
    apply lift_rigid (P:=fun M => IsComplete M (p+1) ((p+1)*(q+2)-1)) (by omega)
      (fun _ _ h => complete_reverse h) (fun _ h => linked_complete (by omega) hq h) _ l sz
    intro M legal count sh
    exact (shifted_shape (F:=M) hp hk rn test (fun _ h => legal.unif _ h) sh legal.free count).1 gt
  · intro gt
    rw [show q+2-1 = q+1 by omega]
    apply lift_rigid (P:=fun M => isStar M (p+1) (q+1)) (by omega)
      (fun _ _ h => star_reverse h) (fun _ h => linked_star hr hq rn h) _ l sz
    intro M legal count sh
    have e := (shifted_shape (F:=M) hp hk rn test (fun _ h => legal.unif _ h) sh legal.free count).2 gt
    rwa [show q+2-1 = q+1 by omega] at e
#print axioms shape
end TwoLevels
