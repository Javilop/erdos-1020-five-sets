import Answers
open Finset Nat Erdos1020Proof
open scoped FinsetFamily
set_option maxHeartbeats 2300000
namespace TwoLevels
variable {n k r p b m : ℕ} {F : Family n}

theorem small_value (rn : n < r*k) : Erdos1020.f n r k = n.choose r := by
  let U := (univ : Finset (Fin n)).powersetCard r
  have card : #U = n.choose r := by unfold U;rw [card_powersetCard,card_univ,Fintype.card_fin]
  rw [← card]
  apply le_antisymm
  · apply upper_sup (fun H => ¬ H.HasHypergraphMatching k)
    intro G s _
    exact card_le_card (show G ⊆ U from fun _ h => mem_powersetCard.mpr ⟨subset_univ _,s h⟩)
  · apply floor (Set.sized_powersetCard _ _)
    rintro ⟨M,sub,hc,pw⟩
    have el := card_le_univ (M.biUnion id)
    rw [Fintype.card_fin,card_biUnion pw] at el
    have sc : (∑ A ∈ M, #(id A)) = k * r := by
      calc
        _ = ∑ _A ∈ M, r := Finset.sum_congr rfl fun A ha => (mem_powersetCard.mp (sub ha)).2
        _ = k*r := by simp [hc]
    rw [sc,Nat.mul_comm] at el
    omega

/-- Explicit formula at every n, including populations smaller than one team. -/
theorem transition (hp : 0 < p) (hk : 3 ≤ k)
    (test : LocalBound (p+1) k) (kb : k ≤ b)
    (left : stars b (b-k+1) (p+1) < ((p+1)*k-1).choose (p+1))
    (right : ((p+1)*k-1).choose (p+1) < stars (b+1) (b+1-k+1) (p+1))
    (turn : (p+1)*k-1 ≤ b) (n : ℕ) :
    Erdos1020.f n (p+1) k =
      if n ≤ b then (min n ((p+1)*k-1)).choose (p+1) else stars n (n-k+1) (p+1) := by
  by_cases rn : (p+1)*k ≤ n
  · have kn : k ≤ n := le_trans (Nat.le_mul_of_pos_left k (by omega)) rn
    rw [formula (by omega) (by omega) (by omega) test,
      min_eq_right (by omega : (p+1)*k-1 ≤ n)]
    by_cases h : n ≤ b
    · have h' := (more_centres kn (by omega) h (p:=p)).trans left.le
      exact (max_eq_left h').trans (if_pos h).symm
    have h' := right.le.trans (more_centres (by omega : k ≤ b+1) (by omega) (by omega : b+1 ≤ n))
    exact (max_eq_right h').trans (if_neg h).symm
  rw [small_value (by omega : n < (p+1)*k),if_pos (by omega : n ≤ b),min_eq_left (by omega)]

#print axioms transition
end TwoLevels
