import Unshifted
import Formula
open Finset Nat Erdos1020Proof
open scoped FinsetFamily
set_option maxHeartbeats 2300000
namespace TwoLevels
variable {n k r p b m : ℕ} {F : Family n}

lemma more_centres (hk : k ≤ m) (kp : 0 < k) (mn : m ≤ n) :
    stars m (m-k+1) (p+1) ≤ stars n (n-k+1) (p+1) := by
  induction n,mn using Nat.le_induction with
  | base => exact le_rfl
  | succ n le ih =>
    refine ih.trans ?_
    unfold stars
    rw [show (n+1)-k+1 = (n-k+1)+1 by omega,Nat.choose_succ_succ n p,Nat.choose_succ_succ (n-k+1) p]
    simp only [Nat.succ_eq_add_one]
    have := Nat.choose_le_choose p (show n-k+1 ≤ n by omega)
    omega

/-- All extremizers on the two sides of an integral transition, including small n. -/
theorem classified (hp : 0 < p) (hk : 3 ≤ k)
    (test : LocalBound (p+1) k) (kb : k ≤ b)
    (left : stars b (b-k+1) (p+1) < ((p+1)*k-1).choose (p+1))
    (right : ((p+1)*k-1).choose (p+1) < stars (b+1) (b+1-k+1) (p+1))
    (turn : (p+1)*k-1 ≤ b)
    (s : (F : Set (Finset (Fin n))).Sized (p+1)) (nm : ¬ HasMatching F k)
    (sz : Erdos1020.f n (p+1) k ≤ #F) :
    (n ≤ b → IsComplete F (p+1) (min n ((p+1)*k-1))) ∧
    (b < n → isStar F (p+1) (k-1)) := by
  by_cases rn : (p+1)*k ≤ n
  · have kn : k ≤ n := le_trans (Nat.le_mul_of_pos_left k (by omega)) rn
    rw [formula (by omega) (by omega) (by omega) test] at sz
    obtain ⟨hl,hr⟩ := shape (by omega) hk rn test s nm sz
    rw [min_eq_right (by omega : (p+1)*k-1 ≤ n)]
    exact ⟨fun h => hl (lt_of_le_of_lt (more_centres kn (by omega) h) left),
      fun h => hr (lt_of_lt_of_le right (more_centres (by omega : k ≤ b+1) (by omega) h))⟩
  let U := (univ : Finset (Fin n)).powersetCard (p+1)
  have su : F ⊆ U := fun _ h => mem_powersetCard.mpr ⟨subset_univ _,s h⟩
  have eq : F = U := by
    refine eq_of_subset_of_card_le su ((floor ?_ ?_).trans sz)
    · exact fun _ h => (mem_powersetCard.mp h).2
    · rintro ⟨M,sub,hc,pw⟩
      have el := card_le_univ (M.biUnion id)
      rw [Fintype.card_fin,card_biUnion pw] at el
      have sc : (∑ A ∈ M, #(id A)) = k * (p+1) := by
        calc
          _ = ∑ _A ∈ M, (p+1) := Finset.sum_congr rfl fun A ha => (mem_powersetCard.mp (sub ha)).2
          _ = k*(p+1) := by simp [hc]
      rw [sc,Nat.mul_comm] at el
      exact rn el
  refine ⟨fun _ => ⟨univ,by rw [card_univ,Fintype.card_fin,min_eq_left (by omega)],eq⟩,
    fun h => False.elim (by omega)⟩
#print axioms classified
end TwoLevels
