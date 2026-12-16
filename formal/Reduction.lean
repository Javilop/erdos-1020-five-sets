import Restrict
open Finset Nat
open scoped FinsetFamily
set_option maxHeartbeats 1500000
namespace TwoLevels
variable {n r k : ℕ} {F : Layer n}

/-- This finite assertion lives only on kr-1 labels, regardless of n. -/
def LocalBound (r k : ℕ) : Prop :=
  PlaneAt (r*k-1) (r*k-1) (k*(r-1)) (r-1) k

/-- Single finite sufficient condition per pair (r,k), uniform over all n. -/
theorem arbitrary_n (hr : 2 ≤ r) (hk : 2 ≤ k) (test : LocalBound r k)
    (s : (F : Set (Finset (Fin n))).Sized r) (hm : ¬ HasMatching F k) :
    #F ≤ max ((r*k-1).choose r) (n.choose r - (n-k+1).choose r) := by
  by_cases sm : n ≤ r*k-1
  · exact (size_ub s).trans ((Nat.choose_le_choose _ sm).trans (le_max_left _ _))
  have mn : r*k-1 < n := by omega
  have e : k*(r-1) + k = r*k := by
    conv => rhs; rw [Nat.mul_comm]
    have := Nat.sub_add_cancel (by omega : 1 ≤ r)
    nlinarith
  have lt : r-1 < k*(r-1) := by
    have := Nat.mul_le_mul_right (r-1) hk
    omega
  have dlt : k*(r-1) < r*k-1 := by omega
  have ss : (F : Set (Finset (Fin n))).Sized (r-1+1) := by
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ r)]
  have uh := from_plane (by omega : 0 < r-1) lt dlt mn (by omega : 0 < k)
    (inflate mn.le test) ss hm
  rw [Nat.sub_add_cancel (by omega : 1 ≤ r),
      show k*(r-1)+(n-(r*k-1))=n-k+1 by omega] at uh
  exact uh

theorem upper_5_5_conditional (test : LocalBound 5 5)
    (s : (F : Set (Finset (Fin n))).Sized 5) (hm : ¬ HasMatching F 5) :
    #F ≤ max 42504 (n.choose 5 - (n-5+1).choose 5) :=
  arbitrary_n (by decide : 2 ≤ 5) (by decide : 2 ≤ 5) test s hm

#print axioms arbitrary_n
#print axioms upper_5_5_conditional
end TwoLevels
