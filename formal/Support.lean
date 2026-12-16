import CapSlice
open Finset Nat
namespace TwoLevels
set_option maxHeartbeats 1500000
variable {k q n t d : ℕ}

theorem step (h : 0 < k) (p : k ≤ t) :
    k * t.choose k = (t + 1 - k) * t.choose (k-1) := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
  rw [Nat.succ_sub_one, Nat.add_sub_add_right]
  have lt : i ≤ t := by omega
  have eq := Nat.add_one_mul_choose_eq t i
  rw [Nat.choose_succ_succ] at eq
  have f : t-i+i=t := Nat.sub_add_cancel lt
  nlinarith [congrArg (fun z => z * t.choose i) f]

theorem past (h : 0 < k) (h1 : k ≤ d) (hd : d ≤ q) :
    k * q.choose (k+1) + (q + 1 - k) * d.choose k ≤
      k * d.choose (k+1) + (q + 1 - k) * q.choose k := by
  suffices ∀ t, d ≤ t → t ≤ q →
    k * t.choose (k+1) + (q+1-k) * d.choose k ≤
    k * d.choose (k+1) + (q+1-k) * t.choose k from this q hd le_rfl
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => exact fun _ => le_rfl
  | succ t ht ih =>
    intro ts
    have le : t ≤ q := by omega
    have f : k * t.choose k ≤ (q+1-k) * t.choose (k-1) :=
      (step h (h1.trans ht)).le.trans (Nat.mul_le_mul_right _ (by omega))
    rw [Nat.choose_succ_succ, Nat.choose_succ_left t k h]
    nlinarith [ih le]

theorem future (h : 0 < k) (h1 : k ≤ q) (hq : q ≤ n) :
    k * q.choose (k+1) + (q+1-k) * n.choose k ≤
    k * n.choose (k+1) + (q+1-k) * q.choose k := by
  induction n, hq using Nat.le_induction with
  | base => exact le_rfl
  | succ t ht ih =>
    have f : (q+1-k) * t.choose (k-1) ≤ k * t.choose k :=
      (Nat.mul_le_mul_right _ (show q+1-k ≤ t+1-k by omega)).trans (step h (h1.trans ht)).ge
    rw [Nat.choose_succ_succ t k,Nat.choose_succ_left t k h]
    nlinarith

theorem scalar {a b A B x y u : ℕ} (h : 0 < k)
    (ax : a ≤ x) (bx : x ≤ A) (ay : b ≤ y) (by1 : y ≤ B)
    (l : k*x + u*b ≤ k*a + u*y) (r : k*x + u*B ≤ k*A + u*y) :
    (B-y)*(A-a) ≤ (A-x)*(B-b) := by
  have hu : k*(x-a) ≤ u*(y-b) := by
    rw [Nat.mul_sub,Nat.mul_sub]
    omega
  have hv : u*(B-y) ≤ k*(A-x) := by
    rw [Nat.mul_sub,Nat.mul_sub]
    omega
  have e : (B-y)*(x-a) ≤ (A-x)*(y-b) := by
    apply Nat.le_of_mul_le_mul_left _ h
    calc
      _ = (B-y)*(k*(x-a)) := by ring
      _ ≤ (B-y)*(u*(y-b)) := Nat.mul_le_mul_left _ hu
      _ = (u*(B-y))*(y-b) := by ring
      _ ≤ (k*(A-x))*(y-b) := Nat.mul_le_mul_right _ hv
      _ = _ := by ring
  rw [show A-a = (A-x)+(x-a) by omega, show B-b=(B-y)+(y-b) by omega]
  rw [Nat.mul_add,Nat.mul_add,Nat.mul_comm (B-y) (A-x)]
  exact Nat.add_le_add_left e _
end TwoLevels
