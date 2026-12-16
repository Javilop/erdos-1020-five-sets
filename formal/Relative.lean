import Chord
open Finset Nat Finset.Colex
open scoped FinsetFamily
set_option maxHeartbeats 1500000
namespace TwoLevels
variable {n d k m : ℕ}

theorem cap_chord_init {F : Layer n} (hk : 0 < k) (kd : k < d) (dn : d ≤ m) (mn : m ≤ n)
    (s : IsInitSeg F (k+1)) (h : d.choose (k+1) ≤ #F) :
    (m.choose k - #(∂ F)) * (m.choose (k+1) - d.choose (k+1)) ≤
      (m.choose (k+1) - #F) * (m.choose k - d.choose k) := by
  have sn : (∂ F : Set (Finset (Fin n))).Sized k := by
    simpa using Set.Sized.shadow s.1
  have lo : cap n d (k+1) ⊆ F :=
    init_sub (cap_init ..) s (by rwa [cap_card (dn.trans mn)])
  have hy : d.choose k ≤ #(∂ F) :=
    (cap_card (dn.trans mn)).ge.trans (card_le_card (all_shadow lo kd (dn.trans mn)))
  by_cases full : m.choose (k+1) ≤ #F
  · have l : cap n m (k+1) ⊆ F := init_sub (cap_init ..) s (by rwa [cap_card mn])
    have e : m.choose k ≤ #(∂ F) :=
      (cap_card mn).ge.trans (card_le_card (all_shadow l (by omega) mn))
    rw [Nat.sub_eq_zero_of_le e, Nat.zero_mul]
    exact Nat.zero_le _
  let P := fun t : ℕ => t.choose (k+1) ≤ #F
  let q := Nat.findGreatest P m
  have dq : d ≤ q := Nat.le_findGreatest (P:=P) dn h
  have qn : q ≤ m := Nat.findGreatest_le _
  have f : q.choose (k+1) ≤ #F := Nat.findGreatest_spec (P:=P) dn h
  have qlt : q < m := lt_of_le_of_ne qn (by intro e; rw [e] at f; exact full f)
  have f' : #F ≤ (q+1).choose (k+1) := by
    by_contra! h'
    have g : q+1 ≤ q := Nat.le_findGreatest (P:=P) qlt h'.le
    omega
  have u : cap n q (k+1) ⊆ F := init_sub (cap_init ..) s (by rwa [cap_card (qn.trans mn)])
  have v : F ⊆ cap n (q+1) (k+1) :=
    init_sub s (cap_init ..) (by rwa [cap_card ((Nat.succ_le_of_lt qlt).trans mn)])
  have fy : q.choose k ≤ #(∂ F) :=
    (cap_card (qn.trans mn)).ge.trans (card_le_card (all_shadow u (by omega) (qn.trans mn)))
  have con := slice_bound s (qlt.trans_le mn) u v (by omega)
  have raw : k * #F + (q+1-k) * q.choose k ≤ k * q.choose (k+1) + (q+1-k) * #(∂ F) := by
    rw [Nat.mul_comm, Nat.mul_comm (q+1-k), Nat.mul_comm k, Nat.mul_comm (q+1-k)]
    rw [Nat.sub_mul,Nat.sub_mul] at con
    have := Nat.mul_le_mul_right k f
    have := Nat.mul_le_mul_right (q+1-k) fy
    omega
  by_cases sy : m.choose k ≤ #(∂ F)
  · rw [Nat.sub_eq_zero_of_le sy, Nat.zero_mul]; exact Nat.zero_le _
  apply scalar (u:=q+1-k) hk h (by omega) hy (by omega)
  · have := past hk kd.le dq
    omega
  · have := future hk (kd.le.trans dq) qn
    omega

/-- An integral version of the chord inequality between the shadows of two complete layers. -/
theorem cap_chord {F : Layer n} (hk : 0 < k) (kd : k < d) (dn : d ≤ m) (mn : m ≤ n)
    (s : (F : Set (Finset (Fin n))).Sized (k+1)) (h : d.choose (k+1) ≤ #F) :
    (m.choose k - #(∂ F)) * (m.choose (k+1) - d.choose (k+1)) ≤
      (m.choose (k+1) - #F) * (m.choose k - d.choose k) := by
  obtain ⟨C,sc,e⟩ := initial_of_card (k+1) #F n (size_ub s)
  have sh := kruskal_katona s e.le sc
  have val := cap_chord_init hk kd dn mn sc (h.trans e.ge)
  rw [e] at val
  exact (Nat.mul_le_mul_right _ (Nat.sub_le_sub_left sh _)).trans val
#print axioms cap_chord
end TwoLevels
