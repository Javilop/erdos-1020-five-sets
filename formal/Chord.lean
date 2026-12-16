import Contact
import Support
open Finset Nat Finset.Colex
open scoped FinsetFamily
set_option maxHeartbeats 1500000
namespace TwoLevels
variable {n d k : ℕ}

theorem size_ub {F : Layer n} (s : (F : Set (Finset (Fin n))).Sized k) :
    #F ≤ n.choose k := by
  have sub : F ⊆ cap n n k :=
    fun a ha => mem_powersetCard.mpr ⟨fun z _ => base_mem.mpr z.isLt,s ha⟩
  exact (card_le_card sub).trans (cap_card le_rfl).le

theorem chord_init {F : Layer n} (hk : 0 < k) (kd : k < d) (dn : d ≤ n)
    (s : IsInitSeg F (k+1)) (h : d.choose (k+1) ≤ #F) :
    (n.choose k - #(∂ F)) * (n.choose (k+1) - d.choose (k+1)) ≤
      (n.choose (k+1) - #F) * (n.choose k - d.choose k) := by
  have sn : (∂ F : Set (Finset (Fin n))).Sized k := by
    simpa using Set.Sized.shadow s.1
  have lo : cap n d (k+1) ⊆ F :=
    init_sub (cap_init ..) s (by rwa [cap_card dn])
  have hy : d.choose k ≤ #(∂ F) :=
    (cap_card dn).ge.trans (card_le_card (all_shadow lo kd dn))
  by_cases full : n.choose (k+1) ≤ #F
  · have l : cap n n (k+1) ⊆ F := init_sub (cap_init ..) s (by rwa [cap_card le_rfl])
    have e : n.choose k ≤ #(∂ F) :=
      (cap_card le_rfl).ge.trans (card_le_card (all_shadow l (by omega) le_rfl))
    rw [Nat.sub_eq_zero_of_le e, Nat.zero_mul]
    exact Nat.zero_le _
  let P := fun t : ℕ => t.choose (k+1) ≤ #F
  let q := Nat.findGreatest P n
  have dq : d ≤ q := Nat.le_findGreatest (P:=P) dn h
  have qn : q ≤ n := Nat.findGreatest_le _
  have f : q.choose (k+1) ≤ #F := Nat.findGreatest_spec (P:=P) dn h
  have qlt : q < n := lt_of_le_of_ne qn (by intro e; rw [e] at f; exact full f)
  have f' : #F ≤ (q+1).choose (k+1) := by
    by_contra! h'
    have g : q+1 ≤ q := Nat.le_findGreatest (P:=P) qlt h'.le
    omega
  have u : cap n q (k+1) ⊆ F := init_sub (cap_init ..) s (by rwa [cap_card qn])
  have v : F ⊆ cap n (q+1) (k+1) :=
    init_sub s (cap_init ..) (by rwa [cap_card (Nat.succ_le_of_lt qlt)])
  have fy : q.choose k ≤ #(∂ F) :=
    (cap_card qn).ge.trans (card_le_card (all_shadow u (by omega) qn))
  have con := slice_bound s qlt u v (by omega)
  have raw : k * #F + (q+1-k) * q.choose k ≤ k * q.choose (k+1) + (q+1-k) * #(∂ F) := by
    rw [Nat.mul_comm, Nat.mul_comm (q+1-k), Nat.mul_comm k, Nat.mul_comm (q+1-k)]
    rw [Nat.sub_mul,Nat.sub_mul] at con
    have := Nat.mul_le_mul_right k f
    have := Nat.mul_le_mul_right (q+1-k) fy
    omega
  apply scalar (u:=q+1-k) hk h (size_ub s.1) hy (size_ub sn)
  · have := past hk kd.le dq
    omega
  · have := future hk (kd.le.trans dq) qn
    omega

/-- An integral version of the chord inequality between the shadows of two complete layers. -/
theorem chord {F : Layer n} (hk : 0 < k) (kd : k < d) (dn : d ≤ n)
    (s : (F : Set (Finset (Fin n))).Sized (k+1)) (h : d.choose (k+1) ≤ #F) :
    (n.choose k - #(∂ F)) * (n.choose (k+1) - d.choose (k+1)) ≤
      (n.choose (k+1) - #F) * (n.choose k - d.choose k) := by
  obtain ⟨C,sc,e⟩ := initial_of_card (k+1) #F n (size_ub s)
  have sh := kruskal_katona s e.le sc
  have val := chord_init hk kd dn sc (h.trans e.ge)
  rw [e] at val
  exact (Nat.mul_le_mul_right _ (Nat.sub_le_sub_left sh _)).trans val
#print axioms chord
end TwoLevels
