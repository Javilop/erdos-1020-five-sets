import Relative
open Finset Nat Finset.Colex
open scoped FinsetFamily
set_option maxHeartbeats 2600000
namespace TwoLevels
variable {n d k p q : ℕ} {F : Layer n}

/-- Below the size of a complete p-layer the local LYM bound on
d points is strict. The ground set of F need not have size d. -/
theorem strict_lower (hp : 0 < p) (pd : p ≤ d) (dn : d ≤ n)
    (s : (F : Set (Finset (Fin n))).Sized p) (pos : 0 < #F) (lt : #F < d.choose p) :
    p * #F < (d+1-p) * #(∂ F) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  obtain ⟨C,sc,e⟩ := initial_of_card (k+1) #F n (size_ub s)
  have sh := kruskal_katona s e.le sc
  let P := fun t : ℕ => t.choose (k+1) ≤ #C
  let q := Nat.findGreatest P d
  have pq : k+1 ≤ q := Nat.le_findGreatest (P:=P) pd (by
    unfold P;rw [e,Nat.choose_self];exact pos)
  have f : q.choose (k+1) ≤ #C := Nat.findGreatest_spec (P:=P) pd (by
    unfold P;rw [e,Nat.choose_self];exact pos)
  have qlt : q < d := lt_of_le_of_ne (Nat.findGreatest_le (P:=P) d)
    (by intro eq; rw [eq,e] at f;exact (not_le_of_gt lt) f)
  have qn := qlt.trans_le dn
  have f' : #C < (q+1).choose (k+1) := by
    by_contra! h
    have qbig : q+1 ≤ q := Nat.le_findGreatest (P:=P) qlt h
    omega
  have u : cap n q (k+1) ⊆ C :=
    init_sub (cap_init ..) sc (by rw [cap_card qn.le];exact f)
  have v : C ⊆ cap n (q+1) (k+1) :=
    init_sub sc (cap_init ..) (by rw [cap_card qn];exact f'.le)
  have low : q.choose k ≤ #(∂ C) :=
    (cap_card qn.le).ge.trans (card_le_card (all_shadow u pq qn.le))
  have b := slice_bound sc qn u v pq
  rw [Nat.sub_mul,Nat.sub_mul] at b
  have le1 := Nat.mul_le_mul_right k f
  have le2 := Nat.mul_le_mul_right (q+1-k) low
  have rel := step hp pq
  rw [Nat.succ_sub_one] at rel
  rw [Nat.choose_succ_succ] at f'
  have e1 : q+1-k = (q+1-(k+1))+1 := by omega
  have raw : (k+1) * #C < (q+1-k) * #(∂ C) := by
    have qeq : (q+1-k) * q.choose k = (k+1) * q.choose (k+1) + q.choose k := by
      rw [rel]
      rw [e1, Nat.add_mul,one_mul]
    have b' : #C * k + q.choose k * (q+1-k) ≤
        q.choose (k+1) * k + #(∂ C) * (q+1-k) := by omega
    nlinarith only [b',qeq,f']
  rw [← e]
  exact raw.trans_le (Nat.mul_le_mul (by omega) sh)

/-- The adjacent chord in a form that also applies to every (p+1)-family
up to the endpoint, without a lower bound on its shadow. -/
theorem bridge_shadow (hp : 0 < p) (pd : p < d) (dn : d+1 ≤ n)
    (s : (F : Set (Finset (Fin n))).Sized (p+1))
    (lo : d.choose (p+1) ≤ #F) (_hi : #F ≤ (d+1).choose (p+1)) :
    ((d+1).choose p - #(∂ F)) * (d+1-p) ≤ ((d+1).choose (p+1)-#F) * p := by
  have ch := cap_chord hp pd (Nat.le_succ d) dn s lo
  have e1 : (d+1).choose (p+1) - d.choose (p+1) = d.choose p := by
    rw [Nat.choose_succ_succ];exact Nat.add_sub_cancel _ _
  have e2 : (d+1).choose p - d.choose p = d.choose (p-1) := by
    obtain ⟨q,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
    rw [Nat.choose_succ_succ,Nat.succ_sub_one];exact Nat.add_sub_cancel _ _
  rw [e1,e2] at ch
  have rel := step hp pd.le
  apply Nat.le_of_mul_le_mul_right _ (Nat.choose_pos pd.le)
  calc
    _ = ((d+1).choose p - #(∂ F)) * d.choose p * (d+1-p) := by ring
    _ ≤ ((d+1).choose (p+1)-#F) * d.choose (p-1) * (d+1-p) := Nat.mul_le_mul_right _ ch
    _ = _ := by rw [Nat.mul_assoc, Nat.mul_comm (d.choose (p-1)),← rel,← Nat.mul_assoc]
end TwoLevels
