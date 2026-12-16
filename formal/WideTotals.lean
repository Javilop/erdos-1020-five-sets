import WideSeed
open Finset Nat
set_option maxHeartbeats 1500000
namespace TwoLevels.Wide
variable {n p k x y i j a b : ℕ} {H G : Family n}

def both (n p : ℕ) := cap n n p ∪ cap n n (p+1)
def wanted (p a b : ℕ) (H G : Family n) (e : Edge n) : ℤ :=
  (if e ∈ H then (a:ℤ) else 0) - (if e ∈ cap n n (p+1) \ G then (b:ℤ) else 0)
lemma both_card (n p : ℕ) : #(both n p) = n.choose p + n.choose (p+1) := by
  have dj : Disjoint (cap n n p) (cap n n (p+1)) := by
    refine disjoint_left.mpr fun e he h2 => ?_
    have := (mem_powersetCard.mp he).2
    have := (mem_powersetCard.mp h2).2
    omega
  rw [both,card_union_of_disjoint dj,cap_card le_rfl,cap_card le_rfl]

lemma sum_flag (F U : Family n) (t : ℕ) (m : F ⊆ U) :
    (∑ e ∈ U, if e ∈ F then (t:ℤ) else 0) = (#F:ℤ)*t := by
  have e : U.filter (fun x => x ∈ F) = F := by
    ext x; exact (mem_filter.trans (and_iff_right_of_imp fun h => m h))
  rw [← sum_filter,e,sum_const,nsmul_eq_mul]

lemma wanted_sum (h : Allowed n p k H G) (a b : ℕ) :
    (∑ e ∈ both n p, wanted p a b H G e) =
      (#H:ℤ)*a - ((n.choose (p+1) - #G : ℕ):ℤ)*b := by
  have g : cap n n (p+1) \ G ⊆ both n p := sdiff_subset.trans subset_union_right
  have u : H ⊆ both n p := h.small.trans subset_union_left
  simp only [wanted,Finset.sum_sub_distrib,sum_flag _ _ _ g,sum_flag _ _ _ u,
    card_sdiff_of_subset h.large,cap_card le_rfl]

lemma Col.has (v : Col n p x) : readEdge n x ∈ cap n n (width n p x) :=
  mem_powersetCard.mpr ⟨fun z _ => base_mem.mpr z.isLt,v.size⟩
lemma Col.in_both (v : Col n p x) : readEdge n x ∈ both n p := by
  have h := v.has
  unfold width at h
  split at h
  · exact mem_union_left _ h
  · exact mem_union_right _ h

namespace Book
variable {s : Book}

lemma census (v : ∀ x ∈ s.labels, Col n p x) (no : s.labels.Nodup)
    (cnt : s.labels.length = n.choose p + n.choose (p+1)) :
    (s.labels.map (readEdge n)).Nodup ∧ (s.labels.map (readEdge n)).toFinset = both n p := by
  have sep := no.map_on (f := readEdge n) (fun _ hx _ hy e => (v _ hx).separate (v _ hy) e)
  refine ⟨sep,eq_of_subset_of_card_le ?_ ?_⟩
  · intro e he
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp he)
    exact (v x hx).in_both
  · rw [List.toFinset_card_of_nodup sep,List.length_map,cnt,both_card]

lemma pay (h : Allowed n p k H G) (v : ∀ x ∈ s.labels, Col n p x)
    (c : s.covered n p a b = true) :
    ((s.labels.map (readEdge n)).map (wanted p a b H G)).sum ≤ s.value p H G := by
  induction s with
  | leaf w u t =>
    have z := v w List.mem_cons_self
    simp only [labels,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,value,
      wanted,mem_sdiff,covered] at *
    cases lo : low n p w with
    | true =>
      have miss : readEdge n w ∉ cap n n (p+1) := by
        intro he
        have := (mem_powersetCard.mp he).2
        have := (z.lower lo).size
        omega
      simp only [lo,if_true,Nat.ble_eq] at c
      simp only [miss,false_and,if_false,score,lo,if_true]
      split <;> simp only [mul_zero,mul_one] <;> omega
    | false =>
      have miss : readEdge n w ∉ H := by
        intro he
        have := (mem_powersetCard.mp (h.small he)).2
        have := (z.upper lo).size
        omega
      have inc := z.has
      simp only [width,lo,Bool.false_eq_true,if_false] at inc
      simp only [lo,Bool.false_eq_true,if_false,Nat.ble_eq] at c
      simp only [miss,inc,true_and,if_false,score,lo,Bool.false_eq_true]
      split_ifs <;> simp only [mul_zero,mul_one] <;> omega
  | fork l r li ri =>
    simp only [covered,Bool.and_eq_true] at c
    simp only [labels,List.map_append,List.sum_append,value]
    exact add_le_add (li (fun x hx => v x (List.mem_append_left _ hx)) c.1)
      (ri (fun x hx => v x (List.mem_append_right _ hx)) c.2)

theorem close (h : Allowed n p k H G)
    (v : ∀ x ∈ s.labels, Col n p x) (no : s.labels.Nodup)
    (cnt : s.labels.length = n.choose p + n.choose (p+1))
    (c : s.covered n p a b = true) (bnd : s.value p H G ≤ 0) :
    #H * a ≤ (n.choose (p+1) - #G) * b := by
  obtain ⟨sep,all⟩ := census v no cnt
  have w := (pay h v c).trans bnd
  rw [← List.sum_toFinset _ sep,all,wanted_sum h] at w
  exact_mod_cast sub_nonpos.mp w
end Book
end TwoLevels.Wide
