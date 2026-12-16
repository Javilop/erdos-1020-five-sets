import Schedule
import Plane
open Finset Nat Erdos1020Proof
set_option maxHeartbeats 1500000
namespace TwoLevels
variable {n p k : ℕ} {H G : Family n}

/-- A mixed matching can be enlarged to one in which exactly one part is small. -/
theorem Allowed.no_mix (h : Allowed n p k H G) (eq : n+1 = k*(p+1)) :
    ¬ HasMatching (H ∪ G) k := by
  classical
  rintro ⟨M,sub,sz,pw⟩
  let pool := ((H ∪ G).powerset).filter fun D : Family n =>
    #D = k ∧ (D : Set (Edge n)).PairwiseDisjoint id
  have pm : M ∈ pool := mem_filter.mpr ⟨mem_powerset.mpr sub,sz,pw⟩
  obtain ⟨D,inD,mx⟩ := exists_max_image pool (fun C => ∑ B ∈ C, #B) ⟨M,pm⟩
  obtain ⟨f,ds,dp⟩ := mem_filter.mp inD
  have df := mem_powerset.mp f
  have sizeH : ∀ A ∈ H, #A = p := fun _ ha => (mem_powersetCard.mp (h.small ha)).2
  have sizeG : ∀ A ∈ G, #A = p+1 := fun _ ha => (mem_powersetCard.mp (h.large ha)).2
  have sizeD : ∀ A ∈ D, #A ≤ p+1 := by
    intro A ha
    rcases mem_union.mp (df ha) with z|z
    · exact (sizeH A z).le.trans (Nat.le_succ p)
    · exact (sizeG A z).le
  have u := card_le_univ (D.biUnion id)
  rw [card_biUnion dp,Fintype.card_fin] at u
  change (∑ A ∈ D, #A) ≤ n at u
  have ex : ∃ A ∈ D, A ∉ G := by
    by_contra! hno
    have e : (∑ A ∈ D, #A) = k*(p+1) := by
      calc
        _ = ∑ _A ∈ D, (p+1) := Finset.sum_congr rfl fun A ha => sizeG A (hno A ha)
        _ = _ := by simp [ds]
    omega
  obtain ⟨A,ha,nag⟩ := ex
  have ah : A ∈ H := (mem_union.mp (df ha)).resolve_right nag
  have asz := sizeH A ah
  have sep : ∀ B ∈ D.erase A, Disjoint A B := fun _ hb =>
    dp ha (mem_of_mem_erase hb) (ne_of_mem_erase hb).symm
  have dc : #(D.erase A) = k-1 := by rw [card_erase_of_mem ha,ds]
  by_cases allG : D.erase A ⊆ G
  · exact h.avoid A ah _ allG dc (fun _ hx _ hy ne => dp (mem_of_mem_erase hx) (mem_of_mem_erase hy) ne) sep
  obtain ⟨B,hb,bg⟩ := not_subset.mp allG
  have bh : B ∈ H := (mem_union.mp (df (mem_of_mem_erase hb))).resolve_right bg
  have lt : (∑ e ∈ D.erase A, #e) < (∑ _e ∈ D.erase A, (p+1)) :=
    Finset.sum_lt_sum (fun e he => sizeD e (mem_of_mem_erase he))
      ⟨B,hb,(sizeH B bh).trans_lt (Nat.lt_succ_self _)⟩
  have hk : 1 ≤ k := by rw [← ds]; exact card_pos.mpr ⟨A,ha⟩
  have ee : k*(p+1) = (k-1)*(p+1)+(p+1) := by
    conv => lhs; lhs; rw [← Nat.sub_add_cancel hk]
    rw [Nat.add_mul,one_mul]
  have sumD := Finset.add_sum_erase D (fun e => #e) ha
  have free : #(D.biUnion id) < #(univ : Finset (Fin n)) := by
    rw [card_biUnion dp,card_univ,Fintype.card_fin]
    simp only [sum_const,smul_eq_mul,dc] at lt
    simp only [id_eq]
    omega
  obtain ⟨z,_,uz⟩ := exists_mem_notMem_of_card_lt_card free
  have away : ∀ e ∈ D, z ∉ e := fun e he hz => uz (mem_biUnion.mpr ⟨e,he,hz⟩)
  let C := insert z A
  have csz : #C = p+1 := (card_insert_of_notMem (away A ha)).trans (by rw [asz])
  have cg : C ∈ G := h.up A ah C (mem_powersetCard.mpr
    ⟨fun x _ => base_mem.mpr x.isLt,csz⟩) (subset_insert _ _)
  have noC : C ∉ D.erase A := fun hC => away C (mem_of_mem_erase hC) (mem_insert_self _ _)
  have csep : ∀ e ∈ D.erase A, Disjoint C e := fun e he =>
    disjoint_insert_left.mpr ⟨away e (mem_of_mem_erase he),sep e he⟩
  have part : insert C (D.erase A) ∈ pool := by
    refine mem_filter.mpr ⟨mem_powerset.mpr
      (insert_subset (mem_union_right _ cg) ((erase_subset _ _).trans df)),?_,?_⟩
    · rw [card_insert_of_notMem noC,dc];omega
    intro X hx Y hy ne
    rcases mem_insert.mp hx with rfl|hx
    · rcases mem_insert.mp hy with rfl|hy
      · exact (ne rfl).elim
      · exact csep Y hy
    rcases mem_insert.mp hy with rfl|hy
    · exact (csep X hx).symm
    exact dp (mem_of_mem_erase hx) (mem_of_mem_erase hy) ne
  have b := mx _ part
  rw [sum_insert noC,csz] at b
  omega

theorem Allowed.block (h : Allowed n p k H G) (eq : n+1 = k*(p+1)) (pos : 0 < p)
    (A : Fin k → Edge n) (ha : ∀ i, A i ∈ H ∪ G)
    (ok : ∀ t ≤ n, ∑ i, occ (A i) t ≤ t) : False := by
  apply h.no_mix eq
  apply schedule _ _ A ha ok
  · intro i j ij e he hj hi
    rcases mem_union.mp he with z|z
    · exact mem_union_left _ (h.shiftH i j ij e z hj hi)
    · exact mem_union_right _ (h.shiftG i j ij e z hj hi)
  · intro e he
    rcases mem_union.mp he with z|z
    · rw [(mem_powersetCard.mp (h.small z)).2]; exact pos
    · rw [(mem_powersetCard.mp (h.large z)).2]; omega

#print axioms Allowed.block
end TwoLevels
