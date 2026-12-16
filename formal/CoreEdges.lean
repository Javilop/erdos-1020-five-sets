import Fill
open Finset Nat
set_option maxHeartbeats 2300000
namespace TwoLevels
variable {n k r q : ℕ}
variable {M F : Family n} {U A B C D Y T : Edge n} {i j : Fin n}

lemma complete_var (h : Variable (U.powersetCard r) r i j A) :
    i ∈ U ∧ j ∉ U ∧ A ⊆ U.erase i ∧ #A = r-1 := by
  obtain ⟨inc,sz⟩ := mem_powersetCard.mp h.yes
  have ai : A ⊆ U := (subset_insert _ _).trans inc
  have v := h.width
  refine ⟨inc (mem_insert_self _ _),?_,?_,by omega⟩
  · intro jU
    exact h.no (mem_powersetCard.mpr ⟨insert_subset jU ai,by rw [card_insert_of_notMem h.right,v]⟩)
  · intro z hz
    exact mem_erase.mpr ⟨fun e => h.left (e ▸ hz),ai hz⟩

lemma core_spare (hr : 0 < r) (sz : #U = r*(q+2)-1)
    (a : Variable (U.powersetCard r) r i j A)
    (b : Variable (U.powersetCard r) r i j B) :
    GoodPair (U.powersetCard r) q (banned i j A B) := by
  let V := insert i (A ∪ B)
  let T := U \ V
  have room : q*r ≤ #T := by
    have := a.width
    have := b.width
    have := card_union_le A B
    have := card_insert_le i (A ∪ B)
    have low := le_card_sdiff V U
    have e : r*(q+2) = q*r + 2*r := by ring
    unfold T
    unfold V at low ⊢
    omega
  have ut : Disjoint (banned i j A B) T := by
    refine disjoint_left.mpr fun x hx xt => ?_
    have e := mem_sdiff.mp xt
    have no := (complete_var a).2.1
    rcases mem_banned.mp hx with rfl|rfl|ha|hb
    · exact e.2 (mem_insert_self _ _)
    · exact no e.1
    · exact e.2 (mem_insert_of_mem (mem_union_left _ ha))
    · exact e.2 (mem_insert_of_mem (mem_union_right _ hb))
  obtain ⟨C,c,cc⟩ := exists_subset_card_eq (show q ≤ #T by
    have := Nat.mul_le_mul_left q hr;omega)
  apply fill hr c cc room ut
  intro X xt sz _
  exact mem_powersetCard.mpr ⟨xt.trans sdiff_subset,sz⟩

theorem linked_complete (hr : 0 < r) (hq : 0 < q)
    (model : IsComplete M r (r*(q+2)-1)) (i j : Fin n) (_ne : i ≠ j) :
    Linked M r q i j := by
  obtain ⟨U,sz,rfl⟩ := model
  by_cases some : ∃ A, Variable (U.powersetCard r) r i j A
  · obtain ⟨A,v⟩ := some
    obtain ⟨hi,hj,_,_⟩ := complete_var v
    apply linked_of_layer hr (T:=U.erase i)
    · rw [card_erase_of_mem hi,sz]
      have := Nat.mul_le_mul_left r hq
      have e : r*(q+2) = r*q+2*r := by ring
      omega
    · intro B
      refine ⟨fun b => (complete_var b).2.2,?_⟩
      rintro ⟨sub,bc⟩
      have nb : i ∉ B := fun h => notMem_erase i U (sub h)
      have ub : B ⊆ U := sub.trans (erase_subset _ _)
      refine ⟨by omega,nb,fun h => hj (ub h),?_,?_⟩
      · exact mem_powersetCard.mpr ⟨insert_subset hi ub,by rw [card_insert_of_notMem nb];omega⟩
      · exact fun a => hj ((mem_powersetCard.mp a).1 (mem_insert_self _ _))
    exact fun _ _ a b _ => core_spare hr sz a b
  intro P coh A B a _
  exact (some ⟨A,a⟩).elim

lemma complete_reverse {σ : Equiv.Perm (Fin n)} (h : IsComplete (rename σ F) r k) :
    IsComplete F r k := by
  obtain ⟨U,u,e⟩ := h
  refine ⟨U.map σ.symm.toEmbedding,by rwa [card_map],?_⟩
  refine eq_of_subset_of_card_le ?_ ?_
  · intro A a
    have v : A.map σ.toEmbedding ∈ U.powersetCard r := by
      rw [← e];exact mem_image_of_mem _ a
    have ⟨sub,sz⟩ := mem_powersetCard.mp v
    rw [card_map] at sz
    have sm : (A.map σ.toEmbedding).map σ.symm.toEmbedding ⊆ U.map σ.symm.toEmbedding := map_subset_map.mpr sub
    rw [rename_back] at sm
    exact mem_powersetCard.mpr ⟨sm,sz⟩
  have c := congrArg Finset.card e
  rw [rename_size,card_powersetCard] at c
  rw [card_powersetCard,card_map,c]
#print axioms linked_complete
end TwoLevels
