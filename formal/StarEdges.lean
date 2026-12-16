import CoreEdges
open Finset Nat
set_option maxHeartbeats 2300000
namespace TwoLevels
variable {n k r q : ℕ}
variable {M F : Family n} {U A B C D Y T : Edge n} {i j : Fin n}

lemma centres_var (model : ∀ X : Edge n, X ∈ M ↔ #X = r ∧ ¬ Disjoint X C)
    (a : Variable M r i j A) :
    i ∈ C ∧ j ∉ C ∧ Disjoint A C := by
  have yes := ((model _).mp a.yes).2
  have no : Disjoint (insert j A) C := by
    by_contra v
    exact a.no ((model _).mpr ⟨by rw [card_insert_of_notMem a.right,a.width],v⟩)
  have miss := no.mono_left (subset_insert _ _)
  refine ⟨?_,fun w => disjoint_left.mp no (mem_insert_self _ _) w,miss⟩
  by_contra hi
  refine yes (disjoint_left.mpr ?_)
  intro x hx h
  rcases mem_insert.mp hx with e|e
  · exact hi (e ▸ h)
  exact disjoint_left.mp miss e h

lemma star_spare (hr : 0 < r) (rn : r*(q+2) ≤ n) (sz : #C = q+1)
    (model : ∀ X : Edge n, X ∈ M ↔ #X = r ∧ ¬ Disjoint X C)
    (a : Variable M r i j A) (b : Variable M r i j B) :
    GoodPair M q (banned i j A B) := by
  let T := univ \ banned i j A B
  obtain ⟨ic,nj,da⟩ := centres_var model a
  obtain ⟨_,_,db⟩ := centres_var model b
  have ct : C.erase i ⊆ T := by
    intro x hx
    have ⟨xi,xc⟩ := mem_erase.mp hx
    refine mem_sdiff.mpr ⟨mem_univ _,fun h => ?_⟩
    rcases mem_banned.mp h with h|h|h|h
    · exact xi h
    · exact nj (h ▸ xc)
    · exact disjoint_left.mp da h xc
    · exact disjoint_left.mp db h xc
  have room : q*r ≤ #T := by
    unfold T
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
    have := ban_card a b
    have : r*(q+2) = q*r + 2*r := by ring
    omega
  apply fill hr ct (by rw [card_erase_of_mem ic,sz];omega) room sdiff_disjoint.symm
  intro X _ s mx
  exact (model _).mpr ⟨s,fun v => mx (v.mono_right (erase_subset _ _))⟩

theorem linked_star (hr : 2 ≤ r) (hq : 0 < q) (rn : r*(q+2) ≤ n)
    (model : isStar M r (q+1)) (i j : Fin n) (_ne : i ≠ j) :
    Linked M r q i j := by
  obtain ⟨C,sz,h⟩ := model
  by_cases some : ∃ A, Variable M r i j A
  · obtain ⟨A,v⟩ := some
    obtain ⟨ic,nj,_⟩ := centres_var h v
    apply linked_of_layer (by omega) (T:=univ \ insert j C)
    · rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,
        card_insert_of_notMem nj,sz]
      have := Nat.mul_le_mul_right q hr
      have e : r*(q+2) = r*q+2*r := by ring
      omega
    · intro B
      constructor
      · intro vb
        obtain ⟨_,_,d⟩ := centres_var h vb
        refine ⟨?_,by have := vb.width;omega⟩
        intro x hx
        refine mem_sdiff.mpr ⟨mem_univ _,fun e => ?_⟩
        rcases mem_insert.mp e with e|e
        · exact vb.right (e ▸ hx)
        · exact disjoint_left.mp d hx e
      rintro ⟨sub,bc⟩
      have miss : ∀ x ∈ B, x ∉ insert j C := fun _ hx => (mem_sdiff.mp (sub hx)).2
      have nb : i ∉ B := fun w => miss i w (mem_insert_of_mem ic)
      refine ⟨by omega,nb,fun w => miss j w (mem_insert_self _ _),?_,?_⟩
      · exact (h _).mpr ⟨by rw [card_insert_of_notMem nb];omega,
          fun d => disjoint_left.mp d (mem_insert_self _ _) ic⟩
      · intro e
        refine ((h _).mp e).2 (disjoint_left.mpr ?_)
        intro x hx xc
        rcases mem_insert.mp hx with eq|w
        · exact nj (eq ▸ xc)
        exact miss x w (mem_insert_of_mem xc)
    exact fun _ _ a b _ => star_spare (by omega) rn sz h a b
  intro P coh A B a _
  exact (some ⟨A,a⟩).elim

lemma star_reverse {σ : Equiv.Perm (Fin n)} (h : isStar (rename σ F) r k) :
    isStar F r k := by
  obtain ⟨C,c,e⟩ := h
  refine ⟨C.map σ.symm.toEmbedding,by rwa [card_map],?_⟩
  intro A
  have mem : A.map σ.toEmbedding ∈ rename σ F ↔ A ∈ F :=
    by
      refine ⟨?_,fun a => mem_image_of_mem _ a⟩
      intro g
      obtain ⟨B,hb,b⟩ := mem_image.mp g
      exact (map_injective σ.toEmbedding b : B=A) ▸ hb
  rw [← mem,e,card_map,← disjoint_map σ.symm.toEmbedding,rename_back]
#print axioms linked_star
end TwoLevels
