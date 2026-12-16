import ShiftForms
import Prefix
open Finset Nat Erdos1020Proof
set_option maxHeartbeats 2300000
namespace TwoLevels
variable {n k r q : ℕ}
variable {M F : Family n} {U A B C D : Edge n} {i j : Fin n}

structure Legal (F : Family n) (r q : ℕ) : Prop where
  unif : ∀ e ∈ F, #e = r
  free : ¬ HasMatching F (q+2)

lemma Legal.move (L : Legal F r q) (ne : i ≠ j) : Legal (shift i j F) r q :=
  ⟨uniform_shift i j F L.unif, no_matching_shift i j ne F L.free⟩

abbrev GoodPair (M : Family n) (q : ℕ) (U : Edge n) : Prop :=
  ∃ D : Family n, D ⊆ M ∧ #D=q ∧ (D : Set (Edge n)).PairwiseDisjoint id ∧
    ∀ e ∈ D, Disjoint U e


lemma add_edge {D : Family n} (pw : (D : Set (Edge n)).PairwiseDisjoint id)
    (sep : ∀ e ∈ D, Disjoint A e) :
    (↑(insert A D) : Set (Edge n)).PairwiseDisjoint id := by
  intro X hx Y hy ne
  rcases mem_insert.mp hx with rfl|hxD
  · rcases mem_insert.mp hy with rfl|hy
    · exact (ne rfl).elim
    · exact sep Y hy
  rcases mem_insert.mp hy with rfl|hy
  · exact (sep X hxD).symm
  exact pw hxD hy ne

lemma not_previously {D : Family n} (ha : 0 < #A) (sep : ∀ e ∈ D, Disjoint A e) : A ∉ D := by
  intro h
  obtain ⟨z,hz⟩ := card_pos.mp ha
  exact disjoint_left.mp (sep _ h) hz hz

lemma impossible_pair (L : Legal F r q) (hr : 0<r) (ha : A ∈ F) (hb : B ∈ F)
    (d : Disjoint A B) (h : GoodPair F q U) (au : A ⊆ U) (bu : B ⊆ U) : False := by
  obtain ⟨D,sub,sz,pw,sep⟩ := h
  have b : ∀ e ∈ D, Disjoint B e := fun _ h => (sep _ h).mono_left bu
  have a : ∀ e ∈ insert B D, Disjoint A e := by
    intro e he
    rcases mem_insert.mp he with rfl|he
    · exact d
    · exact (sep _ he).mono_left au
  have na := not_previously (by rw [L.unif _ ha]; exact hr : 0 < #A) a
  have nb := not_previously (by rw [L.unif _ hb]; exact hr : 0 < #B) b
  apply L.free
  exact ⟨_,insert_subset ha (insert_subset hb sub),
    by rw [card_insert_of_notMem na,card_insert_of_notMem nb,sz],add_edge (add_edge pw b) a⟩

def rename (σ : Equiv.Perm (Fin n)) (F : Family n) : Family n :=
  F.image (map σ.toEmbedding)

lemma rename_size (σ : Equiv.Perm (Fin n)) :
    (rename σ F).card = F.card :=
  card_image_of_injective _ (map_injective _)

lemma rename_back (σ : Equiv.Perm (Fin n)) (a : Edge n) :
    (a.map σ.toEmbedding).map σ.symm.toEmbedding = a := by
  rw [map_map,← Equiv.trans_toEmbedding,Equiv.self_trans_symm]
  simp

lemma unchanged {a : Edge n} (g : a ∈ shift i j F) (hi : i ∉ a) : a ∈ F := by
  exact by_contra (fun e => hi (singleton_subset_iff.mp
    (UV.le_of_mem_compression_of_notMem g e)))

lemma lift_tail (ne : i ≠ j) (ins : insert i A ∈ shift i j F) (hi : i ∉ A) :
    insert i A ∈ F ∨ insert j A ∈ F := by
  by_cases h : insert i A ∈ F
  · exact Or.inl h
  · right
    have old := UV.sup_sdiff_mem_of_mem_compression_of_notMem ins h
    convert old using 1
    ext x
    simp only [mem_insert, mem_sdiff, mem_singleton]
    by_cases xi : x=i
    · subst x
      simp [hi,ne]
    · simp [xi]

/-- Replacement of i by j changes membership precisely on these tails. -/
structure Variable (M : Family n) (r : ℕ) (i j : Fin n) (A : Edge n) : Prop where
  width : A.card+1 = r
  left : i ∉ A
  right : j ∉ A
  yes : insert i A ∈ M
  no : insert j A ∉ M

def banned (i j : Fin n) (A B : Edge n) := insert i (insert j (A ∪ B))

def Coherent (M : Family n) (r q : ℕ) (i j : Fin n) (p : Edge n → Prop) :=
  ∀ ⦃A B⦄, Variable M r i j A → Variable M r i j B →
    Disjoint A B → GoodPair M q (banned i j A B) → (p A ↔ p B)

def Linked (M : Family n) (r q : ℕ) (i j : Fin n) :=
  ∀ p : Edge n → Prop, Coherent M r q i j p →
    ∀ ⦃A B⦄, Variable M r i j A → Variable M r i j B → (p A ↔ p B)

lemma ban_card (v : Variable M r i j A) (w : Variable M r i j B) :
    (banned i j A B).card ≤ 2*r := by
  have := v.width;have := w.width
  have := card_union_le A B
  have := card_insert_le j (A ∪ B)
  have := card_insert_le i (insert j (A ∪ B))
  unfold banned
  omega

@[simp] lemma mem_banned {x : Fin n} :
    x ∈ banned i j A B ↔ x=i ∨ x=j ∨ x ∈ A ∨ x ∈ B := by simp [banned]

lemma impossible_orientation (L : Legal F r q) (hr : 0 < r) (ne : i ≠ j)
    (v : Variable (shift i j F) r i j A) (w : Variable (shift i j F) r i j B)
    (dis : Disjoint A B) (o : GoodPair (shift i j F) q (banned i j A B))
    (ha : insert i A ∈ F) (hb : insert j B ∈ F) : False := by
  obtain ⟨D,hc,sz,pw,uc⟩ := o
  have xi : i ∈ banned i j A B := mem_banned.mpr (Or.inl rfl)

  have subA : insert i A ⊆ banned i j A B := insert_subset xi
    (fun _ hx => mem_banned.mpr (by tauto))
  have subB : insert j B ⊆ banned i j A B := insert_subset
    (mem_banned.mpr (by tauto)) (fun _ hx => mem_banned.mpr (by tauto))
  apply impossible_pair L hr ha hb _ _ subA subB
  · exact disjoint_insert_left.mpr ⟨by simp [ne,w.left],
        disjoint_insert_right.mpr ⟨v.right,dis⟩⟩
  · exact ⟨D,fun e he => unchanged (hc he) (disjoint_left.mp (uc e he) xi),sz,pw,uc⟩

lemma consistent_orientation (L : Legal F r q) (hr : 0 < r) (ne : i ≠ j) :
    Coherent (shift i j F) r q i j (fun A => insert i A ∈ F) := by
  intro A B v w dis both
  constructor
  · intro yes
    exact (lift_tail ne w.yes w.left).resolve_right
      (impossible_orientation L hr ne v w dis both yes)
  · intro yes
    rw [show banned i j A B = banned i j B A by unfold banned;rw [union_comm]] at both
    exact (lift_tail ne v.yes v.left).resolve_right
      (impossible_orientation L hr ne w v dis.symm both yes)

lemma right_stays (ne : i ≠ j) (ins : insert j A ∈ shift i j F)
    (hi : i ∉ A) (hj : j ∉ A) : insert i A ∈ F := by
  have h := UV.sup_sdiff_mem_of_mem_compression ins
    (singleton_subset_iff.mpr (mem_insert_self _ _))
    (disjoint_singleton_left.mpr (by simp [ne,hi]))
  convert h using 1
  ext x
  simp only [mem_insert, mem_sdiff, mem_singleton]
  by_cases hxi : x = i
  · subst x; simp [ne]
  · by_cases hxj : x = j
    · subst x; simp [hxi,hj]
    · simp [hxi,hxj]

lemma forced_out (L : Legal F r q) (ne : i ≠ j) (e : shift i j F ≠ F) :
    ∃ A, Variable (shift i j F) r i j A ∧ insert i A ∉ F := by
  obtain ⟨a,hs,h⟩ := not_subset.mp (show ¬ shift i j F ⊆ F from
    fun t => e (eq_of_subset_of_card_le t (card_shift i j F).ge))
  have ia := singleton_subset_iff.mp (UV.le_of_mem_compression_of_notMem hs h)
  have ja := disjoint_singleton_left.mp (UV.disjoint_of_mem_compression_of_notMem hs h)
  have out : j ∉ a.erase i := fun m => ja (mem_of_mem_erase m)
  have no : insert i (a.erase i) ∉ F := by rwa [insert_erase ia]
  refine ⟨_,⟨(card_erase_add_one ia).trans ((L.move ne).unif _ hs),
    notMem_erase _ _,out,by rwa [insert_erase ia],?_⟩,no⟩
  exact fun g => no (right_stays ne g (notMem_erase _ _) out)

lemma opposite_swap (ia : i ∈ A) (ja : j ∉ A) :
    A.map (Equiv.swap i j).toEmbedding = insert j (A.erase i) := by
  ext x
  rw [mem_map_equiv,Equiv.symm_swap,mem_insert,mem_erase]
  by_cases xi : x=i
  · subst x
    have ne : i ≠ j := fun h => ja (h ▸ ia)
    simp [ja,ne]
  by_cases xj : x=j
  · subst x;simp [ia]
  rw [Equiv.swap_apply_of_ne_of_ne xi xj]
  tauto

lemma other_swap (h : i ∈ A ↔ j ∈ A) :
    A.map (Equiv.swap i j).toEmbedding = A := by
  ext x
  rw [mem_map_equiv,Equiv.symm_swap]
  by_cases xi : x=i
  · subst x;simp [h]
  by_cases xj : x=j
  · subst x;simp [h]
  rw [Equiv.swap_apply_of_ne_of_ne xi xj]

lemma forced_in (L : Legal F r q) (ne : i ≠ j) (e : rename (Equiv.swap i j) F ≠ shift i j F) :
    ∃ A, Variable (shift i j F) r i j A ∧ insert i A ∈ F := by
  obtain ⟨b,hb,no⟩ := not_subset.mp (show ¬ rename (Equiv.swap i j) F ⊆ shift i j F from
    fun t => e (eq_of_subset_of_card_le t (by rw [card_shift,rename_size])))
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hb
  have cmp := UV.compress_mem_compression (u := {i}) (v := {j}) ha
  change UV.compress ({i} : Edge n) {j} a ∈ shift i j F at cmp
  rw [compress_singleton_eq i j ne] at cmp
  split at cmp
  · next h =>
      rw [Equiv.swap_comm,opposite_swap h.1 h.2] at no
      exact (no cmp).elim
  · next neg =>
      have diff : ¬ (i ∈ a ↔ j ∈ a) := fun h => no (by rw [other_swap h];exact cmp)
      have ia : i ∈ a := by tauto
      have ja : j ∉ a := by tauto
      rw [opposite_swap ia ja] at no
      refine ⟨a.erase i,⟨(card_erase_add_one ia).trans (L.unif _ ha),
        notMem_erase _ _,fun h => ja (mem_of_mem_erase h),by rwa [insert_erase ia],no⟩,?_⟩
      rwa [insert_erase ia]

theorem Linked.reverse (L : Legal F r q) (hr : 0 < r) (ne : i ≠ j)
    (link : Linked (shift i j F) r q i j) :
    shift i j F = F ∨ rename (Equiv.swap i j) F = shift i j F := by
  by_contra! h
  obtain ⟨A,v,neg⟩ := forced_out L ne h.1
  obtain ⟨B,w,pos⟩ := forced_in L ne h.2
  exact neg ((link _ (consistent_orientation L hr ne) v w).mpr pos)

lemma inverse_general {P : Family n → Prop} (hr : 0 < r)
    (names : ∀ F : Family n, ∀ σ : Equiv.Perm (Fin n), P (rename σ F) → P F)
    (all : ∀ M : Family n, P M → ∀ i j : Fin n, i ≠ j → Linked M r q i j)
    (L : Legal F r q) (ne : i ≠ j) (h : P (shift i j F)) : P F := by
  rcases Linked.reverse L hr ne (all _ h i j ne) with eq|eq
  · rwa [eq] at h
  · exact names _ _ (eq.symm ▸ h)
end TwoLevels
