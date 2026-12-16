import StrictSlice
open Finset Nat
open scoped FinsetFamily
set_option maxHeartbeats 2300000
namespace TwoLevels
variable {n d k p q : ℕ} {F : Layer n}

def around (F : Layer n) (v : Fin n) := F.filter fun e => v ∈ e
def away (F : Layer n) (v : Fin n) := F.filter fun e => v ∉ e
def linkAt (F : Layer n) (v : Fin n) := (around F v).image fun t => t.erase v
def ground (F : Layer n) := F.biUnion id

theorem mem_ground {e : Finset (Fin n)} (a : e ∈ F) : e ⊆ ground F :=
  fun _ h => mem_biUnion.mpr ⟨e,a,h⟩
theorem around_pos {v : Fin n} (a : v ∈ ground F) : 0 < #(around F v) := by
  obtain ⟨e,he,vh⟩ := mem_biUnion.mp a
  exact card_pos.mpr ⟨e,mem_filter.mpr ⟨he,vh⟩⟩
theorem sum_deg (s : (F : Set (Finset (Fin n))).Sized p) :
    (∑ v ∈ ground F, #(around F v)) = #F * p := by
  have count (v : Fin n) : #(around F v) = ∑ e ∈ F, if v ∈ e then 1 else 0 := by
    rw [sum_boole]; rfl
  simp_rw [count]
  rw [Finset.sum_comm]
  calc
    _ = ∑ _e ∈ F, p := by
      refine Finset.sum_congr rfl fun e he => ?_
      have eq : (ground F).filter (fun x => x ∈ e) = e := by
        ext x; exact (mem_filter.trans (and_iff_right_of_imp fun h => mem_ground he h))
      rw [sum_boole,eq,Nat.cast_id,s he]
    _ = _ := by simp

theorem sparse_vertex (s : (F : Set (Finset (Fin n))).Sized (p+1))
    (pd : p ≤ d) (sz : #F = (d+1).choose (p+1)) (huge : d+1 < #(ground F)) :
    ∃ v, 0 < #(around F v) ∧ #(around F v) < d.choose p := by
  by_contra! h
  have b : #(ground F) * d.choose p ≤ #F * (p+1) := by
    rw [← sum_deg s]
    simpa using (Finset.sum_le_sum (s:=ground F)
      (f:=fun _ => d.choose p) (g:=fun v => #(around F v))
      (fun v hv => h v (around_pos hv)))
  rw [sz,← Nat.add_one_mul_choose_eq] at b
  exact (not_lt_of_ge b) (Nat.mul_lt_mul_of_pos_right huge (Nat.choose_pos pd))

theorem mem_linkAt {A : Finset (Fin n)} {v : Fin n} :
    A ∈ linkAt F v ↔ v ∉ A ∧ insert v A ∈ F := by
  constructor
  · intro a
    obtain ⟨e,he,rfl⟩ := mem_image.mp a
    obtain ⟨he,ve⟩ := mem_filter.mp he
    exact ⟨notMem_erase _ _,by rwa [insert_erase ve]⟩
  · rintro ⟨nv,h⟩
    exact mem_image.mpr ⟨insert v A,mem_filter.mpr ⟨h,mem_insert_self _ _⟩,erase_insert nv⟩

theorem link_card (F : Layer n) (v : Fin n) : #(linkAt F v) = #(around F v) := by
  refine card_image_of_injOn ?_
  intro e he b hb eq
  have h := congrArg (insert v) eq
  change insert v (e.erase v) = insert v (b.erase v) at h
  rw [insert_erase (mem_filter.mp he).2,insert_erase (mem_filter.mp hb).2] at h
  exact h

theorem delete_link (F : Layer n) (v : Fin n) : #(linkAt F v) + #(away F v) = #F := by
  rw [link_card]
  exact card_filter_add_card_filter_not (s:=F) (fun e => v ∈ e)

theorem link_size (s : (F : Set (Finset (Fin n))).Sized (p+1)) (v : Fin n) :
    (linkAt F v : Set (Finset (Fin n))).Sized p := by
  intro e he
  obtain ⟨nv,h⟩ := mem_linkAt.mp he
  have := s h
  rw [card_insert_of_notMem nv] at this
  omega

theorem link_shadow (F : Layer n) (v : Fin n) :
    #(∂ (away F v)) + #(∂ (linkAt F v)) ≤ #(∂ F) := by
  let J := ∂ (linkAt F v)
  have miss : ∀ A ∈ J, v ∉ A := by
    intro A ha
    obtain ⟨e,he,y,_,rfl⟩ := mem_shadow_iff.mp ha
    exact fun h => (mem_linkAt.mp he).1 (mem_of_mem_erase h)
  have inj : Set.InjOn (insert v) (J : Set (Finset (Fin n))) := by
    intro e he b hb q
    have := congrArg (fun t : Finset (Fin n) => t.erase v) q
    simpa only [erase_insert (miss e he),erase_insert (miss b hb)] using this
  have hit : J.image (insert v) ⊆ ∂ F := by
    intro x h
    obtain ⟨A,ha,rfl⟩ := mem_image.mp h
    obtain ⟨y,ny,hb⟩ := mem_shadow_iff_insert_mem.mp ha
    obtain ⟨nv,hf⟩ := mem_linkAt.mp hb
    have ne : y ≠ v := fun hy => nv (hy ▸ mem_insert_self _ _)
    exact mem_shadow_iff_insert_mem.mpr ⟨y,by simp [ny,ne],by rw [insert_comm];exact hf⟩
  have dis : Disjoint (∂ (away F v)) (J.image (insert v)) := by
    refine disjoint_left.mpr fun x hx hv => ?_
    obtain ⟨e,he,t,_,rfl⟩ := mem_shadow_iff.mp hx
    obtain ⟨b,hb,eq⟩ := mem_image.mp hv
    have : v ∈ e.erase t := eq ▸ mem_insert_self _ _
    exact (mem_filter.mp he).2 (mem_of_mem_erase this)
  have z := card_le_card (union_subset (shadow_mono (filter_subset (fun e => v ∉ e) F)) hit)
  change #(∂ (away F v) ∪ J.image (insert v)) ≤ #(∂ F) at z
  rw [card_union_of_disjoint dis,card_image_of_injOn inj] at z
  exact z

end TwoLevels
