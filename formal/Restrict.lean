import Plane
open Finset Nat Erdos1020Proof
open scoped FinsetFamily
set_option maxHeartbeats 1500000
namespace TwoLevels
variable {n d k m p j r : ℕ} {F H G : Layer n}

def pull (mn : m ≤ n) (F : Layer n) : Layer m :=
  univ.filter fun A => A.map (Fin.castLEEmb mn) ∈ F

theorem mem_pull (mn : m ≤ n) (A : Finset (Fin m)) :
    A ∈ pull mn F ↔ A.map (Fin.castLEEmb mn) ∈ F := by simp [pull]

theorem outside (mn : m ≤ n) (A : Finset (Fin m)) :
    A.map (Fin.castLEEmb mn) ⊆ base n m := by
  intro z hz
  obtain ⟨i,_,rfl⟩ := mem_map.mp hz
  exact base_mem.mpr i.isLt

theorem unwrap (mn : m ≤ n) {A : Finset (Fin n)} (hs : A ⊆ base n m) :
    ∃ B : Finset (Fin m), B.map (Fin.castLEEmb mn) = A := by
  let e := Fin.castLEEmb mn
  refine ⟨univ.filter fun i => e i ∈ A,?_⟩
  ext x
  constructor
  · intro hx
    obtain ⟨z,hz,rfl⟩ := mem_map.mp hx
    exact (mem_filter.mp hz).2
  intro hx
  let y : Fin m := ⟨x.val,base_mem.mp (hs hx)⟩
  have eq : e y = x := rfl
  exact mem_map.mpr ⟨y,mem_filter.mpr ⟨mem_univ _,eq.symm ▸ hx⟩,eq⟩

theorem pull_card (mn : m ≤ n) (h : F ⊆ cap n m j) : #(pull mn F) = #F := by
  let f := Finset.map (Fin.castLEEmb mn)
  have he : (pull mn F).image f = F := by
    ext A
    constructor
    · intro ha
      obtain ⟨B,hb,rfl⟩ := mem_image.mp ha
      exact (mem_pull mn _).mp hb
    intro ha
    obtain ⟨B,eq⟩ := unwrap mn (mem_powersetCard.mp (h ha)).1
    exact mem_image.mpr ⟨B,(mem_pull mn _).mpr (by rwa [eq]),eq⟩
  exact (card_image_of_injective _ (map_injective _)).symm.trans (congrArg card he)

theorem pull_cap (mn : m ≤ n) (h : F ⊆ cap n m j) : pull mn F ⊆ cap m m j := by
  intro A ha
  have eq := (mem_powersetCard.mp (h ((mem_pull mn _).mp ha))).2
  rw [card_map] at eq
  exact mem_powersetCard.mpr ⟨fun z _ => base_mem.mpr z.isLt,eq⟩

theorem pull_shift (mn : m ≤ n) (h : IsLeftShifted F) : IsLeftShifted (pull mn F) := by
  intro i x ix A ha hx ni
  let e := Fin.castLEEmb mn
  apply (mem_pull mn _).mpr
  rw [map_insert,map_erase]
  exact h (e i) (e x) ix _ ((mem_pull mn A).mp ha)
    ((mem_map' e).mpr hx) (fun u => ni ((mem_map' e).mp u))

theorem pull_allowed (mn : m ≤ n) (h : Allowed m p k H G) :
    Allowed m p k (pull mn H) (pull mn G) := by
  let e := Fin.castLEEmb mn
  refine ⟨pull_cap mn h.small,pull_cap mn h.large,pull_shift mn h.shiftH,pull_shift mn h.shiftG,?_,?_⟩
  · intro A ha B hb ab
    apply (mem_pull mn _).mpr
    exact h.up _ ((mem_pull mn _).mp ha) _
      (mem_powersetCard.mpr ⟨outside mn _, by rw [card_map];exact (mem_powersetCard.mp hb).2⟩)
      (map_subset_map.mpr ab)
  intro A ha M sub ec pw sep
  apply h.avoid _ ((mem_pull mn _).mp ha) (M.image (Finset.map e))
  · exact image_subset_iff.mpr (fun x hx => (mem_pull mn _).mp (sub hx))
  · rwa [card_image_of_injective _ (map_injective _)]
  · intro X hx Y hy ne
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
    exact (disjoint_map e).mpr (pw hu hv (fun he => ne (congrArg _ he)))
  · intro X hx
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    exact (disjoint_map e).mpr (sep u hu)

theorem inflate (mn : m ≤ n) (h : PlaneAt m m d p k) : PlaneAt n m d p k := by
  intro H G a
  have r := h _ _ (pull_allowed mn a)
  rwa [pull_card mn a.small,pull_card mn a.large] at r
#print axioms inflate
end TwoLevels
