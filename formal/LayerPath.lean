import Reverse
open Finset Nat Erdos1020Proof
set_option maxHeartbeats 2300000
namespace TwoLevels
variable {n k r q : ℕ}
variable {M F : Family n} {U A B C D : Edge n} {i j : Fin n}
variable {p : Edge n → Prop}
/-- Restricting to an arbitrary sublayer, constancy can be checked on exchanges. -/
lemma constant_layer (e : ∀ ⦃A B : Edge n⦄, A ⊆ U → B ⊆ U → A.card = k → B.card = k →
    (A ∪ B).card ≤ k+1 → (p A ↔ p B))
    (au : A ⊆ U) (bu : B ⊆ U) (a : A.card = k) (b : B.card = k) :
    p A ↔ p B := by
  classical
  suffices q : ∀ ⦃A B : Edge n⦄, A ⊆ U → B ⊆ U → A.card = k → B.card = k →
      p A → p B from ⟨q au bu a b,q bu au b a⟩
  intro X Y xu yu x y yes
  let T := (U.powersetCard k).filter p
  have mem (M : Edge n) (s : M ⊆ U) (z : M.card = k) (h : p M) : M ∈ T :=
    mem_filter.mpr ⟨mem_powersetCard.mpr ⟨s,z⟩,h⟩
  obtain ⟨M,hm,mi⟩ := exists_min_image T (fun Z => (Z \ Y).card) ⟨X,mem X xu x yes⟩
  obtain ⟨mm,mp⟩ := mem_filter.mp hm
  obtain ⟨mu,mc⟩ := mem_powersetCard.mp mm
  by_contra no
  have diff : M ≠ Y := fun h => no (h ▸ mp)
  obtain ⟨i,im,iy⟩ := not_subset.mp (show ¬ M ⊆ Y from
    fun h => diff (eq_of_subset_of_card_le h (by omega)))
  obtain ⟨j,jy,jm⟩ := not_subset.mp (show ¬ Y ⊆ M from
    fun h => diff.symm (eq_of_subset_of_card_le h (by omega)))
  let R := insert j (M.erase i)
  have ru : R ⊆ U := insert_subset (yu jy) ((erase_subset _ _).trans mu)
  have jr : j ∉ M.erase i := fun h => jm (mem_of_mem_erase h)
  have rc : R.card = k := (card_insert_of_notMem jr).trans ((card_erase_add_one im).trans mc)
  have sub : M ∪ R ⊆ insert j M :=
    union_subset (subset_insert _ _) (insert_subset_insert _ (erase_subset _ _))
  have close : (M ∪ R).card ≤ k+1 :=
    (card_le_card sub).trans (by rw [card_insert_of_notMem jm,mc])
  have low := mi R (mem _ ru rc ((e mu ru mc rc close).mp mp))
  have proper : R \ Y ⊂ M \ Y := by
    constructor
    · intro u hu
      obtain ⟨h,nu⟩ := mem_sdiff.mp hu
      exact mem_sdiff.mpr ⟨mem_of_mem_erase ((mem_insert.mp h).resolve_left
        (fun a => nu (a.symm ▸ jy))),nu⟩
    · intro hi
      have h := (mem_sdiff.mp (hi (mem_sdiff.mpr ⟨im,iy⟩))).1
      exact notMem_erase i M ((mem_insert.mp h).resolve_left (fun f => jm (f ▸ im)))
  exact (card_lt_card proper).not_ge low

lemma fresh (h : k + A.card ≤ U.card) :
    ∃ B : Edge n, B ⊆ U ∧ B.card = k ∧ Disjoint A B := by
  obtain ⟨B,hb,b⟩ := exists_subset_card_eq
    (show k ≤ (U \ A).card by have := le_card_sdiff A U;omega)
  exact ⟨B,hb.trans sdiff_subset,b,Disjoint.mono_right hb sdiff_disjoint.symm⟩
end TwoLevels
