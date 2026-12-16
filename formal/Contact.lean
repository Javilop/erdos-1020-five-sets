import CapSlice
open Finset Finset.Colex
open scoped FinsetFamily
set_option maxHeartbeats 1300000
namespace TwoLevels
variable {n q p k : ℕ}

theorem top_point {T : Finset (Fin n)} (a : Fin n) (ha : a.val = q)
    (ht : T ∈ cap n (q+1) p) (h0 : T ∉ cap n q p) : a ∈ T := by
  obtain ⟨ht1,ht2⟩ := mem_powersetCard.mp ht
  by_contra he
  apply h0
  refine mem_powersetCard.mpr ⟨fun z hz => ?_,ht2⟩
  have zu := base_mem.mp (ht1 hz)
  have zn : z.val ≠ a.val := fun h => he (Fin.ext h ▸ hz)
  exact base_mem.mpr (by omega)

theorem slice_bound {B : Layer n} (s : IsInitSeg B (k+1)) (h : q < n)
    (lo : cap n q (k+1) ⊆ B) (hi : B ⊆ cap n (q+1) (k+1))
    (hk : k < q) :
    (#B - q.choose (k+1)) * k ≤ (#(∂ B) - q.choose k) * (q+1-k) := by
  let V := B \ cap n q (k+1)
  let W := (∂ B) \ cap n q k
  let u := base n (q+1)
  let a : Fin n := ⟨q,h⟩
  have hq : q ≤ n := h.le
  have hs := all_shadow lo hk hq
  have eV : #V = #B - q.choose (k+1) := by rw [card_sdiff_of_subset lo,cap_card hq]
  have eW : #W = #(∂ B) - q.choose k := by rw [card_sdiff_of_subset hs,cap_card hq]
  rw [← eV,← eW]
  let i : DecidableRel ((· ⊆ ·) : Finset (Fin n) → Finset (Fin n) → Prop) :=
    fun _ _ => Classical.dec _
  refine card_mul_le_card_mul' (· ⊆ ·) (fun T ht => ?_) (fun T ht => ?_)
  · obtain ⟨bt,nt⟩ := mem_sdiff.mp ht
    have at' := top_point a rfl (hi bt) nt
    have ct : #T = k+1 := s.1 bt
    have ec : #(T.erase a) = k := by rw [card_erase_of_mem at',ct];omega
    have inj : Set.InjOn T.erase (↑(T.erase a)) := T.erase_injOn.mono (erase_subset a T)
    rw [← ec,← card_image_of_injOn inj]
    apply card_le_card
    simp_rw [image_subset_iff, mem_bipartiteBelow]
    intro b hb
    obtain ⟨hna,bt'⟩ := mem_erase.mp hb
    refine ⟨mem_sdiff.mpr ⟨erase_mem_shadow bt bt',?_⟩,erase_subset _ _⟩
    intro ht'
    have av := (mem_powersetCard.mp ht').1 (mem_erase.mpr ⟨Ne.symm hna,at'⟩)
    exact (lt_irrefl q) (base_mem.mp av)
  obtain ⟨bt,nt⟩ := mem_sdiff.mp ht
  obtain ⟨R,br,x,_,rfl⟩ := mem_shadow_iff.mp bt
  have sR : R.erase x ⊆ u := (erase_subset _ _).trans (mem_powersetCard.mp (hi br)).1
  have cR : #(R.erase x) = k := by
    have e : #(R.erase x) = k+1-1 := (Set.Sized.shadow s.1) bt
    omega
  have eu : #(u \ R.erase x) = q+1-k := by
    rw [card_sdiff_of_subset sR, cR, base_card (Nat.succ_le_of_lt h)]
  rw [← eu]
  refine le_trans (b := #((u \ R.erase x).image (fun b => insert b (R.erase x)))) ?_ card_image_le
  apply card_le_card
  intro Z hZ
  obtain ⟨hv,hsub⟩ := (mem_bipartiteAbove _).mp hZ
  have bz := (mem_sdiff.mp hv).1
  have htZ : #Z = #(R.erase x) + 1 := by rw [cR];exact s.1 bz
  obtain ⟨b,hb,hE⟩ := exists_eq_insert_iff.mpr ⟨hsub, htZ.symm⟩
  have bv : b ∈ Z := hE ▸ (mem_insert_self _ _)
  exact mem_image.mpr ⟨b,mem_sdiff.mpr ⟨(mem_powersetCard.mp (hi bz)).1 bv,hb⟩,hE⟩
end TwoLevels
