import Enunciado
open Finset Nat
open scoped FinsetFamily
set_option maxHeartbeats 1500000
namespace TwoLevels
variable {n r k : ℕ} {F : Layer n}

theorem lower_sup (P : Layer n → Prop) (s : (F : Set (Finset (Fin n))).Sized r) (nm : P F) :
    #F ≤ Hypergraph.extremalNumber n r P := by
  classical
  unfold Hypergraph.extremalNumber
  apply Finset.le_sup (f := Finset.card)
  exact mem_filter.mpr ⟨mem_powerset.mpr (fun A hA =>
    mem_powersetCard.mpr ⟨subset_univ _,s hA⟩),nm⟩

theorem floor (s : (F : Set (Finset (Fin n))).Sized r) (nm : ¬ HasMatching F k) :
    #F ≤ Erdos1020.f n r k :=
  lower_sup (fun H => ¬ H.HasHypergraphMatching k) s nm

theorem upper_sup (P : Layer n → Prop) (b : ℕ)
    (u : ∀ F : Layer n, (F : Set (Finset (Fin n))).Sized r → P F → #F ≤ b) :
    Hypergraph.extremalNumber n r P ≤ b := by
  classical
  unfold Hypergraph.extremalNumber
  apply Finset.sup_le
  intro F hF
  obtain ⟨sub,free⟩ := mem_filter.mp hF
  exact u F (fun a ha => (mem_powersetCard.mp ((mem_powerset.mp sub) ha)).2) free

theorem floor_full (hr : 0 < r) (hk : 0 < k) (mn : r*k-1 ≤ n) :
    (r*k-1).choose r ≤ Erdos1020.f n r k := by
  rw [← cap_card mn]
  apply floor (Set.sized_powersetCard _ _)
  rintro ⟨M,sub,hc,pw⟩
  have bound : M.biUnion id ⊆ base n (r*k-1) := by
    intro x hx
    obtain ⟨A,hA,hx⟩ := mem_biUnion.mp hx
    exact (mem_powersetCard.mp (sub hA)).1 hx
  have el := card_le_card bound
  rw [card_biUnion pw,base_card mn] at el
  have sc : (∑ A ∈ M, #(id A)) = k * r := by
    calc
      _ = ∑ _A ∈ M, r := Finset.sum_congr rfl fun A ha => (mem_powersetCard.mp (sub ha)).2
      _ = k*r := by simp [hc]
  rw [sc,Nat.mul_comm] at el
  have := Nat.mul_pos hr hk
  omega

theorem floor_stars (hk : 1 ≤ k) (kn : k ≤ n) :
    n.choose r - (n-k+1).choose r ≤ Erdos1020.f n r k := by
  let R := base n (k-1)
  let T := (univ : Finset (Fin n)) \ R
  let D := T.powersetCard r
  let C := (univ : Finset (Fin n)).powersetCard r
  let F := C \ D
  have cr : #R = k-1 := base_card (by omega)
  have su : D ⊆ C := fun A ha =>
    mem_powersetCard.mpr ⟨subset_univ _,(mem_powersetCard.mp ha).2⟩
  have ct : #T = n-k+1 := by
    rw [card_sdiff_of_subset (subset_univ R),cr,card_univ,Fintype.card_fin];omega
  have cf : #F = n.choose r - (n-k+1).choose r := by
    rw [card_sdiff_of_subset su,card_powersetCard,card_powersetCard,ct,card_univ,Fintype.card_fin]
  rw [← cf]
  apply floor (fun _ ha => (mem_powersetCard.mp (mem_sdiff.mp ha).1).2)
  rintro ⟨M,sub,hc,pw⟩
  let g := fun A : Finset (Fin n) => A ∩ R
  have hit : ∀ A ∈ M, 1 ≤ #(g A) := by
    intro A ha
    obtain ⟨ca,da⟩ := mem_sdiff.mp (sub ha)
    apply card_pos.mpr
    by_contra he
    apply da
    refine mem_powersetCard.mpr ⟨?_,(mem_powersetCard.mp ca).2⟩
    exact fun x hx => mem_sdiff.mpr ⟨mem_univ _,fun h => he ⟨x,mem_inter.mpr ⟨hx,h⟩⟩⟩
  have dp : (M : Set (Finset (Fin n))).PairwiseDisjoint g :=
    fun x hx y hy ne => (pw hx hy ne).mono inter_subset_left inter_subset_left
  have ub : M.biUnion g ⊆ R := by
    intro x hx
    obtain ⟨A,_,h⟩ := mem_biUnion.mp hx
    exact (mem_inter.mp h).2
  have cut := card_le_card ub
  rw [card_biUnion dp,cr] at cut
  have bad : (∑ _A ∈ M, 1) ≤ k-1 := (sum_le_sum hit).trans cut
  simp [hc] at bad
  omega

theorem formula (hr : 2 ≤ r) (hk : 2 ≤ k) (hn : r*k-1 ≤ n)
    (test : LocalBound r k) :
    Erdos1020.f n r k = max ((r*k-1).choose r) (n.choose r - (n-k+1).choose r) := by
  apply le_antisymm
  · exact upper_sup (fun H => ¬ H.HasHypergraphMatching k) _ (fun F sz no => arbitrary_n hr hk test sz no)
  have kn : k ≤ n := by have := Nat.mul_le_mul_right k hr; omega
  exact max_le (floor_full (by omega) (by omega) hn) (floor_stars (by omega) kn)

#print axioms formula
end TwoLevels
