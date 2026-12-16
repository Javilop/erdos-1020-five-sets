import SmallLink
open Finset Nat
open scoped FinsetFamily
set_option maxHeartbeats 2600000
namespace TwoLevels
variable {n d k p q : ℕ} {F : Layer n}

/-- Equality at a full binomial point of the shadow inequality.
Split at a positive low-degree vertex if more than d+1 vertices occur.
The strict slope for the link contradicts the chord for the deletion. -/
theorem rigidity (hp : 0 < p) (pd : p < d) (dn : d+1 ≤ n)
    (s : (F : Set (Finset (Fin n))).Sized (p+1))
    (sz : #F = (d+1).choose (p+1)) (sh : #(∂ F) ≤ (d+1).choose p) :
    #(ground F) = d+1 ∧ F = (ground F).powersetCard (p+1) := by
  have sm : #(ground F) ≤ d+1 := by
    by_contra! big
    obtain ⟨v,a,b⟩ := sparse_vertex s pd.le sz big
    rw [← link_card] at a b
    have link := strict_lower hp pd.le (le_trans (Nat.le_succ _) dn) (link_size s v) a b
    have sp := delete_link F v
    have cl : d.choose (p+1) ≤ #(away F v) := by
      have e : (d+1).choose (p+1) = d.choose p + d.choose (p+1) := Nat.choose_succ_succ ..
      omega
    have z : ((away F v) : Set (Finset (Fin n))).Sized (p+1) :=
      fun _ he => s (mem_filter.mp he).1
    have y := bridge_shadow hp pd dn z cl (by omega)
    rw [show (d+1).choose (p+1) - #(away F v) = #(linkAt F v) by omega,
      Nat.mul_comm _ p,Nat.mul_comm _ (d+1-p)] at y
    have add := link_shadow F v
    have sm : #(∂ (linkAt F v)) ≤ (d+1).choose p - #(∂ (away F v)) := by omega
    exact (not_lt_of_ge ((Nat.mul_le_mul_left _ sm).trans y)) link
  have inside : F ⊆ (ground F).powersetCard (p+1) := fun _ h =>
    mem_powersetCard.mpr ⟨mem_ground h,s h⟩
  have eq : #(ground F) = d+1 := by
    apply le_antisymm sm
    by_contra! low
    have count := card_le_card inside
    rw [card_powersetCard,sz] at count
    have u := count.trans (Nat.choose_le_choose (p+1) (show #(ground F) ≤ d by omega))
    have v := Nat.choose_pos pd.le
    have e : (d+1).choose (p+1) = d.choose p + d.choose (p+1) := Nat.choose_succ_succ ..
    omega
  exact ⟨eq,eq_of_subset_of_card_le inside (by rw [card_powersetCard,eq,sz])⟩

theorem full_inside {m : ℕ} (hp : 0 < p) (pd : p+1 < d) (dn : d ≤ n)
    (supp : F ⊆ cap n m (p+1))
    (sz : d.choose (p+1) ≤ #F) (sh : #(∂ F) ≤ d.choose p) :
    ∃ T : Finset (Fin n), T ⊆ base n m ∧ #T = d ∧ T.powersetCard (p+1) ⊆ F := by
  obtain ⟨q,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show 0<d by omega).ne'
  obtain ⟨K,_,sub,ks⟩ := exists_subsuperset_card_eq (empty_subset F) (by simp) sz
  have s : (K : Set (Finset (Fin n))).Sized (p+1) :=
    fun _ h => (mem_powersetCard.mp (supp (sub h))).2
  obtain ⟨cut,e⟩ := rigidity hp (by omega : p<q) dn s ks
    ((card_le_card (shadow_mono sub)).trans sh)
  refine ⟨ground K,?_,cut,e.ge.trans sub⟩
  intro x hx
  obtain ⟨A,hA,hx⟩ := mem_biUnion.mp hx
  exact (mem_powersetCard.mp (supp (sub hA))).1 hx
#print axioms full_inside
end TwoLevels
