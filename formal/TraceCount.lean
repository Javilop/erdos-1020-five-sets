import Traces
import Mathlib.Data.Nat.Choose.Vandermonde
open Finset Nat
open scoped FinsetFamily
set_option maxHeartbeats 1500000
namespace TwoLevels
variable {n d k m p j r : ℕ} {F : Layer n}

theorem count_fiber (h : (F : Set (Finset (Fin n))).Sized r) (mn : m ≤ n) (j : ℕ) :
    #{a ∈ F | #(a ∩ base n m) = j} ≤ #(traceLayer F m j) * (n-m).choose (r-j) := by
  let T := (univ : Finset (Fin n)) \ base n m
  have ht : #T = n-m := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,base_card mn]
  let g : Finset (Fin n) → Finset (Fin n) × Finset (Fin n) := fun a =>
    (a ∩ base n m, a \ base n m)
  have hc : #(traceLayer F m j ×ˢ T.powersetCard (r-j)) =
       #(traceLayer F m j) * (n-m).choose (r-j) := by
    rw [card_product,card_powersetCard,ht]
  rw [← hc]
  apply card_le_card_of_injOn g
  · intro a ha
    obtain ⟨bf,e⟩ := mem_filter.mp ha
    refine mem_product.mpr ⟨mem_trace.mpr ⟨⟨inter_subset_right,e⟩,a,bf,Subset.rfl⟩,
      mem_powersetCard.mpr ⟨sdiff_subset_sdiff (subset_univ _) Subset.rfl,?_⟩⟩
    have t := card_sdiff_add_card_inter a (base n m)
    change #(a \ base n m) = r-j
    have eq : #a = r := h bf
    omega
  · intro a _ b _ eg
    have gg (X : Finset (Fin n)) : (g X).1 ∪ (g X).2 = X := by
      ext z
      simp only [g,mem_union,mem_inter,mem_sdiff]
      tauto
    exact (gg a).symm.trans ((congrArg (fun t => t.1 ∪ t.2) eg).trans (gg b))

theorem count_traces (h : (F : Set (Finset (Fin n))).Sized r) (mn : m ≤ n) :
    #F ≤ (∑ j ∈ range r, #(traceLayer F m j) * (n-m).choose (r-j)) +
      #(traceLayer F m r) := by
  let φ : Finset (Fin n) → ℕ := fun a => #(a ∩ base n m)
  have hφ : (F : Set (Finset (Fin n))).MapsTo φ (range (r+1)) :=
    fun a ha => mem_range.mpr (Nat.lt_succ_of_le ((card_le_card inter_subset_left).trans (h ha).le))
  rw [card_eq_sum_card_fiberwise hφ]
  have z : ∑ j ∈ range (r+1), #(traceLayer F m j) * (n-m).choose (r-j) =
      (∑ j ∈ range r, #(traceLayer F m j) * (n-m).choose (r-j)) + #(traceLayer F m r) := by
    rw [sum_range_succ];simp
  rw [← z]
  exact sum_le_sum (fun j _ => count_fiber h mn j)

theorem star_sum (dm : d ≤ m) (t r : ℕ) :
    (∑ j ∈ range r, stars m d j * t.choose (r-j)) + stars m d r =
       stars (m+t) (d+t) r := by
  have conv (a : ℕ) : (∑ j ∈ range r, a.choose j * t.choose (r-j)) + a.choose r =
       (a+t).choose r := by
    rw [Nat.add_choose_eq, Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range_succ]
    simp
  have ad (j : ℕ) : stars m d j + d.choose j = m.choose j := by
    exact Nat.sub_add_cancel (Nat.choose_le_choose _ dm)
  have eq : (∑ j ∈ range r, stars m d j * t.choose (r-j)) +
      (∑ j ∈ range r, d.choose j * t.choose (r-j)) =
      (∑ j ∈ range r, m.choose j * t.choose (r-j)) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [← Nat.add_mul,ad j]
  have a := conv m
  have b := conv d
  have c := ad r
  unfold stars at *
  omega
#print axioms count_traces
#print axioms star_sum
end TwoLevels
