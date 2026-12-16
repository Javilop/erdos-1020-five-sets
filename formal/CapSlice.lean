import Mathlib.Combinatorics.SetFamily.KruskalKatona
import Mathlib.Combinatorics.SetFamily.LYM
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Finset Finset.Colex
open scoped FinsetFamily
set_option maxHeartbeats 1300000
namespace TwoLevels
variable {n q p k : ℕ}

abbrev Layer (n : ℕ) := Finset (Finset (Fin n))

def base (n q : ℕ) := (univ : Finset (Fin n)).filter (fun a => a.val < q)
@[simp] theorem base_mem {a : Fin n} : a ∈ base n q ↔ a.val < q := by simp [base]
theorem base_card (hq : q ≤ n) : #(base n q) = q := by
  let R := attachFin (range q) (fun x hx => lt_of_lt_of_le (mem_range.mp hx) hq)
  have he : base n q = R := by ext a; simp [R]
  rw [he, card_attachFin, card_range]

def cap (n q p : ℕ) : Layer n := (base n q).powersetCard p
theorem cap_card (hq : q ≤ n) : #(cap n q p) = q.choose p := by
  rw [cap, card_powersetCard, base_card hq]
theorem cap_init (n q p : ℕ) : IsInitSeg (cap n q p) p := by
  refine ⟨Set.sized_powersetCard _ _, ?_⟩
  intro A B hA hB
  refine mem_powersetCard.mpr ⟨fun x hx => ?_, hB.2⟩
  have cmp : toColex (B.image Fin.val) < toColex (A.image Fin.val) :=
    (toColex_image_lt_toColex_image Fin.val_strictMono).mpr hB.1
  apply base_mem.mpr
  apply forall_lt_mono cmp.le _ x.val (mem_image.mpr ⟨x,hx,rfl⟩)
  intro z hz
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
  exact base_mem.mp ((mem_powersetCard.mp hA).1 ha)

theorem initial_of_card (p t n : ℕ) (ht : t ≤ n.choose p) :
    ∃ B : Layer n, IsInitSeg B p ∧ #B = t := by
  induction t with
  | zero => exact ⟨∅,isInitSeg_empty,card_empty⟩
  | succ t ih =>
    obtain ⟨B,hB,e⟩ := ih (by omega)
    have sub : B ⊆ cap n n p := by
      intro A h
      exact mem_powersetCard.mpr ⟨fun a _ => base_mem.mpr a.isLt,hB.1 h⟩
    have pos : (cap n n p \ B).Nonempty := by
      rw [← card_pos,card_sdiff_of_subset sub,cap_card le_rfl]
      omega
    obtain ⟨A,hA,hmin⟩ := exists_min_image _ (fun s => toColex s) pos
    obtain ⟨ha,hout⟩ := mem_sdiff.mp hA
    have asz : #A = p := (mem_powersetCard.mp ha).2
    refine ⟨insert A B, ⟨?_,?_⟩, by rw [card_insert_of_notMem hout,e]⟩
    · intro s hs
      rcases mem_insert.mp hs with rfl|hs
      · exact asz
      · exact hB.1 hs
    intro s u hs hU
    apply mem_insert_of_mem
    rcases mem_insert.mp hs with rfl|hs
    · by_contra hf
      exact (not_le_of_gt hU.1) (hmin u (mem_sdiff.mpr ⟨(cap_init n n p).2 ha hU,hf⟩))
    exact hB.2 hs hU

theorem init_sub {A B : Layer n} (ha : IsInitSeg A p) (hb : IsInitSeg B p)
    (h : #A ≤ #B) : A ⊆ B := by
  rcases ha.total hb with h'|h'
  · exact h'
  · exact (eq_of_subset_of_card_le h' h).ge

theorem all_shadow {B : Layer n} (hb : cap n q (k+1) ⊆ B)
    (hk : k < q) (hq : q ≤ n) : cap n q k ⊆ ∂ B := by
  intro W hW
  obtain ⟨hs,he⟩ := mem_powersetCard.mp hW
  have ex : (base n q \ W).Nonempty := by
    rw [← card_pos,card_sdiff_of_subset hs,base_card hq,he]
    omega
  obtain ⟨z,hz⟩ := ex
  obtain ⟨hz1,hz2⟩ := mem_sdiff.mp hz
  exact mem_shadow_iff.mpr ⟨insert z W, hb (mem_powersetCard.mpr
    ⟨insert_subset hz1 hs,by rw [card_insert_of_notMem hz2,he]⟩),z,mem_insert_self _ _,
    erase_insert hz2⟩
end TwoLevels
