import Traces
import Reduccion
open Finset Nat Erdos1020Proof
open scoped FinsetFamily
set_option maxHeartbeats 1500000
namespace TwoLevels
variable {n d k m p j r : ℕ} {F : Layer n}

theorem lift_edge (s : (F : Set (Finset (Fin n))).Sized r) (sh : IsLeftShifted F)
    {A : Finset (Fin n)} (su : A ⊆ base n (m+1)) (sz : #A = r)
    {E : Finset (Fin n)} (he : E ∈ F) (sc : E ∩ base n m ⊆ A) : A ∈ F := by
  by_cases inc : A ⊆ E
  · have eq := eq_of_subset_of_card_le inc (by rw [sz,s he])
    exact eq.symm ▸ he
  obtain ⟨i,hi,ih⟩ := not_subset.mp inc
  obtain ⟨x,hx,xh⟩ := not_subset.mp (show ¬ E ⊆ A from fun f => inc
      (eq_of_subset_of_card_le f (by rw [sz,s he])).ge)
  have nx : ¬ x.val < m := fun e => xh (sc (mem_inter.mpr ⟨hx,base_mem.mpr e⟩))
  have bi := base_mem.mp (su hi)
  have ne : i.val ≠ x.val := fun e => xh (Fin.ext e ▸ hi)
  have ix : i < x := by change i.val < x.val; omega
  have sub : insert i (E.erase x) ∩ base n m ⊆ A := by
    intro w hw
    obtain ⟨pw,bw⟩ := mem_inter.mp hw
    rcases mem_insert.mp pw with rfl|e
    · exact hi
    exact sc (mem_inter.mpr ⟨(mem_erase.mp e).2,bw⟩)
  exact lift_edge s sh su sz (sh i x ix E he hx ih) sub
termination_by #(A \ E)
decreasing_by
  apply card_lt_card
  rw [ssubset_def]
  constructor
  · intro y hy
    obtain ⟨ay,ny⟩ := mem_sdiff.mp hy
    refine mem_sdiff.mpr ⟨ay, fun ey => ny (mem_insert_of_mem ?_)⟩
    exact mem_erase.mpr ⟨fun e => xh (e ▸ ay),ey⟩
  · intro f
    exact (mem_sdiff.mp (f (mem_sdiff.mpr ⟨hi,ih⟩))).2 (mem_insert_self _ _)

theorem shift_trace (sh : IsLeftShifted F) (m j : ℕ) :
    IsLeftShifted (traceLayer F m j) := by
  intro i x ix A ha hx ni
  obtain ⟨⟨asub,ae⟩,E,he,hE⟩ := mem_trace.mp ha
  have bi : i ∈ base n m :=
    base_mem.mpr (lt_trans (show i.val < x.val from ix) (base_mem.mp (asub hx)))
  have ne : i ∉ (A.erase x) := fun w => ni ((erase_subset x A) w)
  have ca : #(insert i (A.erase x)) = j := by
    rw [card_insert_of_notMem ne, card_erase_of_mem hx]
    have := card_pos.mpr (show A.Nonempty from ⟨x,hx⟩)
    omega
  refine mem_trace.mpr ⟨⟨insert_subset bi ((erase_subset x A).trans asub),ca⟩,?_⟩
  by_cases z : x ∈ E
  · have ie : i ∉ E := fun w => ni (hE (mem_inter.mpr ⟨w,bi⟩))
    refine ⟨_,sh i x ix _ he z ie,?_⟩
    intro w hw
    obtain ⟨pw,bw⟩ := mem_inter.mp hw
    rcases mem_insert.mp pw with rfl|e
    · exact mem_insert_self _ _
    obtain ⟨nz,ez⟩ := mem_erase.mp e
    exact mem_insert_of_mem (mem_erase.mpr ⟨nz,hE (mem_inter.mpr ⟨ez,bw⟩)⟩)
  refine ⟨_,he,?_⟩
  intro w hw
  exact mem_insert_of_mem (mem_erase.mpr ⟨fun e => z (e ▸ (mem_inter.mp hw).1),hE hw⟩)

theorem top_mem (s : (F : Set (Finset (Fin n))).Sized r)
    (sh : IsLeftShifted F) : traceLayer F m r ⊆ F := by
  intro A ha
  obtain ⟨⟨hi,hc⟩,E,he,hE⟩ := mem_trace.mp ha
  have u : A ⊆ base n (m+1) :=
    fun z hz => base_mem.mpr (Nat.lt_succ_of_lt (base_mem.mp (hi hz)))
  exact lift_edge s sh u hc he hE

theorem link_mem (s : (F : Set (Finset (Fin n))).Sized (p+1))
    (sh : IsLeftShifted F) (mn : m < n)
    {A} (ha : A ∈ traceLayer F m p) : insert (⟨m,mn⟩ : Fin n) A ∈ F := by
  obtain ⟨⟨hi,hc⟩,E,he,hE⟩ := mem_trace.mp ha
  have u : A ⊆ base n (m+1) :=
    fun z hz => base_mem.mpr (Nat.lt_succ_of_lt (base_mem.mp (hi hz)))
  let z : Fin n := ⟨m,mn⟩
  have nz : z ∉ A := fun h => (lt_irrefl m) (base_mem.mp (hi h))
  have ca : #(insert z A) = p+1 := by rw [card_insert_of_notMem nz,hc]
  exact lift_edge s sh (insert_subset (base_mem.mpr (Nat.lt_succ_self m)) u) ca he
    (hE.trans (subset_insert _ _))

#print axioms link_mem
end TwoLevels
