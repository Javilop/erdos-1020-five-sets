import LocalShift
import Interpolation
open Finset Nat Erdos1020Proof
open scoped FinsetFamily
set_option maxHeartbeats 1500000
namespace TwoLevels
variable {n d k m p j r : ℕ} {F : Layer n}

/-- The two layers are supported on the first m labels. -/
structure Allowed (m p k : ℕ) (H G : Layer n) : Prop where
  small : H ⊆ cap n m p
  large : G ⊆ cap n m (p+1)
  shiftH : IsLeftShifted H
  shiftG : IsLeftShifted G
  up : ∀ A ∈ H, ∀ B ∈ cap n m (p+1), A ⊆ B → B ∈ G
  avoid : ∀ A ∈ H, ∀ M : Layer n, M ⊆ G → #M = k-1 →
    (M : Set (Finset (Fin n))).PairwiseDisjoint id → (∀ B ∈ M, Disjoint A B) → False

/-- All labels outside [m] are irrelevant to this condition. -/
def PlaneAt (n m d p k : ℕ) : Prop :=
  ∀ (H G : Layer n), Allowed m p k H G →
    #H * d.choose (p+1) ≤ (m.choose (p+1) - #G) * stars m d p

theorem admissible (s : (F : Set (Finset (Fin n))).Sized (p+1))
    (sh : IsLeftShifted F) (mn : m < n) (hk : 0 < k) (hm : ¬ HasMatching F k) :
    Allowed m p k (traceLayer F m p) (traceLayer F m (p+1)) := by
  refine ⟨trace_sub,trace_sub,shift_trace sh _ _,shift_trace sh _ _,?_,?_⟩
  · intro A hA B hB ab
    obtain ⟨_,u,hu,inc⟩ := mem_trace.mp hA
    exact mem_trace.mpr ⟨mem_powersetCard.mp hB,u,hu,inc.trans ab⟩
  intro A hA M sub ec pw sep
  let z : Fin n := ⟨m,mn⟩
  let C := insert z A
  have noz : ∀ B ∈ M, z ∉ B := by
    intro B hB hz
    exact (lt_irrefl m) (base_mem.mp ((mem_trace.mp (sub hB)).1.1 hz))
  have noC : C ∉ M := fun he => noz C he (mem_insert_self _ _)
  have miss : ∀ B ∈ M, Disjoint C B := by
    intro B hB
    exact disjoint_insert_left.mpr ⟨noz B hB,sep B hB⟩
  apply hm
  refine ⟨insert C M,insert_subset (link_mem s sh mn hA) (sub.trans (top_mem s sh)),?_,?_⟩
  · rw [card_insert_of_notMem noC,ec];omega
  intro X hx Y hy ne
  rcases mem_insert.mp hx with rfl|hx
  · rcases mem_insert.mp hy with rfl|hy
    · exact (ne rfl).elim
    · exact miss Y hy
  rcases mem_insert.mp hy with rfl|hy
  · exact (miss X hx).symm
  exact pw hx hy ne

theorem from_plane (hp : 0 < p) (pd : p < d) (dm : d < m) (mn : m < n)
    (hk : 0 < k) (hyp : PlaneAt n m d p k)
    (s : (F : Set (Finset (Fin n))).Sized (p+1)) (hm : ¬ HasMatching F k) :
    #F ≤ max (m.choose (p+1)) (stars n (d+(n-m)) (p+1)) := by
  obtain ⟨F',c,h,nom,sh⟩ := exists_leftShifted_matchingFree F (fun a ha => s ha) hm
  have s' : (F' : Set (Finset (Fin n))).Sized (p+1) := fun ⦃a⦄ ha => h a ha
  have b := hyp _ _ (admissible s' sh mn hk nom)
  rw [← c]
  apply trace_bound hp pd dm mn.le s'
  unfold side
  have e := gap_card F' mn.le (p+1)
  rwa [show #(gaps F' m (p+1)) = m.choose (p+1) - #(traceLayer F' m (p+1)) by omega]

#print axioms from_plane
end TwoLevels
