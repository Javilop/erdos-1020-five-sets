import ClosingKK
import Plane
open Finset Nat
open scoped FinsetFamily
set_option maxHeartbeats 2600000
namespace TwoLevels
variable {n d m p k q r : ℕ} {F : Layer n} {U C : Finset (Fin n)}

/-- Every r-subset of the displayed ground. -/
def IsComplete (F : Layer n) (r m : ℕ) : Prop :=
  ∃ U : Finset (Fin n), #U = m ∧ F = U.powersetCard r

/-- All r-subsets meeting at least one of the chosen centres. -/
def isStar (F : Layer n) (r q : ℕ) : Prop :=
  ∃ C : Finset (Fin n), #C = q ∧
    ∀ A : Finset (Fin n), A ∈ F ↔ #A = r ∧ ¬ Disjoint A C

def onCentres (r : ℕ) (C : Finset (Fin n)) :=
  (univ : Finset (Fin n)).powersetCard r \ (univ \ C).powersetCard r

lemma on_iff {e : Finset (Fin n)} :
    e ∈ onCentres r C ↔ #e = r ∧ ¬ Disjoint e C := by
  simp only [onCentres,mem_sdiff,mem_powersetCard,subset_univ,true_and]
  have z : e ⊆ univ \ C ↔ Disjoint e C :=
    ⟨fun h => disjoint_left.mpr fun _ he => (mem_sdiff.mp (h he)).2,
    fun h _ he => mem_sdiff.mpr ⟨mem_univ _,fun hv => disjoint_left.mp h he hv⟩⟩
  rw [z]
  tauto
lemma on_card (C : Finset (Fin n)) (r : ℕ) :
    #(onCentres r C) = stars n (n-#C) r := by
  have sub : (univ \ C).powersetCard r ⊆ (univ : Finset (Fin n)).powersetCard r :=
    fun e he => mem_powersetCard.mpr ⟨subset_univ _,(mem_powersetCard.mp he).2⟩
  simp only [onCentres,stars,card_sdiff_of_subset sub,card_powersetCard,
    card_univ,Fintype.card_fin,card_sdiff_of_subset (subset_univ C)]

lemma isStar.card (a : isStar F r q) : #F = stars n (n-q) r := by
  obtain ⟨c,hc,m⟩ := a
  have ff : F = onCentres r c := by ext a;rw [on_iff,m]
  rw [ff,on_card,hc]

theorem complete_from_traces (pm : p ≤ m) (mn : m ≤ n) (s : (F : Set (Finset (Fin n))).Sized (p+1))
    (sz : m.choose (p+1) ≤ #F) (empty : #(traceLayer F m p) = 0) : IsComplete F (p+1) m := by
  refine ⟨base n m,base_card mn,eq_of_subset_of_card_le ?_ ?_⟩
  · intro e he
    refine mem_powersetCard.mpr ⟨?_,s he⟩
    by_contra v
    have le : #(e ∩ base n m) ≤ p := by
      by_contra! h
      have u : e = e ∩ base n m :=
        (eq_of_subset_of_card_le inter_subset_left (by rw [s he]; exact h)).symm
      exact v (u.le.trans inter_subset_right)
    have cap : p ≤ #(base n m) := by rw [base_card mn];exact pm
    obtain ⟨t,a,b,c⟩ := exists_subsuperset_card_eq inter_subset_right le cap
    exact (ne_of_gt (card_pos.mpr ⟨t,mem_trace.mpr ⟨⟨b,c⟩,e,he,a⟩⟩)) empty
  · rwa [card_powersetCard,base_card mn]

theorem covered_by_gap (hp : 0 < p) (pd : p+1 < d) (dm : d < m) (mn : m ≤ n)
    (s : (F : Set (Finset (Fin n))).Sized (p+1)) (A : side F m d p)
    (hs : #(traceLayer F m p) = stars m d p) :
    ∃ C : Finset (Fin n), #C = m-d ∧ F ⊆ onCentres (p+1) C := by
  have sp := stars_pos hp (by omega : p ≤ d) dm
  have g : d.choose (p+1) ≤ #(gaps F m (p+1)) := by
    unfold side at A
    rw [hs,Nat.mul_comm] at A
    exact Nat.le_of_mul_le_mul_right A sp
  have b : #(∂ (gaps F m (p+1))) ≤ d.choose p := by
    apply (card_le_card (shadow_gap F m p)).trans
    have := gap_card F mn p
    unfold stars at hs
    omega
  obtain ⟨T,tm,ct,sub⟩ := full_inside hp pd (dm.le.trans mn)
    (show gaps F m (p+1) ⊆ cap n m (p+1) from sdiff_subset) g b
  refine ⟨base n m \ T,by rw [card_sdiff_of_subset tm,base_card mn,ct],?_⟩
  intro e he
  refine on_iff.mpr ⟨s he,?_⟩
  intro dis
  have st : e ∩ base n m ⊆ T := by
    intro x hx
    by_contra notT
    exact disjoint_left.mp dis (mem_inter.mp hx).1 (mem_sdiff.mpr ⟨(mem_inter.mp hx).2,notT⟩)
  have ub : #(e ∩ base n m) ≤ p+1 := (card_le_card inter_subset_left).trans (s he).le
  obtain ⟨t,e1,e2,e3⟩ := exists_subsuperset_card_eq st ub (show p+1 ≤ #T by omega)
  exact (mem_sdiff.mp (sub (mem_powersetCard.mpr ⟨e2,e3⟩))).2
    (mem_trace.mpr ⟨⟨e2.trans tm,e3⟩,e,he,e1⟩)
end TwoLevels
