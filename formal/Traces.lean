import Relative
open Finset Nat
open scoped FinsetFamily
set_option maxHeartbeats 1500000
namespace TwoLevels
variable {n d k m p j r : ℕ} {F : Layer n}
def traceLayer (F : Layer n) (m j : ℕ) : Layer n :=
  (cap n m j).filter fun t => ∃ a ∈ F, a ∩ base n m ⊆ t
def gaps (F : Layer n) (m j : ℕ) : Layer n := cap n m j \ traceLayer F m j
def stars (m d j : ℕ) := m.choose j - d.choose j

theorem mem_trace {t : Finset (Fin n)} :
    t ∈ traceLayer F m j ↔ (t ⊆ base n m ∧ #t = j) ∧ ∃ a ∈ F, a ∩ base n m ⊆ t := by
  simp only [traceLayer,mem_filter,cap,mem_powersetCard]

theorem trace_sub : traceLayer F m j ⊆ cap n m j := filter_subset _ _

theorem gap_card (F : Layer n) (mn : m ≤ n) (j : ℕ) :
    #(gaps F m j) + #(traceLayer F m j) = m.choose j := by
  unfold gaps
  rw [card_sdiff_of_subset trace_sub,Nat.sub_add_cancel (card_le_card trace_sub),cap_card mn]

theorem sized_gap (F : Layer n) (m j : ℕ) :
    (gaps F m j : Set (Finset (Fin n))).Sized j :=
  fun _ h => (mem_powersetCard.mp (mem_sdiff.mp h).1).2

theorem shadow_gap (F : Layer n) (m j : ℕ) :
    ∂ (gaps F m (j+1)) ⊆ gaps F m j := by
  intro t ht
  have sz : #t = j := by simpa using (Set.Sized.shadow (sized_gap F m (j+1))) ht
  obtain ⟨s,hs,a,_,rfl⟩ := mem_shadow_iff.mp ht
  obtain ⟨hc,hn⟩ := mem_sdiff.mp hs
  obtain ⟨sb,es⟩ := mem_powersetCard.mp hc
  refine mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨(erase_subset a s).trans sb,sz⟩,?_⟩
  intro h
  obtain ⟨_,u,hu,inc⟩ := mem_trace.mp h
  exact hn (mem_trace.mpr ⟨⟨sb,es⟩,u,hu,inc.trans (erase_subset a s)⟩)

theorem gap_lower (mn : m ≤ n) (dm : d ≤ m) (pd : p ≤ d)
    (low : d.choose p ≤ #(gaps F m p)) (jp : j ≤ p) :
    d.choose j ≤ #(gaps F m j) := by
  induction jp using Nat.decreasingInduction with
  | self => exact low
  | of_succ j hj ih =>
    have h := kruskal_katona_lovasz_form (i:=1) (by omega : 1 ≤ j+1)
      (by omega : j+1 ≤ d) (dm.trans mn) (sized_gap F m (j+1)) ih
    simpa using h.trans (by simpa using card_le_card (shadow_gap F m j) :
        #(∂^[1] (gaps F m (j+1))) ≤ #(gaps F m j))

theorem stars_pos (jk : 0 < j) (jd : j ≤ d) (dm : d < m) : 0 < stars m d j := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero jk.ne'
  have h := Nat.choose_le_choose (i+1) (show d+1 ≤ m from dm)
  rw [Nat.choose_succ_succ] at h
  have f : 0 < d.choose i := Nat.choose_pos (by omega)
  unfold stars
  simp only [Nat.succ_eq_add_one] at h ⊢
  omega

theorem step_trace (mn : m ≤ n) (dm : d ≤ m) (kd : k < d)
    (low : d.choose (k+1) ≤ #(gaps F m (k+1))) (hk : 0 < k) :
    #(traceLayer F m k) * stars m d (k+1) ≤ #(traceLayer F m (k+1)) * stars m d k := by
  have sh := card_le_card (shadow_gap F m k)
  have st := cap_chord hk kd dm mn (sized_gap F m (k+1)) low
  have e1 := gap_card F mn k
  have e2 := gap_card F mn (k+1)
  have l : #(traceLayer F m k) ≤ m.choose k - #(∂ (gaps F m (k+1))) := by omega
  rw [show m.choose (k+1) - #(gaps F m (k+1)) = #(traceLayer F m (k+1)) by omega] at st
  exact (Nat.mul_le_mul_right _ l).trans st

theorem trace_ratio (mn : m ≤ n) (dm : d < m) (pd : p ≤ d)
    (low : d.choose p ≤ #(gaps F m p)) (jp : j ≤ p) :
    #(traceLayer F m j) * stars m d p ≤ #(traceLayer F m p) * stars m d j := by
  by_cases z : j=0
  · subst j
    have := gap_lower mn dm.le pd low (Nat.zero_le p)
    have h := gap_card F mn 0
    simp only [choose_zero_right] at this h
    simp [show #(traceLayer F m 0)=0 by omega]
  have u : 0 < j := by omega
  clear z
  induction jp using Nat.decreasingInduction with
  | self => exact le_rfl
  | of_succ j hj ih =>
    have a := step_trace mn dm.le (show j < d by omega)
      (gap_lower mn dm.le pd low (show j+1 ≤ p by omega)) u
    have b := ih (by omega)
    have c := stars_pos (Nat.succ_pos j) (show j+1 ≤ d by omega) dm
    apply Nat.le_of_mul_le_mul_left _ c
    calc
      _ = (#(traceLayer F m j) * stars m d (j+1)) * stars m d p := by ring
      _ ≤ (#(traceLayer F m (j+1)) * stars m d j) * stars m d p := Nat.mul_le_mul_right _ a
      _ = (#(traceLayer F m (j+1)) * stars m d p) * stars m d j := by ring
      _ ≤ (#(traceLayer F m p) * stars m d (j+1)) * stars m d j := Nat.mul_le_mul_right _ b
      _ = _ := by ring

#print axioms trace_ratio
end TwoLevels
