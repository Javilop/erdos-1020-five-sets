import Reduccion

open Finset Erdos1020Proof
namespace TwoLevels
variable {n k r : ℕ}

abbrev Edge (n : ℕ) := Finset (Fin n)
abbrev Family (n : ℕ) := Finset (Edge n)

def cut (A : Edge n) (t : ℕ) := A.filter (fun x => x.val < t)

def occ (A : Edge n) (t : ℕ) := (cut A t).card

lemma occ_last (A : Edge n) : occ A n = A.card := by
  simp [occ, cut, filter_true_of_mem]

lemma jumped {A : Edge n} {t : ℕ} (ht : t < n) :
    occ A (t+1) = occ A t + if (⟨t,ht⟩ : Fin n) ∈ A then 1 else 0 := by
  let i : Fin n := ⟨t,ht⟩
  have hn : i ∉ cut A t := fun h => (Nat.lt_irrefl t) (mem_filter.mp h).2
  by_cases hi : i ∈ A
  · have eq : cut A (t+1) = insert i (cut A t) := by
      ext j
      simp only [cut,mem_filter,mem_insert]
      constructor
      · rintro ⟨hj,h⟩
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with h'|h'
        · exact Or.inr ⟨hj,h'⟩
        · exact Or.inl (Fin.ext h')
      · rintro (rfl|⟨hj,h⟩)
        · exact ⟨hi,Nat.lt_succ_self _⟩
        · exact ⟨hj,Nat.lt_succ_of_lt h⟩
    change (cut A (t+1)).card = _ + if i ∈ A then _ else _
    rw [eq,card_insert_of_notMem hn,if_pos hi]
    rfl
  · have eq : cut A (t+1) = cut A t := by
      ext j
      simp only [cut,mem_filter]
      constructor
      · rintro ⟨hj,h⟩
        exact ⟨hj,lt_of_le_of_ne (Nat.le_of_lt_succ h) (fun he => hi ((Fin.ext he : j = i) ▸ hj))⟩
      · exact fun ⟨hj,h⟩ => ⟨hj,Nat.lt_succ_of_lt h⟩
    simp [occ,eq,show (⟨t,ht⟩ : Fin n) ∉ A from hi]

/-- Dominance on cumulative counts suffices in a compressed family. -/
theorem move_earlier {F : Family n} (sh : IsLeftShifted F) (A B : Edge n)
    (hA : A ∈ F) (same : A.card = B.card)
    (early : ∀ t ≤ n, occ A t ≤ occ B t) : B ∈ F := by
  classical
  suffices ∀ d : ℕ, ∀ C : Edge n, (C \ B).card = d → C ∈ F →
      C.card = B.card → (∀ t ≤ n, occ C t ≤ occ B t) → B ∈ F from
    this _ A rfl hA same early
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro C hd hc hcard mono
    by_cases h : C ⊆ B
    · exact (eq_of_subset_of_card_le h hcard.ge) ▸ hc
    obtain ⟨z,hz,hz'⟩ := not_subset.mp h
    have ne : (C \ B).Nonempty := ⟨z,mem_sdiff.mpr ⟨hz,hz'⟩⟩
    let j := (C \ B).min' ne
    obtain ⟨hj,hjb⟩ := mem_sdiff.mp (show j ∈ C \ B from min'_mem _ _)
    have small : cut C j.val ⊆ cut B j.val := by
      intro x hx
      obtain ⟨hxc,hlt⟩ := mem_filter.mp hx
      refine mem_filter.mpr ⟨?_,hlt⟩
      by_contra hb
      exact (not_le_of_gt hlt) (min'_le _ x (mem_sdiff.mpr ⟨hxc,hb⟩))
    have less : (cut C j.val).card < (cut B j.val).card := by
      have v := mono (j.val+1) j.isLt
      rw [jumped j.isLt,jumped j.isLt,if_pos hj,if_neg hjb] at v
      unfold occ at v
      omega
    obtain ⟨i,hi,hi'⟩ := exists_mem_notMem_of_card_lt_card less
    obtain ⟨hib,hij⟩ := mem_filter.mp hi
    have hic : i ∉ C := fun h => hi' (mem_filter.mpr ⟨h,hij⟩)
    let E := insert i (C.erase j)
    have hE : E ∈ F := sh i j hij C hc hj hic
    have lt : (E \ B).card < d := by
      rw [← hd]
      refine card_lt_card ⟨?_,fun sub => ?_⟩
      · intro x hx
        obtain ⟨hx,hxb⟩ := mem_sdiff.mp hx
        rcases mem_insert.mp hx with rfl|hx
        · exact (hxb hib).elim
        · exact mem_sdiff.mpr ⟨mem_of_mem_erase hx,hxb⟩
      · have ej := (mem_sdiff.mp (sub (mem_sdiff.mpr ⟨hj,hjb⟩))).1
        exact (mem_erase.mp ((mem_insert.mp ej).resolve_left (ne_of_gt (show i < j from hij)))).1 rfl
    refine ih _ lt E rfl hE ?_ ?_
    · have hnot : i ∉ C.erase j := fun h => hic (mem_of_mem_erase h)
      unfold E
      rw [card_insert_of_notMem hnot,card_erase_of_mem hj]
      have := card_pos.mpr (show C.Nonempty from ⟨j,hj⟩)
      omega
    · intro t ht
      by_cases hjt : j.val < t
      · have hjc : j ∈ cut C t := mem_filter.mpr ⟨hj,hjt⟩
        have hno : i ∉ (cut C t).erase j := fun h => hic (mem_filter.mp (mem_of_mem_erase h)).1
        have hpos := card_pos.mpr (show (cut C t).Nonempty from ⟨j,hjc⟩)
        have h0 := mono t ht
        unfold occ at h0 ⊢
        have eq : cut E t = insert i ((cut C t).erase j) := by
          unfold cut E
          rw [filter_insert, if_pos (show i.val < t from lt_trans hij hjt),filter_erase]
        rw [eq,card_insert_of_notMem hno,card_erase_of_mem hjc]
        omega
      · apply card_le_card
        intro x hx
        obtain ⟨hx,hxt⟩ := mem_filter.mp hx
        refine mem_filter.mpr ⟨?_,hxt⟩
        rcases mem_insert.mp hx with rfl|hx
        · exact hib
        · have hxj : x.val < j.val := by omega
          exact (mem_filter.mp (small (mem_filter.mpr ⟨mem_of_mem_erase hx,hxj⟩))).1

end TwoLevels
