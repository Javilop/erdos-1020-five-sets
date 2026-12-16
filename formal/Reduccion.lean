import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Set.Pairwise.Basic
import Mathlib.Combinatorics.SetFamily.Compression.UV
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Tauto

/-!
This module adapts the left-compression lemmas of Daniel-Antoniu
Bence-Muk (2026), MIT, included as LICENCIA-Bence-Muk.txt with this module.
Original source: https://github.com/bence-muk/erdos-matching-k3/blob/ba22d9910ec26a587a12d1aea72563448c012127/lean/LeanVerifier/Solved/Erdos1020R4K3.lean
Adapted via the MIT-licensed erdos-1020-six-sets/formal/Reduccion.lean (2026).
-/

/-- A hypergraph `F` contains a matching of size `k` if it has a `k`-element subset of
pairwise disjoint edges. -/
def HasMatching {n : ℕ} (F : Finset (Finset (Fin n))) (k : ℕ) : Prop :=
  ∃ M : Finset (Finset (Fin n)),
    M ⊆ F ∧ M.card = k ∧ (M : Set (Finset (Fin n))).PairwiseDisjoint id

namespace Erdos1020Proof
open Finset

/-! ## Section 2: Erdős Left-Shifting Theorem -/

/-- A hypergraph `F` on `Fin n` is left-shifted if replacing any vertex `j ∈ e` by a smaller
vertex `i ∉ e` keeps the edge in `F`. -/
def IsLeftShifted {n : ℕ} (F : Finset (Finset (Fin n))) : Prop :=
  ∀ (i j : Fin n), i < j → ∀ e ∈ F, j ∈ e → i ∉ e → insert i (e.erase j) ∈ F

/-- Single-pair left-shift operator `S_{ij}(F)` using Mathlib's `UV.compression`. -/
def shift {n : ℕ} (i j : Fin n) (F : Finset (Finset (Fin n))) : Finset (Finset (Fin n)) :=
  UV.compression ({i} : Finset (Fin n)) ({j} : Finset (Fin n)) F

lemma compress_singleton_eq {n : ℕ} (i j : Fin n) (hij : i ≠ j) (e : Finset (Fin n)) :
    UV.compress ({i} : Finset (Fin n)) ({j} : Finset (Fin n)) e =
      if j ∈ e ∧ i ∉ e then insert i (e.erase j) else e := by
  unfold UV.compress
  have hcond : (Disjoint ({i} : Finset (Fin n)) e ∧ ({j} : Finset (Fin n)) ≤ e) ↔ (j ∈ e ∧ i ∉ e) := by
    simp [Finset.disjoint_singleton_left, and_comm]
  by_cases h : j ∈ e ∧ i ∉ e
  · rw [if_pos (hcond.mpr h), if_pos h]
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_insert,
      Finset.mem_erase]
    by_cases hxi : x = i
    · subst hxi; simp [hij]
    · by_cases hxj : x = j
      · subst hxj; simp [hxi]
      · simp [hxi, hxj]
  · rw [if_neg (fun hc => h (hcond.mp hc)), if_neg h]

lemma card_shift {n : ℕ} (i j : Fin n) (F : Finset (Finset (Fin n))) :
    (shift i j F).card = F.card := by
  let stay := F.filter (fun e => UV.compress ({i} : Finset (Fin n)) ({j} : Finset (Fin n)) e ∈ F)
  let move := F.filter (fun e => UV.compress ({i} : Finset (Fin n)) ({j} : Finset (Fin n)) e ∉ F)
  have hshift_eq : shift i j F = stay ∪ move.image (UV.compress ({i} : Finset (Fin n)) ({j} : Finset (Fin n))) := by
    unfold shift UV.compression
    congr 1
    ext x
    simp only [Finset.mem_filter, Finset.mem_image, move]
    constructor
    · rintro ⟨⟨a, ha, rfl⟩, hx⟩; exact ⟨a, ⟨ha, hx⟩, rfl⟩
    · rintro ⟨a, ⟨ha, hna⟩, rfl⟩; exact ⟨⟨a, ha, rfl⟩, hna⟩
  have hdisj : Disjoint stay (move.image (UV.compress ({i} : Finset (Fin n)) ({j} : Finset (Fin n)))) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases Finset.mem_image.mp hx2 with ⟨a, ha, rfl⟩
    exact (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hx1).1
  rw [hshift_eq, Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injOn UV.compress_injOn,
      ← Finset.card_union_of_disjoint (Finset.disjoint_filter_filter_not F _ _),
      Finset.filter_union_filter_not_eq]

lemma uniform_shift {n r : ℕ} (i j : Fin n) (F : Finset (Finset (Fin n)))
    (hunif : ∀ e ∈ F, e.card = r) : ∀ e ∈ shift i j F, e.card = r := by
  have hsized : (F : Set (Finset (Fin n))).Sized r := fun e he => hunif e he
  have hcard : ({i} : Finset (Fin n)).card = ({j} : Finset (Fin n)).card := by simp
  have h' := hsized.uvCompression hcard
  intro e he
  exact h' he

lemma no_matching_shift {n k : ℕ} (i j : Fin n) (hij : i ≠ j)
    (F : Finset (Finset (Fin n))) (hno : ¬ HasMatching F k) :
    ¬ HasMatching (shift i j F) k := by
  intro ⟨M, hMsub, hMcard, hMdisj⟩
  apply hno
  by_cases hMF : M ⊆ F
  · exact ⟨M, hMF, hMcard, hMdisj⟩
  rw [Finset.not_subset] at hMF
  rcases hMF with ⟨e0, he0M, he0F⟩
  have he0S : e0 ∈ shift i j F := hMsub he0M
  have hi_e0 : i ∈ e0 :=
    Finset.singleton_subset_iff.mp (UV.le_of_mem_compression_of_notMem he0S he0F)
  have hj_e0 : j ∉ e0 :=
    Finset.disjoint_singleton_left.mp (UV.disjoint_of_mem_compression_of_notMem he0S he0F)
  have he0'_mem : insert j (e0.erase i) ∈ F := by
    have h := UV.sup_sdiff_mem_of_mem_compression_of_notMem he0S he0F
    convert h using 1
    ext x
    simp only [Finset.mem_insert, Finset.mem_erase, Finset.mem_sdiff,
      Finset.mem_singleton]
    by_cases hxj : x = j
    · subst hxj; simp [hij.symm]
    · by_cases hxi : x = i
      · subst hxi; simp [hxj]
      · simp [hxj, hxi]
  have hother_ni : ∀ e ∈ M, e ≠ e0 → i ∉ e := by
    intro e heM hne hi_e
    exact Finset.disjoint_left.mp (hMdisj heM he0M hne) hi_e hi_e0
  have hother_F : ∀ e ∈ M, e ≠ e0 → e ∈ F := by
    intro e heM hne
    by_contra heF
    have hi_e : i ∈ e := Finset.singleton_subset_iff.mp
      (UV.le_of_mem_compression_of_notMem (hMsub heM) heF)
    exact hother_ni e heM hne hi_e
  let e0' : Finset (Fin n) := insert j (e0.erase i)
  by_cases hexj : ∃ e1 ∈ M, j ∈ e1
  · rcases hexj with ⟨e1, he1M, hj_e1⟩
    have he1_ne : e1 ≠ e0 := fun h => hj_e0 (h ▸ hj_e1)
    have hi_e1 : i ∉ e1 := hother_ni e1 he1M he1_ne
    have he1S : e1 ∈ shift i j F := hMsub he1M
    have he1'_mem : insert i (e1.erase j) ∈ F := by
      have h := UV.sup_sdiff_mem_of_mem_compression he1S
        (Finset.singleton_subset_iff.mpr hj_e1)
        (Finset.disjoint_singleton_left.mpr hi_e1)
      convert h using 1
      ext x
      simp only [Finset.mem_insert, Finset.mem_erase, Finset.mem_sdiff,
        Finset.mem_singleton]
      by_cases hxi : x = i
      · subst hxi; simp [hij]
      · by_cases hxj : x = j
        · subst hxj; simp [hxi]
        · simp [hxi, hxj]
    let e1' : Finset (Fin n) := insert i (e1.erase j)
    let M0 : Finset (Finset (Fin n)) := (M.erase e0).erase e1
    have hM0_ni_nj : ∀ e ∈ M0, i ∉ e ∧ j ∉ e := by
      intro e he
      have h1 : e ≠ e1 := (Finset.mem_erase.mp he).1
      have h2 : e ∈ M.erase e0 := (Finset.mem_erase.mp he).2
      have h3 : e ≠ e0 := (Finset.mem_erase.mp h2).1
      have h4 : e ∈ M := (Finset.mem_erase.mp h2).2
      refine ⟨hother_ni e h4 h3, ?_⟩
      intro hj_e
      exact Finset.disjoint_left.mp (hMdisj h4 he1M h1) hj_e hj_e1
    have he0'_disj_e1' : Disjoint e0' e1' := by
      rw [Finset.disjoint_left]
      intro x hx0 hx1
      simp only [e0', e1', Finset.mem_insert, Finset.mem_erase] at hx0 hx1
      rcases hx0 with rfl | ⟨hxi, hxe0⟩
      · rcases hx1 with hji | ⟨hjx, _⟩
        · exact hij hji.symm
        · exact hjx rfl
      · rcases hx1 with rfl | ⟨_, hxe1⟩
        · exact hxi rfl
        · exact Finset.disjoint_left.mp (hMdisj he0M he1M he1_ne.symm) hxe0 hxe1
    have he0'_ne_e1' : e0' ≠ e1' := by
      intro h
      have hj_in : j ∈ e1' := h ▸ Finset.mem_insert_self j (e0.erase i)
      simp [e1', hij.symm] at hj_in
    have he0'_not_M0 : e0' ∉ M0 := fun h => (hM0_ni_nj e0' h).2 (Finset.mem_insert_self _ _)
    have he1'_not_M0 : e1' ∉ M0 := fun h => (hM0_ni_nj e1' h).1 (Finset.mem_insert_self _ _)
    let M' : Finset (Finset (Fin n)) := insert e0' (insert e1' M0)
    refine ⟨M', ?_, ?_, ?_⟩
    · intro e he
      simp only [M', Finset.mem_insert] at he
      rcases he with rfl | rfl | heM0
      · exact he0'_mem
      · exact he1'_mem
      · have h2 := Finset.mem_erase.mp (Finset.mem_erase.mp heM0).2
        exact hother_F e h2.2 h2.1
    · rw [Finset.card_insert_of_notMem (by simp [he0'_ne_e1', he0'_not_M0]),
          Finset.card_insert_of_notMem he1'_not_M0]
      have he1_in : e1 ∈ M.erase e0 := Finset.mem_erase.mpr ⟨he1_ne, he1M⟩
      have hc1 : M0.card + 1 = (M.erase e0).card := Finset.card_erase_add_one he1_in
      have hc2 : (M.erase e0).card + 1 = M.card := Finset.card_erase_add_one he0M
      omega
    · intro a ha b hb hab
      have hdisj_M0_e0' : ∀ e ∈ M0, Disjoint e e0' := by
        intro e heM0
        rw [Finset.disjoint_left]
        intro x hxe hxe0'
        have h2 := Finset.mem_erase.mp (Finset.mem_erase.mp heM0).2
        simp only [e0', Finset.mem_insert, Finset.mem_erase] at hxe0'
        rcases hxe0' with rfl | ⟨_, hxe0⟩
        · exact (hM0_ni_nj e heM0).2 hxe
        · exact Finset.disjoint_left.mp (hMdisj h2.2 he0M h2.1) hxe hxe0
      have hdisj_M0_e1' : ∀ e ∈ M0, Disjoint e e1' := by
        intro e heM0
        rw [Finset.disjoint_left]
        intro x hxe hxe1'
        have h1 := Finset.mem_erase.mp heM0
        have h2 := Finset.mem_erase.mp h1.2
        simp only [e1', Finset.mem_insert, Finset.mem_erase] at hxe1'
        rcases hxe1' with rfl | ⟨_, hxe1⟩
        · exact (hM0_ni_nj e heM0).1 hxe
        · exact Finset.disjoint_left.mp (hMdisj h2.2 he1M h1.1) hxe hxe1
      simp only [M', Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at ha hb
      rcases ha with rfl | rfl | ha0 <;> rcases hb with rfl | rfl | hb0
      · exact (hab rfl).elim
      · exact he0'_disj_e1'
      · exact (hdisj_M0_e0' b hb0).symm
      · exact he0'_disj_e1'.symm
      · exact (hab rfl).elim
      · exact (hdisj_M0_e1' b hb0).symm
      · exact hdisj_M0_e0' a ha0
      · exact hdisj_M0_e1' a ha0
      · exact hMdisj (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase ha0))
          (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hb0)) hab
  · push Not at hexj
    let M0 : Finset (Finset (Fin n)) := M.erase e0
    have he0'_not_M0 : e0' ∉ M0 := fun h =>
      hexj e0' (Finset.mem_of_mem_erase h) (Finset.mem_insert_self _ _)
    let M' : Finset (Finset (Fin n)) := insert e0' M0
    refine ⟨M', ?_, ?_, ?_⟩
    · intro e he
      simp only [M', Finset.mem_insert] at he
      rcases he with rfl | heM0
      · exact he0'_mem
      · exact hother_F e (Finset.mem_of_mem_erase heM0) (Finset.ne_of_mem_erase heM0)
    · rw [Finset.card_insert_of_notMem he0'_not_M0, Finset.card_erase_add_one he0M, hMcard]
    · intro a ha b hb hab
      have hdisj_M0_e0' : ∀ e ∈ M0, Disjoint e e0' := by
        intro e heM0
        rw [Finset.disjoint_left]
        intro x hxe hxe0'
        have h2 := Finset.mem_erase.mp heM0
        simp only [e0', Finset.mem_insert, Finset.mem_erase] at hxe0'
        rcases hxe0' with rfl | ⟨_, hxe0⟩
        · exact hexj e h2.2 hxe
        · exact Finset.disjoint_left.mp (hMdisj h2.2 he0M h2.1) hxe hxe0
      simp only [M', Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at ha hb
      rcases ha with rfl | ha0 <;> rcases hb with rfl | hb0
      · exact (hab rfl).elim
      · exact (hdisj_M0_e0' b hb0).symm
      · exact hdisj_M0_e0' a ha0
      · exact hMdisj (Finset.mem_of_mem_erase ha0) (Finset.mem_of_mem_erase hb0) hab

def familyWeight {n : ℕ} (F : Finset (Finset (Fin n))) : ℕ :=
  ∑ e ∈ F, ∑ x ∈ e, x.val

lemma weight_shift_lt {n : ℕ} (i j : Fin n) (hij : i < j) (F : Finset (Finset (Fin n)))
    (e0 : Finset (Fin n)) (he0 : e0 ∈ F) (hj : j ∈ e0) (hi : i ∉ e0)
    (hnot : insert i (e0.erase j) ∉ F) :
    familyWeight (shift i j F) < familyWeight F := by
  have hne : i ≠ j := ne_of_lt hij
  let stay := F.filter (fun e => UV.compress ({i} : Finset (Fin n)) ({j} : Finset (Fin n)) e ∈ F)
  let move := F.filter (fun e => UV.compress ({i} : Finset (Fin n)) ({j} : Finset (Fin n)) e ∉ F)
  have hshift_eq : shift i j F = stay ∪ move.image (UV.compress ({i} : Finset (Fin n)) ({j} : Finset (Fin n))) := by
    unfold shift UV.compression
    congr 1
    ext x
    simp only [Finset.mem_filter, Finset.mem_image, move]
    constructor
    · rintro ⟨⟨a, ha, rfl⟩, hx⟩; exact ⟨a, ⟨ha, hx⟩, rfl⟩
    · rintro ⟨a, ⟨ha, hna⟩, rfl⟩; exact ⟨⟨a, ha, rfl⟩, hna⟩
  have hdisj : Disjoint stay (move.image (UV.compress ({i} : Finset (Fin n)) ({j} : Finset (Fin n)))) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases Finset.mem_image.mp hx2 with ⟨a, ha, rfl⟩
    exact (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hx1).1
  have hinj : Set.InjOn (UV.compress ({i} : Finset (Fin n)) ({j} : Finset (Fin n))) move :=
    UV.compress_injOn
  have hF_split : familyWeight F = (∑ e ∈ stay, ∑ x ∈ e, x.val) + (∑ e ∈ move, ∑ x ∈ e, x.val) := by
    unfold familyWeight
    rw [← Finset.sum_union (Finset.disjoint_filter_filter_not F _ _),
        Finset.filter_union_filter_not_eq]
  have hS_split : familyWeight (shift i j F) =
      (∑ e ∈ stay, ∑ x ∈ e, x.val) +
      (∑ e ∈ move, ∑ x ∈ UV.compress ({i} : Finset (Fin n)) ({j} : Finset (Fin n)) e, x.val) := by
    unfold familyWeight
    rw [hshift_eq, Finset.sum_union hdisj, Finset.sum_image (fun a ha b hb hab => hinj ha hb hab)]
  rw [hS_split, hF_split]
  have hmove_lt : ∀ e ∈ move,
      (∑ x ∈ UV.compress ({i} : Finset (Fin n)) ({j} : Finset (Fin n)) e, x.val) <
      (∑ x ∈ e, x.val) := by
    intro e he
    have heF := (Finset.mem_filter.mp he).1
    have heN := (Finset.mem_filter.mp he).2
    rw [compress_singleton_eq i j hne e] at heN ⊢
    by_cases hc : j ∈ e ∧ i ∉ e
    · rw [if_pos hc]
      have hi_er : i ∉ e.erase j := fun h => hc.2 (Finset.mem_of_mem_erase h)
      rw [Finset.sum_insert hi_er]
      have hsum_e : ∑ x ∈ e, x.val = j.val + ∑ x ∈ e.erase j, x.val :=
        (Finset.add_sum_erase e (fun x : Fin n => x.val) hc.1).symm
      rw [hsum_e]
      have : i.val < j.val := hij
      omega
    · rw [if_neg hc] at heN
      exact (heN heF).elim
  have he0_move : e0 ∈ move := by
    refine Finset.mem_filter.mpr ⟨he0, ?_⟩
    rw [compress_singleton_eq i j hne e0, if_pos ⟨hj, hi⟩]
    exact hnot
  have hlt : (∑ e ∈ move, ∑ x ∈ UV.compress ({i} : Finset (Fin n)) ({j} : Finset (Fin n)) e, x.val) <
      ∑ e ∈ move, ∑ x ∈ e, x.val :=
    Finset.sum_lt_sum (fun e he => le_of_lt (hmove_lt e he)) ⟨e0, he0_move, hmove_lt e0 he0_move⟩
  omega

theorem exists_leftShifted_matchingFree {n r k : ℕ}
    (F : Finset (Finset (Fin n))) (hunif : ∀ e ∈ F, e.card = r) (hno : ¬ HasMatching F k) :
    ∃ F' : Finset (Finset (Fin n)),
      F'.card = F.card ∧ (∀ e ∈ F', e.card = r) ∧ ¬ HasMatching F' k ∧ IsLeftShifted F' := by
  classical
  suffices ∀ w : ℕ, ∀ F : Finset (Finset (Fin n)), familyWeight F = w →
      (∀ e ∈ F, e.card = r) → ¬ HasMatching F k →
      ∃ F' : Finset (Finset (Fin n)),
        F'.card = F.card ∧ (∀ e ∈ F', e.card = r) ∧ ¬ HasMatching F' k ∧ IsLeftShifted F' from
    this (familyWeight F) F rfl hunif hno
  intro w
  induction w using Nat.strong_induction_on with
  | _ w ih =>
    intro F hw hunif hno
    by_cases hls : IsLeftShifted F
    · exact ⟨F, rfl, hunif, hno, hls⟩
    · unfold IsLeftShifted at hls
      push Not at hls
      rcases hls with ⟨i, j, hij, e0, he0, hj, hi, hnot⟩
      have hlt : familyWeight (shift i j F) < w := by
        rw [← hw]
        exact weight_shift_lt i j hij F e0 he0 hj hi hnot
      obtain ⟨F', hcard', hunif', hno', hls'⟩ :=
        ih (familyWeight (shift i j F)) hlt (shift i j F) rfl
          (uniform_shift i j F hunif) (no_matching_shift i j (ne_of_lt hij) F hno)
      exact ⟨F', hcard'.trans (card_shift i j F), hunif', hno', hls'⟩

end Erdos1020Proof
