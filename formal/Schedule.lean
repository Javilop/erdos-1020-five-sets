import Prefix

open Finset Erdos1020Proof
namespace TwoLevels
variable {n k r : ℕ}

/-- Each occurrence gets a distinct deadline key, with the point as first sort key. -/
def key (a : Fin k × Fin n) : ℕ := k * a.2.val + a.1.val

lemma key_before (x y : Fin k × Fin n) (h : x.2 < y.2) : key x < key y := by
  have v := Nat.mul_le_mul_left k (show x.2.val + 1 ≤ y.2.val from h)
  rw [Nat.mul_add,Nat.mul_one] at v
  unfold key
  omega

lemma key_inj {x y : Fin k × Fin n} (h : key x = key y) : x = y := by
  have e : x.2 = y.2 := le_antisymm (le_of_not_gt (fun z => (ne_of_lt (key_before y x z)) h.symm))
    (le_of_not_gt (fun z => (ne_of_lt (key_before x y z)) h))
  refine Prod.ext (Fin.ext ?_) e
  unfold key at h
  rw [e] at h
  exact Nat.add_left_cancel h

def jobs (A : Fin k → Edge n) : Finset (Fin k × Fin n) :=
  (univ ×ˢ univ).filter fun z => z.2 ∈ A z.1

@[simp] lemma mem_jobs (A : Fin k → Edge n) (x : Fin k × Fin n) :
    x ∈ jobs A ↔ x.2 ∈ A x.1 := by simp [jobs]

lemma jobs_card (A : Fin k → Edge n) (t : ℕ) :
    ((jobs A).filter fun z => z.2.val < t).card = ∑ i, occ (A i) t := by
  have c : ∀ (s : Finset (Fin k × Fin n)), s.card = ∑ _ ∈ s, (1:ℕ) := by
    intro s; simp
  rw [c, jobs, sum_filter, sum_filter, sum_product]
  apply sum_congr rfl
  intro i _
  calc
    _ = ∑ y ∈ (univ : Finset (Fin n)).filter (fun y => y ∈ A i), if y.val < t then (1:ℕ) else 0 := by
      rw [sum_filter]
    _ = occ (A i) t := by
      rw [show (univ.filter fun y => y ∈ A i) = A i by ext; simp, ← sum_filter]
      simp [occ,cut]

def slot (A : Fin k → Edge n) (x : Fin k × Fin n) : ℕ :=
  ((jobs A).filter fun y => key y < key x).card

lemma slot_lt {A : Fin k → Edge n} {x y : Fin k × Fin n}
    (hx : x ∈ jobs A) (h : key x < key y) : slot A x < slot A y := by
  apply card_lt_card
  constructor
  · intro z hz
    obtain ⟨hz,h'⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨hz,lt_trans h' h⟩
  · intro H
    exact (lt_irrefl _) (mem_filter.mp (H (mem_filter.mpr ⟨hx,h⟩))).2

lemma slot_le {A : Fin k → Edge n}
    (ok : ∀ t ≤ n, ∑ i, occ (A i) t ≤ t)
    {x : Fin k × Fin n} (hx : x ∈ jobs A) : slot A x ≤ x.2.val := by
  have u := ok (x.2.val+1) x.2.isLt
  rw [← jobs_card] at u
  apply Nat.le_of_lt_succ
  refine lt_of_lt_of_le (card_lt_card ?_) u
  constructor
  · intro y hy
    obtain ⟨hy,h'⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨hy,Nat.lt_succ_of_le (le_of_not_gt fun h => (not_lt_of_ge h'.le) (key_before x y h))⟩
  · intro H
    exact (lt_irrefl _) (mem_filter.mp (H (mem_filter.mpr ⟨hx,Nat.lt_succ_self _⟩))).2

theorem schedule {F : Family n} (sh : IsLeftShifted F) (card : ∀ e ∈ F, 0 < e.card)
    (A : Fin k → Edge n) (ha : ∀ i, A i ∈ F)
    (ok : ∀ t ≤ n, ∑ i, occ (A i) t ≤ t) : HasMatching F k := by
  classical
  let f (z : Fin k × Fin n) : Fin n :=
    ⟨min (slot A z) z.2.val, lt_of_le_of_lt (min_le_right _ _) z.2.isLt⟩
  have hf : ∀ x ∈ jobs A, (f x).val = slot A x :=
    fun x hx => min_eq_left (slot_le ok hx)
  have ginj : Set.InjOn f ↑(jobs A) := by
    intro x hx y hy e
    have q := congrArg Fin.val e
    rw [hf x hx,hf y hy] at q
    rcases lt_trichotomy (key x) (key y) with l | l | l
    · exact ((ne_of_lt (slot_lt hx l)) q).elim
    · exact key_inj l
    · exact ((ne_of_lt (slot_lt hy l)) q.symm).elim
  let g (i : Fin k) (v : Fin n) := f (i,v)
  have inj (i : Fin k) : Set.InjOn (g i) ↑(A i) := by
    intro a ha b hb eq
    exact congrArg Prod.snd (ginj (x₁ := (i,a)) ((mem_jobs A _).mpr ha) (x₂ := (i,b)) ((mem_jobs A _).mpr hb) eq)
  let B (i : Fin k) := (A i).image (g i)
  have same (i : Fin k) : (B i).card = (A i).card := card_image_iff.mpr (inj i)
  have mem (i : Fin k) : B i ∈ F := by
    apply move_earlier sh (A i) _ (ha i) (same i).symm
    intro t _
    have sub : (cut (A i) t).image (g i) ⊆ cut (B i) t := by
      intro a ha
      obtain ⟨b,hb,rfl⟩ := mem_image.mp ha
      obtain ⟨hb,hbt⟩ := mem_filter.mp hb
      exact mem_filter.mpr ⟨mem_image_of_mem _ hb,lt_of_le_of_lt (min_le_right _ _) hbt⟩
    have bound := card_le_card sub
    rw [card_image_iff.mpr ((inj i).mono (show ↑(cut (A i) t) ⊆ (↑(A i) : Set (Fin n)) from filter_subset _ _))] at bound
    exact bound
  have separate {i j : Fin k} {a : Fin n} (h : a ∈ B i) (l : a ∈ B j) : i = j := by
    obtain ⟨b,hb,eb⟩ := mem_image.mp h
    obtain ⟨c,hc,ec⟩ := mem_image.mp l
    exact congrArg Prod.fst (ginj (x₁ := (i,b)) ((mem_jobs A _).mpr hb) (x₂ := (j,c)) ((mem_jobs A _).mpr hc) (eb.trans ec.symm))
  refine ⟨univ.image B,?_,?_,?_⟩
  · intro e he
    obtain ⟨i,_,rfl⟩ := mem_image.mp he
    exact mem i
  · have binj : Function.Injective B := by
      intro i j e
      have hp := card_pos.mp (card _ (mem i))
      obtain ⟨a,hs⟩ := hp
      exact separate hs (show a ∈ B j by rwa [← e])
    rw [card_image_of_injective _ binj, Finset.card_univ, Fintype.card_fin]
  · intro a ha b hb ne
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    obtain ⟨j,_,rfl⟩ := mem_image.mp hb
    exact disjoint_left.mpr fun _ h h' => ne (congrArg B (separate h h'))

end TwoLevels
