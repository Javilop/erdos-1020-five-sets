import WideDigits
import Mathlib.Algebra.BigOperators.Fin
open Finset Nat Erdos1020Proof
set_option maxHeartbeats 1500000
namespace TwoLevels.Wide
variable {n x y i t r p k : ℕ} {u : List ℕ} {H G : Family n}

theorem earlier (a : Valid n r x) (b : Valid n r y) (r0 : r ≤ 63)
    (test : leDigits n x y = true) {F : Family n} (sh : IsLeftShifted F)
    (m : readEdge n x ∈ F) : readEdge n y ∈ F := by
  apply move_earlier sh _ _ m (a.size.trans b.size.symm)
  intro j hj
  rw [a.occupation hj,b.occupation hj]
  cases j with
  | zero => exact le_rfl
  | succ j =>
    exact leDigits_sound (fun _ q => (a.small q).trans r0) (fun _ q => (b.small q).trans r0) test hj

lemma dig_sum (small : ∀ x ∈ u, ∀ j < n, dig x j ≤ r) (cap : u.length*r ≤ 63) (hi : i < n) :
    dig u.sum i = (u.map fun v => dig v i).sum ∧ dig u.sum i ≤ u.length*r := by
  induction u generalizing i with
  | nil =>
    have e : dig 0 i = 0 := by
      clear hi
      induction i <;> simp_all [dig]
    simp [e]
  | cons a u ih =>
    simp only [List.length_cons,Nat.succ_mul] at cap ⊢
    have low {z : ℕ} (hz : z < n) := ih (fun x hx => small _ (List.mem_cons_of_mem _ hx)) (by omega) hz
    have h := small a List.mem_cons_self
    have ok : ∀ j < n, dig a j + dig u.sum j < 128 := by
      intro j hj
      have := h j hj
      have := (low hj).2
      omega
    rw [List.sum_cons,dig_add ok hi]
    have := h _ hi
    have ⟨eq,b⟩ := low hi
    simp only [List.map_cons,List.sum_cons]
    exact ⟨congrArg (dig a i + ·) eq,by omega⟩

def fits (n k : ℕ) (u : List ℕ) : Bool :=
  Nat.beq u.length k && leDigits n u.sum (deadlines n 1)

lemma fits_prefix (sz : ∀ x ∈ u, ∃ d ≤ p+1, Valid n d x)
    (eq : n+1 = k*(p+1)) (bd : n+1 ≤ 63) (test : fits n k u = true)
    (ht : t ≤ n) : (u.map (fun v => occ (readEdge n v) t)).sum ≤ t := by
  simp only [fits,Bool.and_eq_true,Nat.beq_eq] at test
  have cap : u.length*(p+1) ≤ 63 := by rw [test.1,← eq]; exact bd
  have a : ∀ v ∈ u, ∀ j < n, dig v j ≤ p+1 := by
    intro v hv j hj
    obtain ⟨d,hd,z⟩ := sz v hv
    exact (z.small hj).trans hd
  cases t with
  | zero => simp [occ,cut]
  | succ t =>
    have test1 : ∀ j < n, dig u.sum j ≤ 63 := fun _ h => (dig_sum a cap h).2.trans cap
    have test2 : ∀ j < n, dig (deadlines n 1) j ≤ 63 := by
      intro j hj
      rw [dig_deadline (by omega) hj]
      omega
    have s := leDigits_sound test1 test2 test.2 ht
    rw [dig_deadline (by omega) ht,(dig_sum a cap ht).1,one_add] at s
    have e : u.map (fun v => occ (readEdge n v) (t+1)) = u.map (fun v => dig v t) := by
      refine List.map_congr_left fun v hv => ?_
      obtain ⟨d,_,z⟩ := sz v hv
      exact z.occupation ht
    rwa [e]

theorem contradict_fit (h : Allowed n p k H G) (eq : n+1 = k*(p+1)) (bd : n+1 ≤ 63)
    (hp : 0 < p) (test : fits n k u = true) (sz : ∀ x ∈ u, ∃ d ≤ p+1, Valid n d x)
    (m : ∀ v ∈ u, readEdge n v ∈ H ∪ G) : False := by
  have hu : u.length = k := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp test).1
  subst k
  apply h.block eq hp (fun i => readEdge n (u.get i)) (fun i => m _ (u.get_mem i))
  intro t ht
  have e : List.ofFn (fun i => occ (readEdge n (u.get i)) t) =
      u.map (fun v => occ (readEdge n v) t) := by
    change List.ofFn ((fun v => occ (readEdge n v) t) ∘ u.get) = _
    rw [← List.map_ofFn,List.ofFn_get]
  rw [← Fin.sum_ofFn,e]
  exact fits_prefix sz eq bd test ht

#print axioms contradict_fit
end TwoLevels.Wide
