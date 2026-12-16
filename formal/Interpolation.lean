import TraceCount
open Finset Nat
open scoped FinsetFamily
set_option maxHeartbeats 2300000
namespace TwoLevels
variable {n d k m p j r : ℕ} {F : Layer n}

/-- The weighted two-level inequality, in trace coordinates. -/
def side (F : Layer n) (m d p : ℕ) : Prop :=
  #(traceLayer F m p) * d.choose (p+1) ≤ #(gaps F m (p+1)) * stars m d p

theorem upper_small (hp : 0 < p) (pd : p < d) (dm : d < m) (mn : m ≤ n)
    (A : side F m d p) : #(traceLayer F m p) ≤ stars m d p := by
  by_contra! h
  have sp := stars_pos hp pd.le dm
  have low : d.choose (p+1) ≤ #(gaps F m (p+1)) := by
    apply Nat.le_of_mul_le_mul_left _ sp
    rw [Nat.mul_comm (stars m d p) (#(gaps F m (p+1)))]
    exact (Nat.mul_le_mul_right _ h.le).trans A
  have v := gap_lower mn dm.le (show p+1 ≤ d from pd) low (show p ≤ p+1 by omega)
  have := gap_card F mn p
  unfold stars at h
  omega

theorem interpolate (hp : 0 < p) (pd : p < d) (dm : d < m) (mn : m ≤ n)
    (s : (F : Set (Finset (Fin n))).Sized (p+1)) (A : side F m d p) :
    #F * stars m d p + m.choose (p+1) * #(traceLayer F m p) ≤
      m.choose (p+1) * stars m d p + stars n (d+(n-m)) (p+1) * #(traceLayer F m p) := by
  let h := #(traceLayer F m p)
  let c := m.choose (p+1)
  let z := stars m d p
  let f := #(traceLayer F m (p+1))
  let t := n-m
  let V := ∑ j ∈ range (p+1), #(traceLayer F m j) * t.choose (p+1-j)
  let W := ∑ j ∈ range (p+1), stars m d j * t.choose (p+1-j)
  have small := upper_small hp pd dm mn A
  have low : d.choose p ≤ #(gaps F m p) := by
    have := gap_card F mn p
    have := Nat.choose_le_choose p dm.le
    unfold stars at small
    omega
  have total : V * z ≤ W * h := by
    unfold V W
    rw [sum_mul,sum_mul]
    apply sum_le_sum
    intro j hj
    have jp := Nat.le_of_lt_succ (mem_range.mp hj)
    have h1 : #(traceLayer F m j) * z ≤ h * stars m d j := trace_ratio mn dm pd.le low jp
    calc
      _ = (#(traceLayer F m j) * z) * t.choose (p+1-j) := by ring
      _ ≤ (h * stars m d j) * t.choose (p+1-j) := Nat.mul_le_mul_right _ h1
      _ = _ := by ring
  have hsum : W + stars m d (p+1) = stars n (d+(n-m)) (p+1) := by
    have b := star_sum dm.le (n-m) (p+1)
    rw [Nat.add_sub_of_le mn] at b
    exact b
  have hs : stars m d (p+1) + d.choose (p+1) = c :=
    Nat.sub_add_cancel (Nat.choose_le_choose _ dm.le)
  have he : #(gaps F m (p+1)) + f = c := gap_card F mn (p+1)
  have upper : h * d.choose (p+1) ≤ #(gaps F m (p+1)) * z := A
  have count : #F ≤ V + f := count_traces s mn
  change #F * z + c * h ≤ c * z + stars n (d+(n-m)) (p+1) * h
  rw [← hsum]
  nlinarith only [total, upper, Nat.mul_le_mul_right z count,
      congrArg (fun x => x*h) hs, congrArg (fun x => x*z) he]

theorem either_max {u v w h z : ℕ} (hz : 0 < z) (hh : h ≤ z)
    (a : u*z+v*h ≤ v*z+w*h) : u ≤ max v w := by
  rcases le_total v w with vw | wv
  · rw [max_eq_right vw]
    apply Nat.le_of_mul_le_mul_right _ hz
    obtain ⟨b,hb⟩ := Nat.exists_eq_add_of_le vw
    rw [hb] at a ⊢
    nlinarith only [a, Nat.mul_le_mul_left b hh]
  · rw [max_eq_left wv]
    apply Nat.le_of_mul_le_mul_right _ hz
    have := Nat.mul_le_mul_right h wv
    omega

theorem trace_bound (hp : 0 < p) (pd : p < d) (dm : d < m) (mn : m ≤ n)
    (s : (F : Set (Finset (Fin n))).Sized (p+1)) (A : side F m d p) :
    #F ≤ max (m.choose (p+1)) (stars n (d+(n-m)) (p+1)) :=
  either_max (stars_pos hp pd.le dm) (upper_small hp pd dm mn A) (interpolate hp pd dm mn s A)
#print axioms trace_bound
end TwoLevels
