import Shapes
import Reduction
open Finset Nat Erdos1020Proof
open scoped FinsetFamily
set_option maxHeartbeats 2600000
namespace TwoLevels
variable {n d m p k q r : ℕ} {F : Layer n}

theorem left_end {u v w h z : ℕ} (a : u*z+v*h ≤ v*z+w*h)
    (hu : v ≤ u) (small : w < v) : h = 0 := by
  by_contra! h0
  have b := Nat.mul_lt_mul_of_pos_right small (Nat.pos_of_ne_zero h0)
  have := Nat.mul_le_mul_right z hu
  omega

theorem right_end {u v w h z : ℕ} (a : u*z+v*h ≤ v*z+w*h)
    (hu : w ≤ u) (small : v < w) (hz : h ≤ z) : h = z := by
  by_contra! h0
  have b := Nat.mul_lt_mul_of_pos_right small (show 0<z-h by omega)
  rw [Nat.mul_sub,Nat.mul_sub] at b
  have p := Nat.mul_le_mul_left v hz
  have q := Nat.mul_le_mul_left w hz
  have r := Nat.mul_le_mul_right z hu
  omega

theorem complete_end (hp : 0 < p) (pd : p < d) (dm : d < m) (mn : m ≤ n)
    (s : (F : Set (Finset (Fin n))).Sized (p+1)) (A : side F m d p)
    (gt : stars n (d+(n-m)) (p+1) < m.choose (p+1))
    (sz : m.choose (p+1) ≤ #F) : IsComplete F (p+1) m :=
  complete_from_traces (by omega) mn s sz (left_end (interpolate hp pd dm mn s A) sz gt)

theorem star_end (hp : 0 < p) (pd : p+1 < d) (dm : d < m) (mn : m ≤ n)
    (s : (F : Set (Finset (Fin n))).Sized (p+1)) (A : side F m d p)
    (gt : m.choose (p+1) < stars n (d+(n-m)) (p+1))
    (sz : stars n (d+(n-m)) (p+1) ≤ #F) : isStar F (p+1) (m-d) := by
  have aux : p < d := by omega
  have hs := right_end (interpolate hp aux dm mn s A) sz gt (upper_small hp aux dm mn A)
  obtain ⟨C,c,sub⟩ := covered_by_gap hp pd dm mn s A hs
  have eq : F = onCentres (p+1) C := eq_of_subset_of_card_le sub (by
    rw [on_card,c,show n-(m-d)=d+(n-m) by omega];exact sz)
  exact ⟨C,c,fun _ => by rw [eq,on_iff]⟩

theorem left_side (k : ℕ) (mn : m < n) (hk : 0 < k)
    (hyp : PlaneAt m m d p k)
    (s : (F : Set (Finset (Fin n))).Sized (p+1)) (sh : IsLeftShifted F)
    (hm : ¬ HasMatching F k) : side F m d p := by
  have b := inflate mn.le hyp _ _ (admissible s sh mn hk hm)
  have e := gap_card F mn.le (p+1)
  unfold side
  rwa [show #(gaps F m (p+1)) = m.choose (p+1) - #(traceLayer F m (p+1)) by omega]

/-- Classification of compressed extremizers on the two strict sides
of the transition, assuming the same single finite inequality. -/
theorem shifted_shape (hp : 0 < p) (hk : 3 ≤ k) (mn : (p+1)*k ≤ n)
    (hyp : LocalBound (p+1) k)
    (s : (F : Set (Finset (Fin n))).Sized (p+1)) (sh : IsLeftShifted F)
    (hm : ¬ HasMatching F k)
    (sz : max (((p+1)*k-1).choose (p+1)) (stars n (n-k+1) (p+1)) ≤ #F) :
    (stars n (n-k+1) (p+1) < ((p+1)*k-1).choose (p+1) →
      IsComplete F (p+1) ((p+1)*k-1)) ∧
    (((p+1)*k-1).choose (p+1) < stars n (n-k+1) (p+1) → isStar F (p+1) (k-1)) := by
  let m := (p+1)*k-1
  let d := k*p
  have em : (p+1)*k = d+k := by unfold d;ring
  have j := Nat.mul_le_mul_right p hk
  have pd : p+1 < d := by unfold d;omega
  have dm : d < m := by unfold m;omega
  have sn : m < n := by unfold m;omega
  have e : d+(n-m) = n-k+1 := by unfold m;omega
  have e' : m-d = k-1 := by unfold m;omega
  have a : side F m d p := left_side k sn (by omega) hyp s sh hm
  obtain ⟨top,bot⟩ := max_le_iff.mp sz
  constructor
  · intro gt
    exact complete_end hp (by omega : p<d) dm sn.le s a (by rwa [e]) top
  · intro gt
    have z := star_end hp pd dm sn.le s a (by rwa [e]) (by rwa [e])
    rwa [e'] at z
#print axioms shifted_shape
end TwoLevels
