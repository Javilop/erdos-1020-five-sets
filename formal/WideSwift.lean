import WideSeed
open Finset Nat
set_option maxHeartbeats 1400000
namespace TwoLevels.Wide
variable {n j p k x y i r w b l : ℕ}

def places : ℕ → ℕ
  | 0 => 0
  | a+1 => 1+128*places a

/-- If the digits of w are partial occupancies, r*128^j - 127*w
is the base-128 word of their successive differences. -/
theorem fast_digits (hr : r ≤ 63) (hj : l+j ≤ 126) (e : 127*w+b+l = r*128^j)
    (mask : (b &&& places j) = b) : check r j l w = true := by
  induction j generalizing l w b with
  | zero =>
    simp [places] at mask
    simp only [pow_zero,mul_one] at e
    simp only [check,Bool.and_eq_true,Nat.beq_eq]
    omega
  | succ j ih =>
    have head : b%128 ≤ 1 := by
      have g := congrArg (fun z => dig z 0) mask
      rw [dig_and] at g
      have u := Nat.and_le_right (n:=dig b 0) (m:=dig (places (j+1)) 0)
      rw [g,show dig (places (j+1)) 0 = 1 by rw [dig,places];omega] at u
      exact u
    have tail : (b/128 &&& places j) = b/128 := by
      have g := congrArg (fun z => z/128) mask
      rw [show (b &&& places (j+1))/128 = b/128 &&& (places (j+1)/128) by
        simpa only [Nat.shiftRight_eq_div_pow] using
          Nat.shiftRight_and_distrib (i:=7) (a:=b) (b:=places (j+1))] at g
      rw [show places (j+1)/128 = places j by rw [places]; omega] at g
      exact g
    rw [pow_succ,← Nat.mul_assoc] at e
    have digit : w%128 = l+b%128 := by omega
    simp only [check,Bool.and_eq_true,Nat.ble_eq]
    exact ⟨⟨by omega,by omega⟩,ih (by omega) (by omega) tail⟩

def goodWord (n r w : ℕ) : Bool :=
  let v := r*128^n
  let d := 127*w
  let u := v-d
  Nat.ble d v && Nat.beq (u &&& places n) u

theorem word_ok (hr : r ≤ 63) (hn : n ≤ 63) (test : goodWord n r w = true) :
    Valid n r w := by
  simp only [goodWord,Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq] at test
  exact fast_digits hr (by omega : 0+n≤126) (by omega) test.2

namespace Book
def fast (n p : ℕ) : Book → Bool
  | .leaf w _ _ => goodWord n (width n p w) w
  | .fork a b => a.fast n p && b.fast n p
def swift (n p : ℕ) (s : Book) : Bool := s.blank && s.fast n p && s.ordered

theorem from_fast {s : Book} (hn : n ≤ 63) (hp : p+1 ≤ 63)
    (v : s.fast n p = true) : s.valid n p = true := by
  induction s with
  | leaf w _ _ =>
    have h : width n p w ≤ 63 := by unfold width;split <;> omega
    exact word_ok h hn v
  | fork l r li ri =>
    simp only [fast,Bool.and_eq_true] at v
    exact Bool.and_eq_true_iff.mpr ⟨li v.1,ri v.2⟩

theorem from_swift {s : Book} (hn : n ≤ 63) (hp : p+1 ≤ 63)
    (v : s.swift n p = true) : s.ready n p = true := by
  simp only [swift,Bool.and_eq_true] at v
  simp only [ready,Bool.and_eq_true]
  exact ⟨⟨v.1.1,from_fast hn hp v.1.2⟩,v.2⟩

theorem join_size {L R : Book} {c d : ℕ} (a : L.size = c) (b : R.size = d) :
    (L.fork R).size = c+d := by rw [size,a,b]
#print axioms from_swift
end Book
end TwoLevels.Wide
