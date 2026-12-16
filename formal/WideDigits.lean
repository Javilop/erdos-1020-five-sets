import WideWords

open Finset Erdos1020Proof
namespace TwoLevels
variable {n k r : ℕ}

namespace Wide

/- Each base-128 digit is a prefix occupancy. The following comparison
    uses the top bit of every digit as a guard. -/
variable {m x y i : ℕ}

lemma dig_and (x y i : ℕ) : dig (x &&& y) i = dig x i &&& dig y i := by
  induction i generalizing x y with
  | zero => exact Nat.and_mod_two_pow (n:=7)
  | succ i ih =>
    have h : (x &&& y) / 128 = x/128 &&& y/128 := by
      simpa only [Nat.shiftRight_eq_div_pow] using (Nat.shiftRight_and_distrib (i:=7) (a:=x) (b:=y))
    simp only [dig,h,ih]

lemma dig_add (lim : ∀ j < n, dig x j + dig y j < 128) (hi : i < n) :
    dig (x+y) i = dig x i + dig y i := by
  have h := lim 0 (by omega)
  simp only [dig] at h
  induction i generalizing x y n with
  | zero => simp only [dig]; omega
  | succ i ih =>
    have e : (x+y)/128 = x/128+y/128 := by omega
    simp only [dig,e]
    refine ih (n:=n-1) ?_ (by omega) ?_
    · intro j hj
      exact lim (j+1) (by omega)
    · exact lim 1 (by omega)

lemma dig_sub (big : y ≤ x) (ok : ∀ j < n, dig y j ≤ dig x j) (hi : i < n) :
    dig (x-y) i = dig x i - dig y i := by
  have h := ok 0 (by omega)
  simp only [dig] at h
  induction i generalizing x y n with
  | zero => simp only [dig]; omega
  | succ i ih =>
    have e : (x-y)/128 = x/128-y/128 := by omega
    simp only [dig,e]
    refine ih (n:=n-1) (by omega) ?_ (by omega) ?_
    · intro j hj
      exact ok (j+1) (by omega)
    · exact ok 1 (by omega)

def guard : ℕ → ℕ
  | 0 => 0
  | k+1 => 64+128*guard k

def deadlines : ℕ → ℕ → ℕ
  | 0,_ => 0
  | k+1,t => t + 128 * deadlines k (t+1)

lemma dig_guard (hi : i < n) : dig (guard n) i = 64 := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => rw [guard,dig];omega
    | succ i =>
      rw [guard,dig,show (64+128*guard n)/128=guard n by omega]
      exact ih (by omega)

lemma dig_deadline {t : ℕ} (ht : t+n ≤ 128) (hi : i < n) :
    dig (deadlines n t) i = t+i := by
  induction n generalizing i t with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => rw [deadlines,dig]; omega
    | succ i =>
      rw [deadlines,dig,show (t+128*deadlines n (t+1))/128=deadlines n (t+1) by omega]
      rw [ih (by omega) (by omega)]
      omega

def leDigits (n x y : ℕ) : Bool :=
  let v := guard n
  Nat.ble x (y+v) && Nat.beq (((y+v)-x) &&& v) v

lemma leDigits_sound (hx : ∀ j < n, dig x j ≤ 63) (hy : ∀ j < n, dig y j ≤ 63)
    (test : leDigits n x y = true) (hi : i < n) : dig x i ≤ dig y i := by
  simp only [leDigits,Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq] at test
  have A (j : ℕ) (hj : j < n) : dig (y+guard n) j = dig y j + 64 := by
    rw [dig_add (n:=n) _ hj,dig_guard hj]
    intro k hk
    rw [dig_guard hk]
    have := hy k hk
    omega
  have B (j : ℕ) (hj : j < n) : dig x j ≤ dig (y+guard n) j := by
    rw [A j hj]
    have := hx j hj
    omega
  have c := congrArg (fun z => dig z i) test.2
  simp only [dig_and,dig_guard hi,dig_sub test.1 B hi,A i hi] at c
  have h : 64 ≤ dig y i + 64 - dig x i := by
    have g := Nat.and_le_left (n:=dig y i+64-dig x i) (m:=64)
    rwa [c] at g
  omega

end Wide
end TwoLevels
