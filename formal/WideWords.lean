import Mixed
open Finset Nat Erdos1020Proof
set_option maxHeartbeats 1500000
namespace TwoLevels
namespace Wide
variable {n x y i t r : ℕ}

/-- One word has n digits in base 128. The least significant digit
is the number of occupied positions among the first one. -/
def dig (x : ℕ) : ℕ → ℕ
  | 0 => x%128
  | j+1 => dig (x/128) j

def pref (x : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => dig x j

def readEdge (n x : ℕ) : Edge n :=
  univ.filter (fun i => pref x i.val < pref x (i.val+1))

def check (r : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, l, w => Nat.beq l r && Nat.beq w 0
  | j+1,l,w =>
    let z := w%128
    Nat.ble l z && Nat.ble z (l+1) && check r j z (w/128)

def Valid (n r x : ℕ) := check r n 0 x = true

lemma inject_check {l : ℕ} (a : check r n l x = true) (b : check r n l y = true)
    (e : ∀ i < n, dig x i = dig y i) : x = y := by
  induction n generalizing l x y with
  | zero => simp only [check,Bool.and_eq_true,Nat.beq_eq] at a b; omega
  | succ n ih =>
    simp only [check,Bool.and_eq_true] at a b
    have d : x%128 = y%128 := e 0 (Nat.zero_lt_succ n)
    rw [← d] at b
    have := ih a.2 b.2 (fun i hi => e (i+1) (Nat.succ_lt_succ hi))
    omega

lemma check_imp {l : ℕ} (a : check r n l x = true) :
    (match n with | 0 => l | j+1 => dig x j) = r ∧
    ∀ j < n, let u := (match j with | 0 => l | i+1 => dig x i)
             u ≤ dig x j ∧ dig x j ≤ u+1 := by
  induction n generalizing l x with
  | zero => simp [check] at a; exact ⟨a.1,by simp⟩
  | succ n ih =>
    simp only [check,Bool.and_eq_true,Nat.ble_eq] at a
    obtain ⟨last,steps⟩ := ih a.2
    constructor
    · cases n <;> exact last
    intro j hj
    cases j with
    | zero => exact a.1
    | succ j =>
      have s := steps j (by omega)
      cases j <;> exact s

theorem Valid.step (a : Valid n r x) (hi : i<n) :
    pref x i ≤ pref x (i+1) ∧ pref x (i+1) ≤ pref x i + 1 := by
  have v := (check_imp a).2 i hi
  cases i <;> exact v

theorem Valid.occupation (a : Valid n r x) (ht : t ≤ n) :
    occ (readEdge n x) t = pref x t := by
  induction t with
  | zero => simp [occ,cut,pref]
  | succ t ih =>
    have v := a.step ht
    rw [jumped ht,ih (by omega)]
    have test : (⟨t,ht⟩ : Fin n) ∈ readEdge n x ↔ pref x t < pref x (t+1) := by
      simp [readEdge]
    rw [if_congr test rfl rfl]
    split <;> omega

theorem Valid.size (a : Valid n r x) : #(readEdge n x) = r := by
  rw [← occ_last,a.occupation (le_refl _)]
  have l := (check_imp a).1
  cases n <;> exact l

theorem Valid.small (a : Valid n r x) (hi : i<n) : dig x i ≤ r := by
  have z : occ (readEdge n x) (i+1) ≤ #(readEdge n x) := card_le_card (filter_subset _ _)
  rw [a.size,a.occupation hi] at z
  exact z

theorem Valid.injective (a : Valid n r x) (b : Valid n r y)
    (e : readEdge n x = readEdge n y) : x = y := by
  apply inject_check a b
  intro i hi
  have z := a.occupation (t:=i+1) hi
  rw [e,b.occupation hi] at z
  exact z.symm

end Wide
end TwoLevels
