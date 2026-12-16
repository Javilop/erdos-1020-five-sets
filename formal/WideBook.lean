import WideFitting
open Finset Nat
set_option maxHeartbeats 1500000
namespace TwoLevels.Wide
variable {n p k x y i j a b : ℕ} {H G : Family n}

/-- All codes for p-parts lie below the first code with last digit p+1. -/
def low (n p x : ℕ) := Nat.blt x ((p+1)*128^(n-1))
def width (n p x : ℕ) : ℕ := if low n p x then p else p+1
def Col (n p x : ℕ) : Prop := Valid n (width n p x) x

lemma Col.lower (v : Col n p x) (t : low n p x = true) : Valid n p x := by
  simpa only [Col,width,t,if_true] using v
lemma Col.upper (v : Col n p x) (t : low n p x = false) : Valid n (p+1) x := by
  simpa only [Col,width,t,Bool.false_eq_true,if_false] using v
lemma Col.bound (v : Col n p x) : ∃ d ≤ p+1, Valid n d x :=
  ⟨_,by unfold width;split <;> omega,v⟩
lemma Col.size (v : Col n p x) : #(readEdge n x) = width n p x := Valid.size v
lemma Col.separate (v : Col n p x) (u : Col n p y) (e : readEdge n x = readEdge n y) :
    x = y := by
  have d := v.size.symm.trans ((congrArg Finset.card e).trans u.size)
  unfold Col at v
  rw [d] at v
  exact v.injective u e

def score (p : ℕ) (H G : Family n) (x : ℕ) : ℤ :=
  if low n p x then if readEdge n x ∈ H then 1 else 0
  else if readEdge n x ∈ G then 0 else 1

lemma score01 (p : ℕ) (H G : Family n) (x : ℕ) :
    score p H G x = 0 ∨ score p H G x = 1 := by unfold score;split_ifs <;> simp
lemma score0 (p : ℕ) (H G : Family n) (x : ℕ) :
    0 ≤ score p H G x := by have := score01 p H G x; omega

/-- A binary book, addressed least significant bit first. -/
inductive Book where
  | leaf (word pos neg : ℕ)
  | fork (l r : Book)

namespace Book
variable {s : Book}

def get : Book → ℕ → ℕ
  | .leaf w _ _, _ => w
  | .fork l r, i => if Nat.beq (i%2) 0 then l.get (i/2) else r.get (i/2)
def inc : Book → ℕ → ℕ → ℕ → Book
  | .leaf w l r, _, u, v => .leaf w (l+u) (r+v)
  | .fork l r, i, u, v => if Nat.beq (i%2) 0 then .fork (l.inc (i/2) u v) r
    else .fork l (r.inc (i/2) u v)
def value (p : ℕ) (H G : Family n) : Book → ℤ
  | .leaf w a b => ((a:ℤ)-b)*score p H G w
  | .fork l r => l.value p H G + r.value p H G
def labels : Book → List ℕ
  | .leaf w _ _ => [w]
  | .fork l r => l.labels ++ r.labels
def size : Book → ℕ
  | .leaf _ _ _ => 1
  | .fork l r => l.size + r.size
def left : Book → ℕ
  | .leaf w _ _ => w
  | .fork l _ => l.left
def right : Book → ℕ
  | .leaf w _ _ => w
  | .fork _ r => r.right
def ordered : Book → Bool
  | .leaf _ _ _ => true
  | .fork l r => l.ordered && r.ordered && Nat.blt l.right r.left
def blank : Book → Bool
  | .leaf _ a b => Nat.beq a 0 && Nat.beq b 0
  | .fork l r => l.blank && r.blank
def valid (n p : ℕ) : Book → Bool
  | .leaf w _ _ => check (width n p w) n 0 w
  | .fork l r => l.valid n p && r.valid n p
def covered (n p a b : ℕ) : Book → Bool
  | .leaf w u v => if low n p w then Nat.ble (v+a) u else Nat.ble v (u+b)
  | .fork l r => l.covered n p a b && r.covered n p a b

lemma length (s : Book) : s.labels.length = s.size := by
  induction s <;> simp_all [size,labels]
lemma cols (v : s.valid n p = true) : ∀ x ∈ s.labels, Col n p x := by
  induction s with
  | leaf => simp only [labels,List.mem_singleton];rintro x rfl; exact v
  | fork l r li ri =>
    simp only [valid,Bool.and_eq_true] at v
    intro x hx
    rcases List.mem_append.mp hx with z|z
    · exact li v.1 _ z
    · exact ri v.2 _ z
lemma range (o : s.ordered = true) (m : x ∈ s.labels) : s.left ≤ x ∧ x ≤ s.right := by
  induction s with
  | leaf => simp_all [labels,left,right]
  | fork l r li ri =>
    simp only [ordered,Bool.and_eq_true,Nat.blt_eq] at o
    have le (t : Book) (ord : t.ordered = true) : t.left ≤ t.right := by
      induction t with
      | leaf => exact le_refl _
      | fork a b u v =>
        simp only [ordered,Bool.and_eq_true,Nat.blt_eq] at ord
        exact (u ord.1.1).trans (ord.2.le.trans (v ord.1.2))
    simp only [left,right]
    rcases List.mem_append.mp m with z|z
    · have a := li o.1.1 z;have := le r o.1.2;omega
    · have b := ri o.1.2 z;have := le l o.1.1;omega
lemma distinct (o : s.ordered = true) : s.labels.Nodup := by
  induction s with
  | leaf => simp [labels]
  | fork l r li ri =>
    simp only [ordered,Bool.and_eq_true,Nat.blt_eq] at o
    refine List.nodup_append.mpr ⟨li o.1.1,ri o.1.2,?_⟩
    intro x hx y hr eq; subst y
    exact (not_lt_of_ge ((r.range o.1.2 hr).1.trans (l.range o.1.1 hx).2)) o.2
lemma access (s : Book) (i : ℕ) : s.get i ∈ s.labels := by
  induction s generalizing i with
  | leaf => simp [get,labels]
  | fork l r li ri =>
    simp only [get,labels,List.mem_append]
    split
    · exact Or.inl (li _)
    · exact Or.inr (ri _)
lemma inc_get (s : Book) (i a b j : ℕ) : (s.inc i a b).get j = s.get j := by
  induction s generalizing i j with
  | leaf => rfl
  | fork l r li ri =>
    simp only [inc]
    split <;> simp only [get,li,ri]
lemma inc_labels (s : Book) (i a b : ℕ) : (s.inc i a b).labels = s.labels := by
  induction s generalizing i with
  | leaf => rfl
  | fork l r li ri => simp only [inc];split <;> simp only [labels,li,ri]
lemma inc_value (s : Book) (i a b p : ℕ) (H G : Family n) :
    (s.inc i a b).value p H G = s.value p H G + ((a:ℤ)-b)*score p H G (s.get i) := by
  induction s generalizing i with
  | leaf => simp only [inc,value,get,Nat.cast_add]; ring
  | fork l r li ri =>
    simp only [inc,get];split <;> simp only [value,li,ri] <;> ring
lemma blank_value (p : ℕ) (H G : Family n) (z : s.blank = true) :
    s.value p H G = 0 := by
  induction s with
  | leaf => simp_all [blank,value,Nat.beq_eq]
  | fork l r li ri =>
    simp only [blank,Bool.and_eq_true] at z
    rw [value,li z.1,ri z.2,zero_add]

end Book
end TwoLevels.Wide
