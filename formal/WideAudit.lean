import WideRule
import WideTotals
open Finset Nat
set_option maxHeartbeats 1500000
namespace TwoLevels.Wide
variable {n p k x y i j : ℕ} {H G : Family n}
namespace Book
def enter (u v : ℕ) : List ℕ → Book → Book
  | [], s => s
  | i::z, s => enter u v z (s.inc i u v)

lemma enter_get (s : Book) (u v : ℕ) (z : List ℕ) :
    (enter u v z s).get = s.get := by
  induction z generalizing s with
  | nil => rfl
  | cons i z ih =>
    rw [enter,ih]
    exact funext (fun j => inc_get s i _ _ j)

lemma enter_labels (s : Book) (u v : ℕ) (z : List ℕ) :
    (enter u v z s).labels = s.labels := by
  induction z generalizing s with
  | nil => rfl
  | cons i z ih => rw [enter,ih,inc_labels]

lemma enter_value (s : Book) (u v p : ℕ) (H G : Family n) (z : List ℕ) :
    (enter u v z s).value p H G =
    s.value p H G + ((u:ℤ)-v)*gain (score p H G ∘ s.get) z := by
  induction z generalizing s with
  | nil => simp [enter]
  | cons i z ih =>
    have e : (s.inc i u v).get = s.get := funext fun _ => inc_get .. 
    rw [enter,ih,inc_value,e,gain_cons,Function.comp_apply]
    ring
end Book

structure Entry where
  wt : ℕ
  src : ℕ
  rule : Rule

def Entry.post (r : Entry) (s : Book) : Book :=
  Book.enter 0 r.wt r.rule.right (Book.enter r.wt 0 (r.rule.left r.src) s)

structure Safe (p : ℕ) (H G : Family n) (s : Book) : Prop where
  cols : ∀ x ∈ s.labels, Col n p x
  distinct : s.labels.Nodup
  length : s.labels.length = n.choose p + n.choose (p+1)
  nonpos : s.value p H G ≤ 0

def run (n p k : ℕ) : List Entry → Book → Option Book
  | [], s => some s
  | r::w, s => if r.rule.ok n p k s.get r.src then run n p k w (r.post s) else none

variable {s t : Book}

lemma Entry.advance (h : Allowed n p k H G) (eq : n+1 = k*(p+1)) (bd : n+1 ≤ 63)
    (hp : 0 < p) (safe : Safe p H G s) (r : Entry)
    (test : r.rule.ok n p k s.get r.src = true) : Safe p H G (r.post s) := by
  have lab : (r.post s).labels = s.labels := by rw [post,Book.enter_labels,Book.enter_labels]
  refine ⟨lab.symm ▸ safe.cols,lab.symm ▸ safe.distinct,lab.symm ▸ safe.length,?_⟩
  have e := r.rule.sound h eq bd hp (fun i => safe.cols _ (s.access i)) test
  rw [post,Book.enter_value,Book.enter_value,Book.enter_get]
  simp only [Nat.cast_zero,sub_zero,zero_sub,neg_mul]
  have z := mul_le_mul_of_nonneg_left e (show (0:ℤ) ≤ r.wt from Int.natCast_nonneg _)
  have := safe.nonpos
  omega

theorem sound (h : Allowed n p k H G) (eq : n+1 = k*(p+1)) (bd : n+1 ≤ 63)
    (hp : 0 < p) (safe : Safe p H G s) (w : List Entry)
    (test : run n p k w s = some t) : Safe p H G t := by
  induction w generalizing s with
  | nil => simp only [run,Option.some.injEq] at test; rwa [← test]
  | cons r w ih =>
    rw [run] at test
    split at test
    · rename_i ok
      exact ih (r.advance h eq bd hp safe ok) test
    · contradiction

theorem init (H G : Family n) (a : s.ready n p = true)
    (b : s.size = n.choose p + n.choose (p+1)) : Safe p H G s := by
  simp only [Book.ready,Bool.and_eq_true] at a
  exact ⟨Book.cols a.1.2, Book.distinct a.2, s.length.trans b, (Book.blank_value _ _ _ a.1.1).le⟩

theorem done {a b : ℕ} (h : Allowed n p k H G) (safe : Safe p H G s)
    (c : s.covered n p a b = true) : #H * a ≤ (n.choose (p+1) - #G) * b :=
  Book.close h safe.cols safe.distinct safe.length c safe.nonpos

#print axioms sound
#print axioms done
end TwoLevels.Wide
