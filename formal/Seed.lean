import Book
import KernelRfl
open Finset Nat
namespace TwoLevels.Packed.Book
variable {n p : ℕ} {l r : Book}

def ready (n p : ℕ) (s : Book) : Bool := s.blank && s.valid n p && s.ordered

lemma join_ready (a : l.ready n p = true) (b : r.ready n p = true)
    (ord : Nat.blt l.right r.left = true) : (l.fork r).ready n p = true := by
  simp only [ready,Bool.and_eq_true] at a b
  simp only [ready,blank,valid,ordered,a.1.1,a.1.2,a.2,b.1.1,b.1.2,b.2,ord,Bool.and_self]

lemma join_covered {a b : ℕ} (u : l.covered n p a b = true) (v : r.covered n p a b = true) :
    (l.fork r).covered n p a b = true := by simp [covered,u,v]

end TwoLevels.Packed.Book
