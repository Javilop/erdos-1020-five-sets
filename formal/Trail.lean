import Book
open Finset Nat
set_option maxHeartbeats 1500000
namespace TwoLevels.Packed
variable {n p k x y i j : ℕ} {H G : Family n} {f : ℕ → ℕ}

def uphill (n p x y : ℕ) :=
  !low n p x && !low n p y && leDigits n y x

def transfer (n p x y : ℕ) :=
  if low n p x then low n p y && leDigits n x y else uphill n p x y

lemma uphill_sound (h : Allowed n p k H G) (bd : p+1 ≤ 31)
    (a : Col n p x) (b : Col n p y) (ok : uphill n p x y = true) :
    score p H G x ≤ score p H G y := by
  simp only [uphill,Bool.and_eq_true,Bool.not_eq_true'] at ok
  have e := earlier (b.upper ok.1.2) (a.upper ok.1.1) bd ok.2 h.shiftG
  simp only [score,ok.1.1,ok.1.2,Bool.false_eq_true,if_false]
  split_ifs <;> first | omega | contradiction | exact False.elim (by solve_by_elim)

lemma transfer_sound (h : Allowed n p k H G) (bd : p+1 ≤ 31)
    (a : Col n p x) (b : Col n p y) (ok : transfer n p x y = true) :
    score p H G x ≤ score p H G y := by
  unfold transfer at ok
  split at ok
  · rename_i hx
    simp only [Bool.and_eq_true] at ok
    have e := earlier (a.lower hx) (b.lower ok.1) (by omega) ok.2 h.shiftH
    simp only [score,hx,ok.1,if_true]
    split_ifs <;> first | omega | contradiction | exact False.elim (by solve_by_elim)
  · exact uphill_sound h bd a b ok

def gain (v : ℕ → ℤ) (w : List ℕ) := (w.map v).sum

@[simp] lemma gain_nil (v : ℕ → ℤ) : gain v [] = 0 := rfl
@[simp] lemma gain_cons (v : ℕ → ℤ) (i : ℕ) (u : List ℕ) :
    gain v (i::u) = v i + gain v u := by simp [gain]

/-- At each step an optional vertex lies below both adjacent vertices
in the order governing the indicators of absent large sets. -/
inductive Trail where
  | tip (i : ℕ)
  | link (i : ℕ) (z : Option ℕ) (tail : Trail)
namespace Trail
variable {t : Trail}

def first : Trail → ℕ
  | .tip i => i
  | .link i _ _ => i
def nodes : Trail → List ℕ
  | .tip i => [i]
  | .link i _ u => i :: u.nodes
def cuts : Trail → List ℕ
  | .tip _ => []
  | .link _ none u => u.cuts
  | .link _ (some z) u => z :: u.cuts
def ok (n p : ℕ) (f : ℕ → ℕ) : Trail → Bool
  | .tip i => !low n p (f i)
  | .link i none u => !low n p (f i) && u.ok n p f
  | .link i (some z) u =>
    uphill n p (f z) (f i) && uphill n p (f z) (f u.first) && u.ok n p f

lemma start (t : Trail) : t.first ∈ t.nodes := by cases t <;> simp [first,nodes]
lemma high (a : t.ok n p f = true) : ∀ i ∈ t.nodes, low n p (f i) = false := by
  induction t with
  | tip i => simp only [nodes,List.mem_singleton];rintro j rfl;simpa only [ok,Bool.not_eq_true'] using a
  | link i z t ih =>
    cases z with
    | none =>
      simp only [ok,Bool.and_eq_true,Bool.not_eq_true'] at a
      intro j hj
      rcases List.mem_cons.mp hj with rfl|e
      · exact a.1
      · exact ih a.2 _ e
    | some z =>
      simp only [ok,Bool.and_eq_true] at a
      intro j hj
      rcases List.mem_cons.mp hj with rfl|e
      · have d := a.1.1
        simp only [uphill,Bool.and_eq_true,Bool.not_eq_true'] at d
        exact d.1.2
      · exact ih a.2 _ e

/-- Distinct overlaps can be subtracted along the path. In fact the same
estimate works with repeated vertices and repeated overlap indices. -/
lemma dominate (h : Allowed n p k H G) (bd : p+1 ≤ 31)
    (c : ∀ i, Col n p (f i)) (a : t.ok n p f = true) (j : ℕ) (hj : j ∈ t.nodes) :
    score p H G (f j) + gain (score p H G ∘ f) t.cuts ≤ gain (score p H G ∘ f) t.nodes := by
  induction t generalizing j with
  | tip i =>
    have : j = i := List.mem_singleton.mp hj
    simp [nodes,cuts,this,Function.comp_def]
  | link i z t ih =>
    cases z with
    | none =>
      simp only [ok,Bool.and_eq_true] at a
      simp only [nodes,cuts,gain_cons,Function.comp_apply]
      rcases List.mem_cons.mp hj with rfl|e
      · have := ih a.2 _ t.start
        have := score0 p H G (f t.first)
        omega
      · have := ih a.2 _ e
        have := score0 p H G (f i)
        omega
    | some z =>
      simp only [ok,Bool.and_eq_true] at a
      have u := uphill_sound h bd (c z) (c i) a.1.1
      have v := uphill_sound h bd (c z) (c t.first) a.1.2
      simp only [nodes,cuts,gain_cons,Function.comp_apply]
      rcases List.mem_cons.mp hj with rfl|e
      · have := ih a.2 _ t.start
        omega
      · have := ih a.2 _ e
        omega
end Trail
#print axioms Trail.dominate
end TwoLevels.Packed
