import WideTrail
open Finset Nat
set_option maxHeartbeats 1500000
namespace TwoLevels.Wide
variable {n p k x y i j : ℕ} {H G : Family n} {f : ℕ → ℕ}

inductive Rule where
  | move (i : ℕ)
  | empty
  | path (extra : ℕ) (t : Trail)
namespace Rule

def left (i : ℕ) : Rule → List ℕ
  | .move _ | .empty => [i]
  | .path _ t => i :: t.cuts

def right : Rule → List ℕ
  | .move j => [j]
  | .empty => []
  | .path _ t => t.nodes

def more (t : Trail) (extra : ℕ) := List.replicate extra t.first ++ t.nodes
def scheduleWords (k : ℕ) (f : ℕ → ℕ) (i : ℕ) (u : List ℕ) :=
  List.replicate (k - u.length) (f i) ++ u.map f

def ok (n p k : ℕ) (f : ℕ → ℕ) (i : ℕ) : Rule → Bool
  | .move j => transfer n p (f i) (f j)
  | .empty => low n p (f i) && fits n k (scheduleWords k f i [])
  | .path extra t => low n p (f i) && t.ok n p f &&
      fits n k (scheduleWords k f i (more t extra))

lemma forced (h : Allowed n p k H G) (eq : n+1 = k*(p+1)) (bd : n+1 ≤ 63)
    (hp : 0 < p) (c : ∀ i, Col n p (f i)) (small : low n p (f i) = true)
    (u : List ℕ) (valid : ∀ j ∈ u, low n p (f j) = false)
    (test : fits n k (scheduleWords k f i u) = true)
    (sel : score p H G (f i) = 1) : ∃ j ∈ u, score p H G (f j) = 1 := by
  by_contra! no
  have sm : readEdge n (f i) ∈ H := by
    by_contra z
    simp [score,z,small] at sel
  apply contradict_fit h eq bd hp test
  · intro w hw
    rcases List.mem_append.mp hw with z|z
    · rw [(List.mem_replicate.mp z).2];exact (c i).bound
    · obtain ⟨j,_,rfl⟩ := List.mem_map.mp z
      exact (c j).bound
  · intro w hw
    rcases List.mem_append.mp hw with z|z
    · rw [(List.mem_replicate.mp z).2]
      exact mem_union_left _ sm
    · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp z
      apply mem_union_right
      by_contra notG
      exact no j hj (by simp [score,valid j hj,notG])

lemma more_mem {t : Trail} {extra : ℕ} (e : j ∈ more t extra) : j ∈ t.nodes := by
  rcases List.mem_append.mp e with z|z
  · rw [(List.mem_replicate.mp z).2]; exact t.start
  exact z

theorem sound (h : Allowed n p k H G) (eq : n+1 = k*(p+1)) (bd : n+1 ≤ 63)
    (hp : 0 < p) (c : ∀ i, Col n p (f i)) (r : Rule) (test : r.ok n p k f i = true) :
    gain (score p H G ∘ f) (r.left i) ≤ gain (score p H G ∘ f) r.right := by
  have pos : 1 ≤ k := by
    by_contra! lk;rw [show k=0 by omega,zero_mul] at eq; omega
  have cap : p+1 ≤ 63 := by
    have := Nat.mul_le_mul_right (p+1) pos;omega
  cases r with
  | move j =>
    simp only [left,right,gain_cons,gain_nil,add_zero,Function.comp_apply]
    exact transfer_sound h cap (c i) (c j) test
  | empty =>
    simp only [ok,Bool.and_eq_true] at test
    simp only [left,right,gain_cons,gain_nil,add_zero,Function.comp_apply]
    rcases score01 p H G (f i) with s|s
    · exact s.le
    · obtain ⟨j,hj,_⟩ := forced h eq bd hp c test.1 [] (by simp) test.2 s
      contradiction
  | path e t =>
    simp only [ok,Bool.and_eq_true] at test
    simp only [left,right,gain_cons,Function.comp_apply]
    rcases score01 p H G (f i) with s|s
    · have h1 := Trail.dominate h cap c test.1.2 _ t.start
      have h2 := score0 p H G (f t.first)
      omega
    · obtain ⟨j,hj,ej⟩ := forced h eq bd hp c test.1.1 (more t e)
        (fun _ hz => Trail.high test.1.2 _ (more_mem hz)) test.2 s
      rw [s,← ej]
      exact Trail.dominate h cap c test.1.2 _ (more_mem hj)

#print axioms sound
end Rule
end TwoLevels.Wide
