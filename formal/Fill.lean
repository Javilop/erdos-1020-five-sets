import LayerPath
open Finset Nat Erdos1020Proof
set_option maxHeartbeats 2300000
namespace TwoLevels
variable {n k r q : ℕ}
variable {M F : Family n} {U A B C D Y T : Edge n} {i j : Fin n}

/-- Build a matching away from U by assigning one distinct centre to each part. -/
theorem fill (hr : 0 < r) (ct : C ⊆ T) (sz : #C = q)
    (room : q*r ≤ #T) (ut : Disjoint U T)
    (all : ∀ X ⊆ T, #(X : Edge n) = r → ¬ Disjoint X C → X ∈ M) : GoodPair M q U := by
  induction q generalizing C T U with
  | zero => exact ⟨∅,empty_subset _,rfl,by simp,by simp⟩
  | succ q ih =>
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < #C by omega)
    rw [Nat.succ_mul] at room
    have low : r-1 ≤ #(T \ C) := by
      have := Nat.mul_le_mul_left q hr
      rw [card_sdiff_of_subset ct];omega
    obtain ⟨A,sub,ac⟩ := exists_subset_card_eq low
    have miss : ∀ z ∈ A, z ∉ C := fun _ hz => (mem_sdiff.mp (sub hz)).2
    have xa : x ∉ A := fun h => miss _ h hx
    let B := insert x A
    have bs : B ⊆ T := insert_subset (ct hx) (sub.trans sdiff_subset)
    have bc : #B = r := by unfold B;rw [card_insert_of_notMem xa,ac];omega
    have bm : B ∈ M := all B bs bc (fun d => disjoint_left.mp d (mem_insert_self _ _) hx)
    have rest : C.erase x ⊆ T \ B := by
      intro z hz
      have ⟨zx,zc⟩ := mem_erase.mp hz
      exact mem_sdiff.mpr ⟨ct zc,fun a => miss z ((mem_insert.mp a).resolve_left zx) zc⟩
    have rc : #(C.erase x) = q := by rw [card_erase_of_mem hx,sz];omega
    have rt : q*r ≤ #(T \ B) := by rw [card_sdiff_of_subset bs,bc];omega
    have ru : Disjoint (U ∪ B) (T \ B) :=
      disjoint_union_left.mpr ⟨ut.mono_right sdiff_subset,sdiff_disjoint.symm⟩
    obtain ⟨Z,hz,sz,pw,sep⟩ := ih rest rc rt ru (by
      intro X xs xc z
      exact all X (xs.trans sdiff_subset) xc (fun w => z (w.mono_right (erase_subset _ _))))
    have bo : ∀ e ∈ Z, Disjoint B e := fun _ h => (disjoint_union_left.mp (sep _ h)).2
    have nb := not_previously (by omega : 0 < #B) bo
    refine ⟨insert B Z,insert_subset bm hz,by rw [card_insert_of_notMem nb,sz],
      add_edge pw bo,?_⟩
    intro e he
    rcases mem_insert.mp he with rfl|a
    · exact ut.mono_right bs
    · exact (disjoint_union_left.mp (sep _ a)).1

/-- Connectivity of the disjointness graph on a full layer. -/
theorem connected {P : Edge n → Prop} (room : 2*k+1 ≤ #U)
    (e : ∀ ⦃A B : Edge n⦄, A ⊆ U → B ⊆ U → #A = k → #B = k → Disjoint A B → (P A ↔ P B))
    (au : A ⊆ U) (bu : B ⊆ U) (a : #A = k) (b : #B = k) : P A ↔ P B := by
  refine constant_layer ?_ au bu a b
  intro X Y xu yu x y card
  obtain ⟨Z,zu,z,d⟩ := fresh (U:=U) (k:=k) (A:=X ∪ Y) (by omega)
  have ⟨xz,yz⟩ := disjoint_union_left.mp d
  exact (e xu zu x z xz).trans (e yu zu y z yz).symm

lemma linked_of_layer (_hr : 0 < r) (room : 2*(r-1)+1 ≤ #T)
    (vf : ∀ A : Edge n, Variable M r i j A ↔ A ⊆ T ∧ #A = r-1)
    (sp : ∀ ⦃A B⦄, Variable M r i j A → Variable M r i j B →
      Disjoint A B → GoodPair M q (banned i j A B)) :
    Linked M r q i j := by
  intro P coh A B a b
  obtain ⟨u,v⟩ := (vf A).mp a
  obtain ⟨w,z⟩ := (vf B).mp b
  refine connected room ?_ u w v z
  intro X Y xt yt x y d
  have wx := (vf _).mpr ⟨xt,x⟩
  have wy := (vf _).mpr ⟨yt,y⟩
  exact coh wx wy d (sp wx wy d)

end TwoLevels
