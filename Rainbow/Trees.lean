import Rainbow.Minimum

/-! All 2-trees without a universal vertex, including every path square
from six vertices on. The six-vertex example still has an ordered split. -/
namespace Rainbow.Cone
open Graph SmallTrees Finset Filter
variable {W : Type*} [DecidableEq W] {X : Finset W} {G : W → W → Prop}
    [DecidableRel G]

theorem tree_count (sym : ∀ x y, G x y → G y x) (loop : ∀ x, ¬ G x x)
    (tree : TwoTree G X) :
    2 ≤ X.card ∧ twiceEdges G X + 6 = 4*X.card := by
  induction tree with
  | edge x y ne base =>
    have xy := (base x (by simp) y (by simp)).mpr ne
    rw [card_pair ne,edge_insert sym loop (by simpa using ne : x ∉ ({y} : Finset W))]
    simp only [twiceEdges,card_filter,sum_singleton,loop,if_false,xy,if_true]
    decide
  | @step S x y z prev hx hy xy fresh _ out _ ih =>
    have ne : x ≠ y := fun e => loop y (e ▸ xy)
    have two : S.filter (G z) = {x,y} := by
      ext i
      simp only [mem_filter,mem_insert,mem_singleton]
      exact ⟨fun h => (out _ h.1).mp h.2,fun h => by
        have m : i ∈ S := h.elim (fun e => e.symm ▸ hx) (fun e => e.symm ▸ hy)
        exact ⟨m,(out _ m).mpr h⟩⟩
    rw [edge_insert sym loop fresh,two,card_pair ne,card_insert_of_not_mem fresh]
    omega

theorem tree_linear (sym : ∀ x y, G x y → G y x) (loop : ∀ x, ¬ G x x)
    (tree : TwoTree G X) (no : ¬ ∃ u, Centre X G u) : Linear X G := by
  obtain ⟨n,count⟩ := tree_count sym loop tree
  exact noncone sym loop Subset.rfl n count.ge no

omit [DecidableRel G] in
theorem tree_small [Fintype W] (tree : TwoTree G univ) (size : Fintype.card W ≤ 5) :
    BeyondLinear univ G := by
  have small (t : ℕ) (ht : t ≤ 3) (iso : Iso G (Book.adj t)) : Fits G (Book.adj 3) := by
    obtain ⟨e,rel⟩ := iso
    let f : Book.Node t → Book.Node 3 := Option.map (Option.map (Fin.castLE ht))
    have inj : Function.Injective f := by
      rintro (_|(_|i)) (_|(_|j)) <;> simp [f]
    refine ⟨f ∘ e.symm,inj.comp e.symm.injective,fun x y h => ?_⟩
    have old : Book.adj t (e.symm x) (e.symm y) := (rel _ _).mpr (by simpa using h)
    suffices ∀ a b, Book.adj t a b → Book.adj 3 (f a) (f b) from this _ _ old
    rintro (_|(_|i)) (_|(_|j)) <;> simp [Book.adj,Book.arc,Book.l,Book.r,Book.leaf,f]
  apply covered
  rcases small_isos tree size with ⟨_,h⟩|⟨_,h⟩|⟨_,h⟩|⟨_,h|h⟩
  · exact .inl (small 0 (by decide) h)
  · exact .inl (small 1 (by decide) h)
  · exact .inl (small 2 (by decide) h)
  · exact .inl (small 3 le_rfl h)
  obtain ⟨e,rel⟩ := h
  exact .inr ⟨e.symm,e.symm.injective,fun x y h => (rel _ _).mpr (by simpa using h)⟩

theorem path_linear (m : ℕ) (hm : 6 ≤ m) : Linear univ (Gem.square m) := by
  classical
  apply tree_linear (fun _ _ h => ⟨h.1.symm,h.2.2,h.2.1⟩) (fun _ h => h.1 rfl)
    (square_twoTree m (by omega))
  rintro ⟨u,_,all⟩
  have near (v : Fin m) : v.val ≤ u.val + 2 ∧ u.val ≤ v.val + 2 := by
    by_cases e : v = u
    · subst v; omega
    exact ⟨(all v (mem_univ _) e).2.2,(all v (mem_univ _) e).2.1⟩
  have a := near ⟨0,by omega⟩
  have b := near ⟨5,by omega⟩
  simp only at a b
  omega

private noncomputable local instance decSquare (m : ℕ) : DecidableRel (Gem.square m) := by
  intro x y
  unfold Gem.square
  infer_instance

theorem six_ordered : OrderedSplit univ (Gem.square 6) := by
  let r : Fin 6 → ℕ := ![0,1,2,2,1,0]
  apply ordered_certificate (fun _ _ h => ⟨h.1.symm,h.2.2,h.2.1⟩) (fun _ h => h.1 rfl)
    {0,1,4,5} (subset_univ _) r
  all_goals decide

theorem six : TwoTree (Gem.square 6) univ ∧ OrderedSplit univ (Gem.square 6) ∧
    Linear univ (Gem.square 6) :=
  ⟨square_twoTree _ (by decide),six_ordered,path_linear _ le_rfl⟩

end Rainbow.Cone
