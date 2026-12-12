import Rainbow.Forcing

/-! The subgraph used to test the obstruction can omit arbitrary edges. -/
namespace Rainbow.Cone
open Graph Finset
variable {W : Type*} {G H : W → W → Prop} {S X : Finset W} {r : W → ℕ} {M : W → W → Prop}

theorem Pattern.restrict (p : Pattern X G r M) (sub : S ⊆ X)
    (edge : ∀ x ∈ S, ∀ y ∈ S, H x y → G x y) : Pattern S H r M :=
  ⟨p.nested,fun x hx y hy z hz a b xy xz =>
    p.split x (sub hx) y (sub hy) z (sub hz) a b (edge x hx y hy xy) (edge x hx z hz xz)⟩

theorem obstruction [DecidableEq W] [DecidableRel H] (loopG : ∀ x, ¬ G x x)
    (sym : ∀ x y, H x y → H y x) (loop : ∀ x, ¬ H x x)
    (sub : S ⊆ X) (edge : ∀ x ∈ S, ∀ y ∈ S, H x y → G x y)
    (size : 2 ≤ S.card) (dense : 4*S.card ≤ twiceEdges H S + 6)
    (no : ¬ ∃ u, Centre S H u) :
    (∀ k, 1 ≤ k → Graph.Universal X G k (2*k)) ∧ Linear X G := by
  have bad : ¬ ∃ r M, Pattern X G r M := by
    rintro ⟨_,_,p⟩
    exact no ((saturation (p.restrict sub edge) sym loop S Subset.rfl size).2 dense)
  exact ⟨fun _ => exclude bad,threshold loopG bad⟩

end Rainbow.Cone
