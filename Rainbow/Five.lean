import Rainbow.Forcing
import Rainbow.Square
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-! The five-vertex exception. Delete edge 12 of K4 on 1234,
and replace it with the path 1,0,2. -/
namespace Rainbow.Cone
open Finset Graph

def subdiv (x y : Fin 5) : Prop :=
  x ≠ y ∧ (x = 0 → y = 1 ∨ y = 2) ∧ (y = 0 → x = 1 ∨ x = 2) ∧
    ¬ (x = 1 ∧ y = 2) ∧ ¬ (x = 2 ∧ y = 1)

noncomputable instance decSubdiv : DecidableRel subdiv := by intro x y; unfold subdiv; infer_instance

theorem sub_simple : (∀ x y, subdiv x y → subdiv y x) ∧ ∀ x, ¬ subdiv x x := by decide

theorem sub_count : twiceEdges subdiv univ = 14 := by
  unfold twiceEdges
  decide

theorem sub_no : ¬ ∃ u, Centre univ subdiv u := by
  unfold Centre
  decide

theorem sub_linear : Linear univ subdiv :=
  noncone sub_simple.1 sub_simple.2 Subset.rfl (by decide)
    (by rw [sub_count]; decide) sub_no

variable {W : Type*} [DecidableEq W] {S : Finset W} {G : W → W → Prop}

private lemma forest (sym : ∀ x y, G x y → G y x)
    (thin : ∀ T ⊆ S, T.Nonempty → ∃ x ∈ T,
      ∀ a ∈ T, ∀ b ∈ T, G x a → G x b → a = b) : ¬ HasCycle G S := by
  rintro ⟨l,f,p⟩
  obtain ⟨x,hx,one⟩ := thin _ p.sub
    ⟨f 0,mem_image_of_mem _ (mem_range.mpr (by have := p.1; omega))⟩
  obtain ⟨a,b,d,ea,eb⟩ := p.two hx
  obtain ⟨ha,_,ga⟩ := p.arc ea
  obtain ⟨_,hb,gb⟩ := p.arc eb
  exact d (one a ha b hb (sym _ _ ga) gb)

/-- A checkable ordered certificate, with a right side of at most two vertices. -/
theorem ordered_certificate (sym : ∀ x y, G x y → G y x) (loop : ∀ x, ¬ G x x)
    (L : Finset W) (sub : L ⊆ S) (r : W → ℕ)
    (small : ∀ a ∈ S \ L, ∀ b ∈ S \ L, ∀ c ∈ S \ L, a = b ∨ a = c ∨ b = c)
    (inside : ∀ x ∈ L, ∀ a ∈ L, ∀ b ∈ L, r x ≤ r a → r x ≤ r b → G x a → G x b → a = b)
    (cap : ∀ x ∈ L, ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S,
      (a ∈ L → r x ≤ r a) → (b ∈ L → r x ≤ r b) → (c ∈ L → r x ≤ r c) →
      G x a → G x b → G x c → a = b ∨ a = c ∨ b = c) : OrderedSplit S G := by
  refine ⟨L,sub,forest sym ?_,forest sym ?_,?_⟩
  · intro T st ne
    obtain ⟨x,hx,lo⟩ := exists_min_image T r ne
    exact ⟨x,hx,fun a ha b hb => inside x (st hx) a (st ha) b (st hb) (lo _ ha) (lo _ hb)⟩
  · intro T st ne
    obtain ⟨x,hx⟩ := ne
    refine ⟨x,hx,fun a ha b hb xa xb => ?_⟩
    rcases small x (st hx) a (st ha) b (st hb) with e|e|e
    · exact (loop x (e.symm ▸ xa)).elim
    · exact (loop x (e.symm ▸ xb)).elim
    exact e
  intro T st ne
  obtain ⟨x,hx,lo⟩ := exists_min_image T r ne
  refine ⟨x,hx,fun a ha b hb => inside x (st hx) a (st ha) b (st hb) (lo _ ha) (lo _ hb),?_⟩
  have u : T ∪ (S \ L) ⊆ S := union_subset (st.trans sub) sdiff_subset
  have h (a) (ha : a ∈ T ∪ (S \ L)) (m : a ∈ L) : r x ≤ r a :=
    lo a ((mem_union.mp ha).resolve_right fun e => (mem_sdiff.mp e).2 m)
  exact fun a ha b hb c hc => cap x (st hx) a (u ha) b (u hb) c (u hc) (h _ ha) (h _ hb) (h _ hc)

/-- Right side 1,3. Remove 0,2,4 in that order. -/
theorem sub_ordered : OrderedSplit univ subdiv := by
  apply ordered_certificate sub_simple.1 sub_simple.2 {0,2,4} (subset_univ _) Fin.val
  all_goals decide

theorem sub_degeneracy : DegeneracyTwo subdiv univ := by
  constructor
  · intro T _ ne
    by_cases a : (0 : Fin 5) ∈ T
    · exact ⟨0,a,(card_le_card (filter_subset_filter (subdiv 0) (subset_univ T))).trans
        (by decide)⟩
    by_cases b : (1 : Fin 5) ∈ T
    · exact ⟨1,b,(card_le_card (filter_subset_filter (subdiv 1)
        (show T ⊆ univ.erase 0 from fun _ h => mem_erase.mpr
          ⟨fun e => a (e ▸ h),mem_univ _⟩))).trans (by decide)⟩
    obtain ⟨x,hx⟩ := ne
    have st : T ⊆ ({2,3,4} : Finset (Fin 5)) := by
      intro i hi
      have i0 : i ≠ 0 := fun e => a (e ▸ hi)
      have i1 : i ≠ 1 := fun e => b (e ▸ hi)
      simp only [mem_insert,mem_singleton]
      omega
    exact ⟨x,hx,(card_le_card (filter_subset_filter (subdiv x) st)).trans
      ((show ∀ x ∈ ({2,3,4} : Finset (Fin 5)),
        (({2,3,4} : Finset (Fin 5)).filter (subdiv x)).card ≤ 2 by decide) x (st hx))⟩
  exact ⟨univ,Subset.rfl,⟨0,mem_univ _⟩,by decide⟩

theorem sub_connected : Graph.Connected subdiv univ := by
  refine ⟨⟨0,mem_univ _⟩,?_⟩
  intro T sub ne
  obtain ⟨x,_,nx⟩ := exists_of_ssubset sub
  obtain ⟨y,hy⟩ := ne
  have d : x ≠ y := fun e => nx (e.symm ▸ hy)
  have short : ∀ x y, x ≠ y → subdiv x y ∨ ∃ z, subdiv x z ∧ subdiv z y := by decide
  rcases short x y d with h|⟨z,xz,zy⟩
  · exact ⟨x,mem_univ _,nx,y,hy,h⟩
  by_cases hz : z ∈ T
  · exact ⟨x,mem_univ _,nx,z,hz,xz⟩
  exact ⟨z,mem_univ _,hz,y,hy,zy⟩

end Rainbow.Cone
