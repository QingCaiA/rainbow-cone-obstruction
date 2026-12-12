import Rainbow.Results

/-! Consequences for local palette requirements and separation from the diamond. -/
open Filter Finset
namespace Rainbow.Gem
open Book SmallTrees
variable {V C : Type*} {k n : ℕ}

/-- Require the palette estimate only at the orders selected by A. -/
def Local (A : Set ℕ) (c : V → V → C) (S : Finset V) : Prop :=
  ∀ T ⊆ S, T.card ∈ A → ∃ P : Finset C, P.card ≤ T.card + T.card / 2 - 1 ∧
    ∀ x ∈ T, ∀ y ∈ T, x ≠ y → c x y ∈ P

def AllLocal (A : Set ℕ) (k N : ℕ) : Prop :=
  ∀ n ≥ N, ∀ w : Fin k → ℕ, (∑ i, w i) = n.choose 2 →
    ∃ c : Fin n → Fin n → Fin k, Matches w c ∧ Local A c univ

lemma five_suffices [Fintype V] {A : Set ℕ} (h : 5 ∈ A) {c : V → V → C}
    (loc : Local A c univ) : ¬ Graph.Copy c univ (Gem.square 5) := by
  classical
  rintro ⟨f,inj,e⟩
  let T := (univ : Finset (Fin 5)).image f
  have num : T.card = 5 := by unfold T; rw [card_image_of_injOn inj]; simp
  obtain ⟨P,small,hit⟩ := loc T (subset_univ _) (num.symm ▸ h)
  let E : Finset (Fin 5 × Fin 5) := {(0,1),(1,2),(2,3),(3,4),(0,2),(1,3),(2,4)}
  have ori : Graph.Oriented E := by unfold Graph.Oriented; decide
  have adj' : ∀ i j, (i,j) ∈ E → Gem.square 5 i j := by
    unfold Gem.square; decide
  have ne : E.card ≤ P.card := by
    apply card_le_card_of_injOn (fun z => c (f z.1) (f z.2))
    · rintro ⟨x,y⟩ xy
      exact hit _ (mem_image_of_mem f (mem_univ x)) _ (mem_image_of_mem f (mem_univ y))
        (fun eq => (adj' x y xy).1 (inj (mem_univ x) (mem_univ y) eq))
    rintro ⟨x,y⟩ xy ⟨u,v⟩ uv eq
    rcases e x (mem_univ _) y (mem_univ _) (adj' _ _ xy)
      u (mem_univ _) v (mem_univ _) (adj' _ _ uv) eq with l|⟨rfl,rfl⟩
    · exact Prod.ext l.1 l.2
    exact (ori x y xy uv).elim
  have : E.card = 7 := by decide
  omega

/-- Even imposing every size costs the same order as imposing size five alone.
The constants and cutoff are independent of the set of tested sizes. -/
theorem local_order :
    ∃ L : ℕ, 0 < L ∧ ∀ᶠ k : ℕ in atTop, ∀ A : Set ℕ, 5 ∈ A → ∃ N : ℕ,
      IsLeast {n | AllLocal A k n} N ∧
      cubeScale k / L < N ∧ (N:ℝ) ≤ 49153*cubeScale k := by
  classical
  obtain ⟨L,hL,h⟩ := gem
  refine ⟨L,hL,?_⟩
  filter_upwards [h,eventually_ge_atTop 4096] with k hl hk A hA
  obtain ⟨M,least,lower,_⟩ := hl
  have up : AllLocal A k ⌈49152*cubeScale k⌉₊ := by
    intro n hn w hw
    obtain ⟨c,sc,m,hc⟩ := universal_thin (n := n) hk
      ((Nat.le_ceil _).trans (Nat.cast_le.mpr hn)) w hw
    exact ⟨c,⟨sc,m⟩,fun T hT _ => hc T hT⟩
  have ex : ∃ N, AllLocal A k N := ⟨_,up⟩
  refine ⟨Nat.find ex,Nat.isLeast_find ex,?_,?_⟩
  · apply lt_of_lt_of_le lower
    apply Nat.cast_le.mpr
    apply least.2
    intro n hn w hw
    obtain ⟨c,⟨sc,m⟩,hc⟩ := Nat.find_spec ex n hn w hw
    exact ⟨c,sc,m,five_suffices hA hc⟩
  have big : 1 ≤ cubeScale k :=
    Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ k)) (by norm_num)
  have hn : (Nat.find ex:ℝ) ≤ ↑⌈49152*cubeScale k⌉₊ := Nat.cast_le.mpr (Nat.find_min' ex up)
  have h' := Nat.ceil_lt_add_one (by positivity : 0 ≤ 49152*cubeScale k)
  linarith only [hn,h',big]

/-- A uniform gap from the four-vertex 2-tree, even if the larger target varies. -/
theorem tree_separation (M : ℝ) (hM : 0 ≤ M) : ∀ᶠ k : ℕ in atTop,
    ∃ N : ℕ, IsLeast {n | Graph.Universal univ (adj 2) k n} N ∧
      ∀ (G : V → V → Prop) (S : Finset V) [DecidableEq V],
        TwoTree G S → 5 ≤ S.card → ∃ U : ℕ, IsLeast {n | Graph.Universal S G k n} U ∧
          M*U < N := by
  obtain ⟨L,hL,books3⟩ := books 3 le_rfl
  filter_upwards [books3,Book.separation (M*49153*L) (by positivity),
      eventually_ge_atTop 4096] with k h gap hk
  obtain ⟨B,lb,lower,_⟩ := h
  obtain ⟨N,ln,diverge⟩ := gap
  obtain ⟨D,ld,diff⟩ := diverge 3 le_rfl
  have eq := ld.unique lb
  subst D
  refine ⟨N,ln,?_⟩
  intro G S _ tree size
  obtain ⟨U,lu,bound⟩ := tree_bound tree size hk
  refine ⟨U,lu,lt_of_le_of_lt ?_ diff⟩
  have ll := (div_lt_iff₀ (Nat.cast_pos.mpr hL : (0:ℝ) < L)).mp lower
  linarith only [mul_le_mul_of_nonneg_left bound hM,
    mul_le_mul_of_nonneg_left ll.le hM]
end Rainbow.Gem
