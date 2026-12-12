import Rainbow.Completion
import Rainbow.Results

/-! The converse fails first at five, uniquely up to isomorphism.
A lower bound on every admissible starting order suffices for the negative direction. -/
namespace Rainbow.Cone
open Finset Filter Graph Book SmallTrees
variable {W A : Type*} {G : W → W → Prop} {H : A → A → Prop}
  {k N : ℕ} {S : Finset W}

def AtMostLinear (S : Finset W) (G : W → W → Prop) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ k : ℕ in atTop, ∃ N, Graph.Universal S G k N ∧ (N:ℝ) ≤ C*k

def BeyondLinear (S : Finset W) (G : W → W → Prop) : Prop :=
  ∀ M : ℝ, ∀ᶠ k : ℕ in atTop, ∀ N, Graph.Universal S G k N → M*k < (N:ℝ)

theorem Linear.upper (lin : Linear S G) : AtMostLinear S G := by
  obtain ⟨_,_,h⟩ := lin
  refine ⟨2,by norm_num,?_⟩
  filter_upwards [h] with k hk
  obtain ⟨N,n,_,u⟩ := hk
  exact ⟨N,n.1,by exact_mod_cast u⟩

theorem BeyondLinear.excludes (high : BeyondLinear S G) : ¬ AtMostLinear S G := by
  rintro ⟨C,_,h⟩
  obtain ⟨k,⟨N,n,u⟩,low⟩ := (h.and (high C)).exists
  exact not_le_of_gt (low N n) u

theorem Fits.restrict [Fintype W] [Fintype A] (p : Fits G H)
    (h : Graph.Universal univ G k N) : Graph.Universal univ H k N := by
  obtain ⟨f,inj,edge⟩ := p
  intro n hn w sum
  obtain ⟨c,s,m,free⟩ := h n hn w sum
  refine ⟨c,s,m,?_⟩
  rintro ⟨g,ig,rain⟩
  apply free
  refine ⟨g ∘ f,fun i _ j _ eq => inj (ig (mem_univ _) (mem_univ _) eq),?_⟩
  intro i _ j _ ij a _ b _ ab eq
  rcases rain _ (mem_univ _) _ (mem_univ _) (edge _ _ ij)
      _ (mem_univ _) _ (mem_univ _) (edge _ _ ab) eq with h|h
  · exact .inl ⟨inj h.1,inj h.2⟩
  exact .inr ⟨inj h.1,inj h.2⟩

theorem past (L : ℕ) (pos : 0 < L) (M : ℝ) :
    ∀ᶠ k : ℕ in atTop, M*k < cubeScale k / L := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_gt_atTop ((M*L)^3)),eventually_gt_atTop 0] with k big hk
  change (M*L)^3 < (k:ℝ) at big
  apply (lt_div_iff₀ (Nat.cast_pos.mpr pos : (0:ℝ) < L)).mpr
  have p : 0 ≤ cubeScale k := Real.rpow_nonneg (by positivity) _
  by_contra! no
  have h := pow_le_pow_left₀ p no 3
  rw [cubeScale_pow] at h
  have t := mul_lt_mul_of_pos_right big (show 0 < (k:ℝ)^3 by positivity)
  linarith only [h,t]

theorem small_gap :
    ∃ L : ℕ, 0 < L ∧ ∀ᶠ k : ℕ in atTop,
      ∀ (W : Type*) [Fintype W] (G : W → W → Prop),
      Fits G (adj 3) ∨ Fits G (Gem.square 5) →
      ∀ N, Graph.Universal univ G k N → cubeScale k / L < N := by
  obtain ⟨a,pa,book⟩ := books 3 le_rfl
  obtain ⟨b,pb,gem⟩ := Gem.gem
  refine ⟨max a b,by omega,?_⟩
  filter_upwards [book,gem] with k u v
  intro Z _ R cover N guar
  have p : 0 ≤ cubeScale k := Real.rpow_nonneg (by positivity) _
  rcases cover with h|h
  · obtain ⟨s,l,low,_⟩ := u
    exact lt_of_le_of_lt (div_le_div_of_nonneg_left p (Nat.cast_pos.mpr pa)
      (Nat.cast_le.mpr (le_max_left a b))) (low.trans_le (Nat.cast_le.mpr
        (l.2 (h.restrict guar))))
  obtain ⟨s,l,low,_⟩ := v
  exact lt_of_le_of_lt (div_le_div_of_nonneg_left p (Nat.cast_pos.mpr pb)
    (Nat.cast_le.mpr (le_max_right a b))) (low.trans_le (Nat.cast_le.mpr
      (l.2 (h.restrict guar))))

theorem covered [Fintype W] (h : Fits G (adj 3) ∨ Fits G (Gem.square 5)) :
    BeyondLinear univ G := by
  obtain ⟨L,pos,all⟩ := small_gap
  intro M
  filter_upwards [all,past L pos M] with k bound lo N guar
  exact lo.trans (bound W G h N guar)

theorem iso_linear [Fintype W] (iso : Iso G subdiv) : Linear univ G := by
  unfold Linear
  simp_rw [iso_threshold iso]
  exact sub_linear

theorem minimum [Fintype W] [DecidableEq W] [DecidableRel G]
    (sym : ∀ x y, G x y → G y x) (loop : ∀ x, ¬ G x x)
    (deg : DegeneracyTwo G univ) (size : Fintype.card W ≤ 5) :
    (AtMostLinear univ G ↔ Iso G subdiv) ∧
    (Linear univ G ↔ Iso G subdiv) ∧
    (¬ Iso G subdiv → BeyondLinear univ G) := by
  have key : ¬ Iso G subdiv → BeyondLinear univ G := fun no =>
    covered ((completion sym loop deg size).resolve_left no)
  have fwd : AtMostLinear univ G → Iso G subdiv := fun up =>
    Classical.byContradiction fun no => (key no).excludes up
  exact ⟨⟨fwd,fun h => (iso_linear h).upper⟩,⟨fun h => fwd h.upper,iso_linear⟩,key⟩

theorem below_five [Fintype W] [DecidableEq W] [DecidableRel G]
    (sym : ∀ x y, G x y → G y x) (loop : ∀ x, ¬ G x x)
    (deg : DegeneracyTwo G univ) (size : Fintype.card W < 5) : BeyondLinear univ G :=
  covered (.inl (small_cover sym loop deg (by omega)))

end Rainbow.Cone
