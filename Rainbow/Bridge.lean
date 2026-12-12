import Rainbow.Minimum
import Rainbow.BranchedBooks

/-! One specified edge between the new vertex and the second page.
Vertices 3,4 span the spine. The pages are 1,2 and all indices ≥5. -/
namespace Rainbow.Cone.Bridge
open Finset Graph Book Filter
noncomputable def X (t : ℕ) := range (t+3)
def spine (x : ℕ) := x = 3 ∨ x = 4

def edge (on : Bool) (x y : ℕ) :=
  (x = 0 ∧ (y = 1 ∨ on = true ∧ y = 2)) ∨
  (y = 0 ∧ (x = 1 ∨ on = true ∧ x = 2)) ∨
  (x ≠ y ∧ x ≠ 0 ∧ y ≠ 0 ∧ (spine x ∨ spine y))

noncomputable instance dec (on : Bool) : DecidableRel (edge on) := by
  intro x y
  unfold edge spine
  infer_instance

theorem sym (on : Bool) : ∀ x y, edge on x y → edge on y x := by
  unfold edge
  intros
  tauto

theorem loop (on : Bool) : ∀ x, ¬ edge on x x := by
  intro x
  unfold edge
  omega

theorem single_edge (x y : ℕ) :
    edge true x y ↔ edge false x y ∨ (x=0 ∧ y=2) ∨ (x=2 ∧ y=0) := by
  simp [edge]
  tauto

theorem size (t : ℕ) : (X t).card = t+3 := card_range _

theorem attachment (on : Bool) (z : ℕ) :
    edge on 0 z ↔ z = 1 ∨ on = true ∧ z = 2 := by simp [edge]

theorem five : ∀ i j : Fin 5, edge true i.val j.val ↔ subdiv i j := by decide

theorem linear (t : ℕ) (ht : 2 ≤ t) : Linear (X t) (edge true) := by
  have dense : twiceEdges (edge true) (range 5) = 14 := by unfold twiceEdges;decide
  have no : ∀ x ∈ range 5, ¬ ∀ y ∈ range 5, y ≠ x → edge true x y := by decide
  apply noncone (sym _) (loop _) (range_mono (show 5 ≤ t+3 by omega)) (by decide)
    (by rw [dense];decide)
  exact fun ⟨x,hx,h⟩ => no x hx h

private lemma same {a b c i j : ℕ} (ha : a=i ∨ a=j) (hb : b=i ∨ b=j) (hc : c=i ∨ c=j) :
    a=b ∨ a=c ∨ b=c := by omega

theorem ordered (t : ℕ) (on : Bool) : OrderedSplit (X t) (edge on) := by
  let L := (X t).filter fun x => x ≠ 1 ∧ x ≠ 3
  let r := fun x : ℕ => if x = 4 then 2 else if x = 2 then 1 else 0
  have item (x) (hx : x ∈ L) (a) (ha : a ∈ X t) (le : a ∈ L → r x ≤ r a)
      (e : edge on x a) :
      (a ∈ L → a = if x = 0 then 2 else 4) ∧
      (a = (if x = 0 ∨ x = 4 then 1 else 4) ∨ a = (if x = 0 then 2 else 3)) := by
    simp only [L,mem_filter] at hx le ⊢
    rw [and_iff_right ha] at le
    unfold edge spine at e
    unfold r at le
    split_ifs at le ⊢ <;> omega
  refine ordered_certificate (sym _) (loop _) L (filter_subset _ _) r ?_ ?_ ?_
  · have right (a) (ha : a ∈ X t \ L) : a = 1 ∨ a = 3 := by
      obtain ⟨m,n⟩ := mem_sdiff.mp ha
      simp [L,m] at n
      tauto
    exact fun a ha b hb c hc => same (right a ha) (right b hb) (right c hc)
  · intro x hx a ha b hb la lb xa xb
    have eq (z) (hz : z ∈ L) (l : r x ≤ r z) (e : edge on x z) :=
      (item x hx z (mem_filter.mp hz).1 (fun _ => l) e).1 hz
    exact (eq a ha la xa).trans (eq b hb lb xb).symm
  intro x hx a ha b hb c hc la lb lc xa xb xc
  exact same (item x hx a ha la xa).2 (item x hx b hb lb xb).2 (item x hx c hc lc xc).2

theorem degeneracy (t : ℕ) (ht : 2 ≤ t) (on : Bool) :
    DegeneracyTwo (edge on) (X t) := by
  constructor
  · intro T _ ne
    have small (x a b : ℕ) (hx : x ∈ T) (h : ∀ y ∈ T, edge on x y → y = a ∨ y = b) :
        ∃ x ∈ T, (T.filter (edge on x)).card ≤ 2 := by
      have sub : T.filter (edge on x) ⊆ {a,b} := fun y hy => by
        simpa only [mem_insert,mem_singleton] using h y (mem_filter.mp hy).1 (mem_filter.mp hy).2
      exact ⟨x,hx,(card_le_card sub).trans ((card_insert_le _ _).trans (by simp))⟩
    by_cases h : 0 ∈ T
    · exact small 0 1 2 h fun y _ e => by rw [attachment] at e;omega
    by_cases page : ∃ x ∈ T, ¬ spine x
    · obtain ⟨x,hx,no⟩ := page
      apply small x 3 4 hx
      intro y hy e
      have u : x ≠ 0 := fun t => h (t ▸ hx)
      have v : y ≠ 0 := fun t => h (t ▸ hy)
      simp [edge,no,u,v,spine] at e no
      omega
    push_neg at page
    obtain ⟨x,hx⟩ := ne
    exact small x 3 4 hx fun y hy _ => page y hy
  refine ⟨{1,3,4},by simp only [X,insert_subset_iff,singleton_subset_iff,mem_range]; omega,⟨1,by simp⟩,?_⟩
  cases on <;> decide

theorem connected (t : ℕ) (ht : 2 ≤ t) (on : Bool) : Connected (edge on) (X t) := by
  have h1 : 1 ∈ X t := mem_range.mpr (by omega)
  have h3 : 3 ∈ X t := mem_range.mpr (by omega)
  refine ⟨⟨1,h1⟩,?_⟩
  intro T sub ne
  by_contra! no
  have keep (x y) (hx : x ∈ T) (hy : y ∈ X t) (e : edge on x y) : y ∈ T :=
    Classical.byContradiction fun h => no y hy h x hx (sym _ _ _ e)
  have all (z) (hz : z ∈ X t) : z ∈ T ↔ 3 ∈ T := by
    by_cases z3 : z = 3
    · rw [z3]
    by_cases z0 : z = 0
    · subst z
      have a : edge on 0 1 := by simp [edge]
      have b : edge on 1 3 := by simp [edge,spine]
      exact ⟨fun h => keep _ _ (keep _ _ h h1 a) h3 b,
        fun h => keep _ _ (keep _ _ h h1 (sym _ _ _ b)) hz (sym _ _ _ a)⟩
    have e : edge on z 3 := by simp [edge,spine,z3,z0]
    exact ⟨fun h => keep _ _ h h3 e,fun h => keep _ _ h hz (sym _ _ _ e)⟩
  obtain ⟨z,hz⟩ := ne
  exact sub.2 fun y hy => (all y hy).mpr ((all z (sub.1 hz)).mp hz)

end Rainbow.Cone.Bridge
