import Rainbow.Five
import Rainbow.SmallTrees

/-! A five-vertex completion argument using only nonedges.
The two successor graphs already have matching threshold bounds. -/
namespace Rainbow.Cone
open Finset Graph Book SmallTrees
variable {W A : Type*} {G : W → W → Prop} {H : A → A → Prop}

/-- The source is an ordinary (possibly non-induced) subgraph of the target. -/
def Fits (G : W → W → Prop) (H : A → A → Prop) :=
  ∃ f : W → A, Function.Injective f ∧ ∀ x y, G x y → H (f x) (f y)

private lemma book_cover [Fintype W] [DecidableEq W] (loop : ∀ x, ¬ G x x)
    (P : Finset W) (few : P.card ≤ 3) (rest : (univ \ P).card ≤ 2)
    (ind : ∀ i ∈ P, ∀ j ∈ P, ¬ G i j) : Fits G (adj 3) := by
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card P ≤ Fintype.card (Fin 3) by simpa)
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card ↥(univ \ P) ≤ Fintype.card (Fin 2) by simpa only [Fintype.card_coe,Fintype.card_fin] using rest)
  let spine : Fin 2 → Node 3 := fun i => if i = 0 then l else r
  let h (x : W) := if hx : x ∈ P then leaf (f ⟨x,hx⟩)
    else spine (g ⟨x,mem_sdiff.mpr ⟨mem_univ _,hx⟩⟩)
  have u : ∀ i j, spine i = spine j → i = j := by unfold spine;decide
  have v : ∀ i j, spine i ≠ leaf j := by unfold spine;decide
  have hi : Function.Injective h := by
    intro x y eq
    unfold h at eq
    split_ifs at eq
    · exact congrArg Subtype.val (f.injective (Option.some.inj (Option.some.inj eq)))
    · exact (v _ _ eq.symm).elim
    · exact (v _ _ eq).elim
    exact congrArg Subtype.val (g.injective (u _ _ eq))
  refine ⟨h,hi,fun x y xy => ?_⟩
  have ne : h x ≠ h y := fun e => loop x ((hi e).symm ▸ xy)
  have left : ∀ i, ∀ y, spine i ≠ y → adj 3 (spine i) y := by
    intro i y
    unfold spine
    split <;> revert y <;> simp only [adj,arc] <;> decide
  by_cases a : x ∈ P
  · have b : y ∉ P := fun b => ind x a y b xy
    apply (simple 3).1
    rw [show h y = _ from dif_neg b] at ne ⊢
    exact left _ _ ne.symm
  rw [show h x = _ from dif_neg a] at ne ⊢
  exact left _ _ ne

variable [Fintype W] [DecidableEq W] [DecidableRel G]

private lemma missing (deg : DegeneracyTwo G univ) (T : Finset W) (size : T.card = 4) :
    ∃ a ∈ T, ∃ b ∈ T, b ≠ a ∧ ¬ G a b := by
  obtain ⟨a,ha,h⟩ := deg.1 T (subset_univ _) (card_pos.mp (by omega))
  by_contra! no
  have st : T.erase a ⊆ T.filter (G a) := by
    intro b hb
    obtain ⟨ne,m⟩ := mem_erase.mp hb
    exact mem_filter.mpr ⟨m,no a ha b m ne⟩
  have := card_le_card st
  rw [card_erase_of_mem ha] at this
  omega

theorem small_cover (sym : ∀ x y, G x y → G y x) (loop : ∀ x, ¬ G x x)
    (deg : DegeneracyTwo G univ) (size : Fintype.card W ≤ 4) : Fits G (adj 3) := by
  by_cases full : Fintype.card W = 4
  · obtain ⟨a,_,b,_,ne,ab⟩ := missing deg univ (by simpa)
    apply book_cover loop {a,b} (by rw [card_pair ne.symm]; decide)
      (by rw [card_sdiff (subset_univ _),card_pair ne.symm,card_univ,full])
    intro i hi j hj
    simp only [mem_insert,mem_singleton] at hi hj
    rcases hi with rfl|rfl <;> rcases hj with rfl|rfl
    · exact loop _
    · exact ab
    · exact mt (sym _ _) ab
    exact loop _
  have ne := deg.2.choose_spec.2.1
  obtain ⟨x,_⟩ := ne
  apply book_cover loop {x} (by simp) (by rw [card_sdiff (subset_univ _),card_singleton,card_univ];omega)
  simp [loop]

omit [DecidableRel G] [DecidableEq W] in
private lemma labels (size : Fintype.card W = 5) (x a b c d : W)
    (dist : [x,a,b,c,d].Nodup) :
    ∃ e : Fin 5 ≃ W, e 0 = x ∧ e 1 = a ∧ e 2 = b ∧ e 3 = c ∧ e 4 = d := by
  let f : Fin 5 → W := ![x,a,b,c,d]
  have inj : Function.Injective f := by
    simp at dist
    obtain ⟨⟨xa,xb,xc,xd⟩,⟨ab,ac,ad⟩,⟨bc,bd⟩,cd⟩ := dist
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [f,xa,xb,xc,xd,ab,ac,ad,bc,bd,cd,Ne.symm xa,Ne.symm xb,Ne.symm xc,
        Ne.symm xd,Ne.symm ab,Ne.symm ac,Ne.symm ad,Ne.symm bc,Ne.symm bd,Ne.symm cd]
  exact ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨inj,by simp [size]⟩),rfl,rfl,rfl,rfl,rfl⟩

omit [DecidableRel G] [DecidableEq W] in
private lemma gem_cover (size : Fintype.card W = 5) (sym : ∀ x y, G x y → G y x)
    (loop : ∀ x, ¬ G x x) (x a b c : W) (dist : [x,a,b,c].Nodup)
    (ab : ¬ G a b) (xa : ¬ G x a) (xc : ¬ G x c) : Fits G (Gem.square 5) := by
  classical
  have h := exists_of_ssubset (show ({x,a,b,c} : Finset W) ⊂ univ from
    Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ _,fun eq => by
      have u := card_insert_le x ({a,b,c} : Finset W)
      have v := card_insert_le a ({b,c} : Finset W)
      have w := card_insert_le b ({c} : Finset W)
      rw [eq,card_univ,size] at u
      rw [card_singleton] at w
      omega⟩)
  obtain ⟨d,_,hd⟩ := h
  simp at hd dist
  obtain ⟨e,ea,ec,ed,eb,ex⟩ := labels size a c d b x (by
    obtain ⟨⟨xa,xb,xc⟩,⟨ab',ac⟩,bc⟩ := dist
    obtain ⟨dx,da,db,dc⟩ := hd
    simp [ac,Ne.symm da,ab',Ne.symm xa,Ne.symm dc,Ne.symm bc,Ne.symm xc,db,dx,Ne.symm xb])
  refine ⟨e.symm,e.symm.injective,?_⟩
  suffices ∀ i j : Fin 5, G (e i) (e j) → Gem.square 5 i j from
    fun i j ij => this _ _ (by simpa using ij)
  intro i j ij
  have ne : i ≠ j := fun t => loop _ (t ▸ ij)
  have rule : ∀ i j : Fin 5, i ≠ j → Gem.square 5 i j ∨
      (i=0 ∧ j=3) ∨ (i=0 ∧ j=4) ∨ (i=1 ∧ j=4) ∨
      (j=0 ∧ i=3) ∨ (j=0 ∧ i=4) ∨ (j=1 ∧ i=4) := by unfold Gem.square; decide
  rcases rule i j ne with h|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact h
  all_goals simp only [ea,ec,eb,ex] at ij
  all_goals first | exact (ab ij).elim | exact (xa ij).elim | exact (xc ij).elim |
    exact (ab (sym _ _ ij)).elim | exact (xa (sym _ _ ij)).elim | exact (xc (sym _ _ ij)).elim


theorem completion (sym : ∀ x y, G x y → G y x) (loop : ∀ x, ¬ G x x)
    (deg : DegeneracyTwo G univ) (size : Fintype.card W ≤ 5) :
    Iso G subdiv ∨ Fits G (adj 3) ∨ Fits G (Gem.square 5) := by
  rcases size.lt_or_eq with sm|size
  · exact .inr (.inl (small_cover sym loop deg (by omega)))
  obtain ⟨x,_,low⟩ := deg.1 univ Subset.rfl (card_pos.mp (by simp [size]))
  let T := univ.erase x
  have nt : T.card = 4 := by simp [T,size]
  have step (a b) (ha : a ∈ T) (hb : b ∈ T) (ne : b ≠ a)
      (ab : ¬ G a b) (xa : ¬ G x a) : Fits G (adj 3) ∨ Fits G (Gem.square 5) := by
    have ax := (mem_erase.mp ha).1
    have bx := (mem_erase.mp hb).1
    by_cases xb : G x b
    · have more : ∃ c ∈ T.erase a, ¬ G x c := by
        by_contra! all
        have sub : T.erase a ⊆ univ.filter (G x) :=
          fun c hc => mem_filter.mpr ⟨mem_univ _,all c hc⟩
        have h := card_le_card sub
        rw [card_erase_of_mem ha,nt] at h
        omega
      obtain ⟨c,hc,xc⟩ := more
      obtain ⟨ca,ct⟩ := mem_erase.mp hc
      have cx := (mem_erase.mp ct).1
      have cb : c ≠ b := fun e => xc (e.symm ▸ xb)
      exact .inr (gem_cover size sym loop x a b c (by
        simp [ax.symm,bx.symm,cx.symm,ne.symm,ca.symm,cb.symm]) ab xa xc)
    have card : ({x,a,b} : Finset W).card = 3 := by
      rw [card_insert_of_not_mem (by simp [ax.symm,bx.symm]),card_pair ne.symm]
    left
    apply book_cover loop {x,a,b} card.le (by rw [card_sdiff (subset_univ _),card_univ,size,card])
    intro i hi j hj
    simp only [mem_insert,mem_singleton] at hi hj
    rcases hi with rfl|rfl|rfl <;> rcases hj with rfl|rfl|rfl <;>
      first | exact loop _ | exact ab | exact xa | exact xb | exact mt (sym _ _) ab |
        exact mt (sym _ _) xa | exact mt (sym _ _) xb
  by_cases covers : Fits G (adj 3) ∨ Fits G (Gem.square 5)
  · exact .inr covers
  have must (a b) (ha : a ∈ T) (hb : b ∈ T) (ne : b ≠ a) (ab : ¬ G a b) : G x a :=
    Classical.byContradiction fun xa => covers (step _ _ ha hb ne ab xa)
  obtain ⟨a,ha,b,hb,ba,ab⟩ := missing deg T nt
  have xa := must a b ha hb ba ab
  have xb := must b a hb ha ba.symm (mt (sym _ _) ab)
  have eq : ({a,b} : Finset W) = univ.filter (G x) :=
    eq_of_subset_of_card_le (insert_subset (mem_filter.mpr ⟨mem_univ _,xa⟩)
      (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ _,xb⟩))) (by rw [card_pair ba.symm]; exact low)
  have count : ((T.erase a).erase b).card = 2 := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨ba,hb⟩),card_erase_of_mem ha,nt]
  obtain ⟨c,d,cd,rest⟩ := card_eq_two.mp count
  have get (z) (hz : z ∈ ({c,d} : Finset W)) :
      z ≠ a ∧ z ≠ b ∧ z ∈ T ∧ ¬ G x z ∧ ∀ y ∈ T, y ≠ z → G z y := by
    rw [← rest] at hz
    obtain ⟨zb,h⟩ := mem_erase.mp hz
    obtain ⟨za,zt⟩ := mem_erase.mp h
    have no : ¬ G x z := by
      intro e
      have m : z ∈ ({a,b} : Finset W) := eq.symm ▸ mem_filter.mpr ⟨mem_univ _,e⟩
      simp [za,zb] at m
    exact ⟨za,zb,zt,no,fun y hy ne => Classical.byContradiction fun bad =>
      no (must _ _ zt hy ne bad)⟩
  obtain ⟨ca,cb,ct,xc,cg⟩ := get c (by simp)
  obtain ⟨da,db,dt,xd,dg⟩ := get d (by simp)
  have ax := (mem_erase.mp ha).1
  have bx := (mem_erase.mp hb).1
  have cx := (mem_erase.mp ct).1
  have dx := (mem_erase.mp dt).1
  obtain ⟨e,h0,h1,h2,h3,h4⟩ := labels size x a b c d
    (by simp [ax.symm,bx.symm,cx.symm,dx.symm,ba.symm,ca.symm,da.symm,cb.symm,db.symm,cd])
  left
  refine ⟨e,fun i j => ?_⟩
  have gca := cg a ha ca.symm
  have gcb := cg b hb cb.symm
  have gcd := cg d dt cd.symm
  have gda := dg a ha da.symm
  have gdb := dg b hb db.symm
  fin_cases i <;> fin_cases j <;>
    simp [subdiv,h0,h1,h2,h3,h4,loop,xa,xb,xc,xd,ab,sym _ _ xa,sym _ _ xb,
      mt (sym _ _) xc,mt (sym _ _) xd,mt (sym _ _) ab,gca,gcb,gcd,gda,gdb,
      sym _ _ gca,sym _ _ gcb,sym _ _ gcd,sym _ _ gda,sym _ _ gdb]

end Rainbow.Cone
