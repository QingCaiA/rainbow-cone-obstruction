import Rainbow.Bridge

/-! The maximum book is unchanged. Its extra vertex is a leaf until
the specified edge is inserted. -/
namespace Rainbow.Cone.Bridge
open Finset Graph Book Filter

private noncomputable def page {t : ℕ} (i : Fin t) := if i.val < 2 then i.val + 1 else i.val + 3

noncomputable def embed (t : ℕ) (u : Node t) : ℕ :=
  u.elim 3 (fun v => v.elim 4 page)

private lemma page_ok {t : ℕ} (i : Fin t) : page i ≠ 0 ∧ page i ≠ 3 ∧ page i ≠ 4 ∧
    page i < t+3 := by unfold page; split <;> omega

theorem book (t : ℕ) (ht : 2 ≤ t) (on : Bool) :
    Function.Injective (embed t) ∧ (∀ i, embed t i ∈ X t) ∧
      ∀ i j, adj t i j ↔ edge on (embed t i) (embed t j) := by
  have a (i : Fin t) := (page_ok i).1
  have b (i : Fin t) := (page_ok i).2.1
  have c (i : Fin t) := (page_ok i).2.2.1
  have u : Function.Injective (@page t) := by
    intro i j h
    unfold page at h
    split_ifs at h <;> omega
  refine ⟨?_,?_,?_⟩
  · rintro (_|(_|i)) (_|(_|j)) <;> simp [embed,u.eq_iff,b,c,fun i => (b i).symm,
      fun i => (c i).symm]
  · rintro (_|(_|i))
    · exact mem_range.mpr (by simp [embed]; omega)
    · exact mem_range.mpr (by simp [embed]; omega)
    exact mem_range.mpr (page_ok i).2.2.2
  rintro (_|(_|i)) (_|(_|j)) <;>
    simp [adj,arc,l,r,leaf,embed,edge,spine,a,b,c,fun i => (b i).symm,fun i => (c i).symm]

theorem peak (t : ℕ) (ht : 2 ≤ t) (on : Bool) :
    3 ∈ X t ∧ 4 ∈ X t ∧ edge on 3 4 ∧
    ((X t).filter fun z => edge on 3 z ∧ edge on 4 z).card = t ∧
    ∀ x ∈ X t, ∀ y ∈ X t, edge on x y →
      ((X t).filter fun z => edge on x z ∧ edge on y z).card ≤ t := by
  have m : ({0,3,4} : Finset ℕ) ⊆ X t := by
    simp only [X,insert_subset_iff,singleton_subset_iff,mem_range]; omega
  have count : (X t \ {0,3,4}).card = t := by
    rw [card_sdiff m,size,show ({0,3,4} : Finset ℕ).card = 3 by decide]
    omega
  refine ⟨m (by simp),m (by simp),by simp [edge,spine],?_,?_⟩
  · apply Eq.trans _ count
    congr 1
    ext z
    simp only [mem_filter,mem_sdiff,mem_insert,mem_singleton]
    constructor
    · rintro ⟨h,a,b⟩
      refine ⟨h,?_⟩
      unfold edge spine at a b
      omega
    rintro ⟨h,n⟩
    exact ⟨h,.inr (.inr ⟨by omega,by decide,by omega,.inl (.inl rfl)⟩),
      .inr (.inr ⟨by omega,by decide,by omega,.inl (.inr rfl)⟩)⟩
  intro x _ y _ xy
  let C := (X t).filter fun z => edge on x z ∧ edge on y z
  by_cases h : x = 0 ∨ y = 0
  · have sub : C ⊆ {1,2} := by
      intro z hz
      obtain ⟨_,xz,yz⟩ := mem_filter.mp hz
      simp only [mem_insert,mem_singleton]
      rcases h with rfl|rfl
      · rw [attachment] at xz;omega
      rw [attachment] at yz;omega
    exact (card_le_card sub).trans ((show ({1,2} : Finset ℕ).card = 2 by decide).le.trans ht)
  by_cases s : spine x ∧ spine y
  · have sub : C ⊆ X t \ {0,3,4} := by
      intro z hz
      obtain ⟨mz,xz,yz⟩ := mem_filter.mp hz
      refine mem_sdiff.mpr ⟨mz,?_⟩
      simp only [edge,spine,mem_insert,mem_singleton] at xy xz yz s ⊢
      omega
    exact (card_le_card sub).trans count.le
  have sub : C ⊆ {3,4} := by
    intro z hz
    obtain ⟨_,xz,yz⟩ := mem_filter.mp hz
    simp only [edge,spine,mem_insert,mem_singleton] at xy xz yz s ⊢
    omega
  exact (card_le_card sub).trans ((show ({3,4} : Finset ℕ).card = 2 by decide).le.trans ht)

theorem leaf_book (t : ℕ) (ht : 2 ≤ t) : BranchedBook (X t) (edge false) t := by
  obtain ⟨inj,mem,rel⟩ := book t ht false
  let S := univ.image (embed t)
  have eq : S = (X t).erase 0 := by
    apply eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      refine mem_erase.mpr ⟨?_,mem i⟩
      rcases i with _|(_|i)
      · simp [embed]
      · simp [embed]
      exact (page_ok i).1
    unfold S
    rw [card_image_of_injective _ inj,card_univ,card_erase_of_mem (by simp [X]),size]
    simp [Node]
  refine ⟨embed t,inj,mem,rel,?_⟩
  intro T st ss
  obtain ⟨x,hx,no⟩ := exists_of_ssubset ss
  have h : x = 0 := by
    apply Classical.byContradiction
    intro ne
    apply no
    change x ∈ S
    rw [eq]
    exact mem_erase.mpr ⟨ne,st hx⟩
  subst x
  refine ⟨0,hx,no,?_⟩
  intro a _ b _ ha hb
  simp [attachment] at ha hb
  exact ha.trans hb.symm

theorem middle (t : ℕ) (ht : 3 ≤ t) :
    ∃ L : ℕ, 0 < L ∧ ∀ᶠ k : ℕ in atTop, ∃ N : ℕ,
      IsLeast {n | Graph.Universal (X t) (edge false) k n} N ∧
        cubeScale k / L < N ∧ (N:ℝ) ≤ 12289*cubeScale k := by
  obtain ⟨L,pos,hit⟩ := branches_order t (t+3) ht
  exact ⟨L,pos,hit.mono fun _ h =>
    h ℕ _ _ (sym _) (loop _) (size t).le (leaf_book t (by omega))⟩

theorem fixed_gap (t : ℕ) (ht : 3 ≤ t) :
    ∃ C : ℕ, 0 < C ∧ ∀ᶠ k : ℕ in atTop, ∃ A B : ℕ,
      IsLeast {n | Graph.Universal (X t) (edge false) k n} A ∧
      IsLeast {n | Graph.Universal (X t) (edge true) k n} B ∧ k * B^3 < C * A^3 := by
  obtain ⟨L,pos,hit⟩ := middle t ht
  obtain ⟨_,_,lin⟩ := linear t (by omega)
  refine ⟨(2*L)^3,by positivity,?_⟩
  filter_upwards [hit,lin] with k a b
  obtain ⟨A,ma,low,_⟩ := a
  obtain ⟨B,mb,_,up⟩ := b
  refine ⟨A,B,ma,mb,?_⟩
  have p := (div_lt_iff₀ (show 0 < (L:ℝ) by positivity)).mp low
  have c : 0 ≤ cubeScale k := Real.rpow_nonneg (by positivity) _
  have d := pow_lt_pow_left₀ p c (by decide : (3:ℕ) ≠ 0)
  rw [cubeScale_pow,mul_pow] at d
  have e : k^4 < A^3*L^3 := by exact_mod_cast d
  calc
    _ ≤ k * (2*k)^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left up _)
    _ = 8*k^4 := by ring
    _ < 8*(A^3*L^3) := Nat.mul_lt_mul_of_pos_left e (by decide)
    _ = _ := by ring

end Rainbow.Cone.Bridge
