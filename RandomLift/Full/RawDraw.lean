import RandomLift.Full.ArrayCount

/-!
# Raw donor draws and the labeled array law

A label specifies all distinguished slots. Split each legal ordered array
into a label and a vector of the nondistinguished initial sheets. This map
is a bijection onto the product of the two images. In particular labels
do not affect the probability of a test depending only on raw donor draws.
-/

noncomputable section
open Finset
open scoped Classical
namespace RandomLift.Sampling

variable {V K C : Type} [LinearOrder V] {H : SimpleGraph V} [DecidableRel H.Adj]
  {N : ℕ} {ω : Lift H N} {p : Code H N C}
  {J : PosEdge H → Type} {a : K} {r : Groups J → Bool}

abbrev DonorIndex (J : PosEdge H → Type) {K : Type} (a : K) :=
  Groups J × {k : K // k ≠ a}

def raw (a : K) (u : Groups J × K → V × Fin N) : DonorIndex J a → Fin N :=
  fun i => (u (i.1,i.2.val)).2

def labels (a : K) (u : Groups J × K → V × Fin N) : Groups J → V × Fin N :=
  fun i => u (i,a)

private theorem touched {s : Slots J K N} (h : Legal p a r ω s) (e : PosEdge H)
    (j : J e) (k : K) :
    ((e.1.1,s e (j,k)) ∈ p.region ω ∨ (e.1.2,ω e (s e (j,k))) ∈ p.region ω) ↔ k = a := by
  have hl := h.inside ⟨e,j⟩ k
  have hr := h.outside ⟨e,j⟩ k
  cases he : r ⟨e,j⟩ <;>
    simp only [origin,target,firstSite,secondSite,he,Bool.false_eq_true,ite_false,ite_true]
      at hl hr <;> tauto

/-- The distinguished slots from one legal experiment can be joined to
the donors from another. The two classes are disjoint on every edge. -/
theorem merge_legal {s t : Slots J K N} (hs : Legal p a r ω s) (ht : Legal p a r ω t) :
    ∃ u : Slots J K N, Legal p a r ω u ∧
      labels a (origin ω u r) = labels a (origin ω s r) ∧
      raw a (origin ω u r) = raw a (origin ω t r) := by
  let f (e : PosEdge H) (x : J e × K) := if x.2 = a then s e x else t e x
  have hi (e : PosEdge H) : Function.Injective (f e) := by
    rintro ⟨j,k⟩ ⟨l,m⟩ he
    dsimp only [f] at he
    have hx := touched hs e j k
    have hy := touched ht e l m
    split_ifs at he with hk hm hm
    · exact (s e).injective he
    · rw [he] at hx
      exact False.elim (hm (hy.mp (hx.mpr hk)))
    · have hz := touched ht e j k
      rw [he] at hz
      exact False.elim (hk (hz.mp ((touched hs e l m).mpr hm)))
    · exact (t e).injective he
  let u : Slots J K N := fun e => ⟨f e,hi e⟩
  have ho (i : Groups J) (k : K) : origin ω u r (i,k) =
      if k = a then origin ω s r (i,k) else origin ω t r (i,k) := by
    by_cases h : k = a <;> simp [origin,firstSite,secondSite,u,f,h]
  have hw (i : Groups J) (k : K) : target ω u r (i,k) =
      if k = a then target ω s r (i,k) else target ω t r (i,k) := by
    by_cases h : k = a <;> simp [target,firstSite,secondSite,u,f,h]
  refine ⟨u,⟨?_,?_,?_⟩,?_,?_⟩
  · intro i k
    by_cases h : k = a <;> simp [ho,h,hs.inside,ht.inside]
  · intro i k
    by_cases h : k = a <;> simp [hw,h,hs.outside,ht.outside]
  · have he : stub ω u r a = stub ω s r a := by funext i; simp [stub,ho,hw]
    rw [he,hs.allStubs]
  · funext i
    simp [labels,ho]
  · funext i
    simp [raw,ho,i.2.property]

variable [Fintype V] [Fintype K] [∀ e, Fintype (J e)]

private theorem split_injective :
    Set.InjOn (fun u : Groups J × K → V × Fin N => (labels a u,raw a u)) ↑(legalArrays p a r ω) := by
  intro u hu v hv he
  obtain ⟨s,_,rfl⟩ := mem_image.mp hu
  obtain ⟨t,_,rfl⟩ := mem_image.mp hv
  obtain ⟨hl,hr⟩ := Prod.mk.inj he
  funext x
  obtain ⟨i,k⟩ := x
  by_cases hk : k = a
  · subst k
    exact congrFun hl i
  · exact Prod.ext (by cases hi : r i <;> simp [origin,firstSite,secondSite,hi])
      (congrFun hr (i,⟨k,hk⟩))


private theorem split_card [DecidableEq K] {E : Finset (Groups J × K → V × Fin N)}
    {B : Finset (DonorIndex J a → Fin N)}
    (hb : B ⊆ (legalArrays p a r ω).image (raw a))
    (hA : ∀ u ∈ legalArrays p a r ω, u ∈ E ↔ raw a u ∈ B)
    (hs : E ⊆ legalArrays p a r ω) :
    E.card = ((legalArrays p a r ω).image (labels a)).card * B.card := by
  let D := legalArrays p a r ω
  let f := fun u : Groups J × K → V × Fin N => (labels a u,raw a u)
  have he : E.image f = (D.image (labels a)) ×ˢ B := by
    ext z
    constructor
    · intro hz
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hz
      exact mem_product.mpr ⟨mem_image_of_mem _ (hs hu),(hA _ (hs hu)).mp hu⟩
    · intro hz
      obtain ⟨hl,hr⟩ := mem_product.mp hz
      obtain ⟨u,hu,huz⟩ := mem_image.mp hl
      obtain ⟨v,hv,hvz⟩ := mem_image.mp (hb hr)
      obtain ⟨s,hs',rfl⟩ := mem_image.mp hu
      obtain ⟨t,ht',rfl⟩ := mem_image.mp hv
      obtain ⟨w,hw,hw1,hw2⟩ := merge_legal (mem_filter.mp hs').2 (mem_filter.mp ht').2
      have hwd : origin ω w r ∈ D := mem_image.mpr ⟨w,mem_filter.mpr ⟨mem_univ _,hw⟩,rfl⟩
      have hwe := (hA _ hwd).mpr (by rw [hw2,hvz]; exact hr)
      exact mem_image.mpr ⟨_,hwe,Prod.ext (hw1.trans huz) (hw2.trans hvz)⟩
  have hf : Set.InjOn f ↑E := fun _ hu _ hv => split_injective (hs hu) (hs hv)
  rw [← card_image_of_injOn hf,he,card_product]

/-- Forgetting the distinguished labels gives exactly the legal ordered
raw-draw ratio, also when there is more than one legal labeling. -/
theorem raw_ratio [DecidableEq K] {γ : Type} [Fintype γ] [DecidableEq (DonorIndex J a)]
    {E : Finset (Groups J × K → V × Fin N)}
    (t : CollarTests (DonorIndex J a) (Fin N) γ)
    (hD : t.D = (legalArrays p a r ω).image (raw a))
    (hA : ∀ u ∈ legalArrays p a r ω, u ∈ E ↔ raw a u ∈ t.A)
    (hs : E ⊆ legalArrays p a r ω) :
    (t.A.card : ℝ) / t.D.card = (E.card : ℝ) / (legalArrays p a r ω).card := by
  have hsub : t.A ⊆ (legalArrays p a r ω).image (raw a) := hD ▸ t.legal
  have h₁ := split_card hsub hA hs
  let D := legalArrays p a r ω
  have hd : ∀ u ∈ D, u ∈ D ↔ raw a u ∈ t.D := by
    intro u hu
    rw [hD]
    exact ⟨fun _ => mem_image_of_mem _ hu,fun _ => hu⟩
  have h₂ : D.card = (D.image (labels a)).card * t.D.card :=
    split_card (by rw [hD]) hd (Subset.refl _)
  by_cases hm : D.Nonempty
  · have hl : 0 < ((D.image (labels a)).card : ℝ) :=
      by exact_mod_cast card_pos.mpr (hm.image (labels a))
    change _ = (E.card : ℝ) / D.card
    rw [h₁,h₂,Nat.cast_mul,Nat.cast_mul]
    exact (mul_div_mul_left _ _ hl.ne').symm
  · have he : legalArrays p a r ω = ∅ := not_nonempty_iff_eq_empty.mp hm
    simp [hD,he]

end RandomLift.Sampling

