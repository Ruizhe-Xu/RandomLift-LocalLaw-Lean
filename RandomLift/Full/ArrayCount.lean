import RandomLift.Full.LegalSlots

/-!
# Invariance of the number of legal ordered arrays

Construct a sheet bijection separately for every base edge. On edges
touching the collar, the endpoint in the collar is kept fixed. The other
edges are matched using the equality of the pool sizes. Applying these
bijections to every candidate array verifies the exact normalizing
constant for the ordered model, including the labels of the groups.
-/

noncomputable section
open Finset
open scoped Classical
namespace RandomLift.Sampling
variable {V K C : Type} [LinearOrder V] [Fintype V] {H : SimpleGraph V}
  [DecidableRel H.Adj] {N : ℕ} {ω τ : Lift H N} {p : Code H N C}
  {J : PosEdge H → Type} {a : K} {r : Groups J → Bool}

private def fixedAt (T : Set (V × Fin N)) (x y : V × Fin N) :=
  (x ∈ T ↔ y ∈ T) ∧ (x ∈ T → x = y)

private theorem edge_bijection (h : Internal ω τ (p.region ω)) (e : PosEdge H) :
    ∃ ρ : Equiv.Perm (Fin N), ∀ b,
      fixedAt (p.region ω) (e.1.1,b) (e.1.1,ρ b) ∧
      fixedAt (p.region ω) (e.1.2,ω e b) (e.1.2,τ e (ρ b)) := by
  let T := p.region ω
  let L (γ : Lift H N) := pool γ e.1.1 e.1.2 T.toFinset
  have hL (γ : Lift H N) (b : Fin N) :
      b ∈ L γ ↔ (e.1.1,b) ∉ T ∧ (e.1.2,γ e b) ∉ T := by
    simp [L,edgePerm_pos]
  have hc : (L ω).card = (L τ).card := by
    apply Internal.pool_card e.2.1
    simpa [T] using h
  let φ := Fintype.equivOfCardEq (α := ↥(L ω)) (β := ↥(L τ))
    (by rw [Fintype.card_coe,Fintype.card_coe,hc])
  let f := fun b => if hb : b ∈ L ω then (φ ⟨b,hb⟩).val else
      if (e.1.1,b) ∈ T then b else (τ e).symm (ω e b)
  have hint (b c : Fin N) (hb : (e.1.1,b) ∈ T) (hd : (e.1.2,c) ∈ T) :
      ω e b = c ↔ τ e b = c := by
    have he := h _ hb _ hd
    simpa [liftGraph_adj,e.2.1,edgePerm_pos] using he
  have hm (b : Fin N) : fixedAt T (e.1.1,b) (e.1.1,f b) ∧
      fixedAt T (e.1.2,ω e b) (e.1.2,τ e (f b)) := by
    by_cases hb : b ∈ L ω
    · have ht := (hL τ _).mp (φ ⟨b,hb⟩).property
      have ho := (hL ω b).mp hb
      simp [fixedAt,f,hb,ht.1,ht.2,ho.1,ho.2]
    by_cases hl : (e.1.1,b) ∈ T
    · have hf : f b = b := by simp [f,hb,hl]
      rw [hf]
      refine ⟨⟨Iff.rfl,fun _ => rfl⟩,?_,?_⟩
      · constructor
        · intro hR
          rw [(hint _ _ hl hR).mp rfl]
          exact hR
        · intro hR
          rw [(hint _ _ hl hR).mpr rfl]
          exact hR
      · intro hR
        exact Prod.ext rfl ((hint _ _ hl hR).mp rfl).symm
    · have hr : (e.1.2,ω e b) ∈ T := by
        by_contra hn
        exact hb ((hL _ _).mpr ⟨hl,hn⟩)
      have he : τ e (f b) = ω e b := by simp [f,hb,hl]
      have hn : (e.1.1,f b) ∉ T := by
        intro hm
        have hfb := (ω e).injective ((hint _ _ hm hr).mpr he)
        exact hl (hfb ▸ hm)
      simp [fixedAt,he,hl,hn]
  have hi : Function.Injective f := by
    intro b c hbc
    have h1 := hm b
    have h2 := hm c
    rw [hbc] at h1
    by_cases hl : (e.1.1,b) ∈ T
    · exact (Prod.mk.inj ((h1.1.2 hl).trans (h2.1.2 (h2.1.1.mpr (h1.1.1.mp hl))).symm)).2
    by_cases hr : (e.1.2,ω e b) ∈ T
    · exact (ω e).injective (Prod.mk.inj ((h1.2.2 hr).trans
        (h2.2.2 (h2.2.1.mpr (h1.2.1.mp hr))).symm)).2
    have hb := (hL ω b).mpr ⟨hl,hr⟩
    have hc' := (hL ω c).mpr ⟨fun hc => hl (h1.1.1.mpr (h2.1.1.mp hc)),
      fun hc => hr (h1.2.1.mpr (h2.2.1.mp hc))⟩
    have hu : φ ⟨b,hb⟩ = φ ⟨c,hc'⟩ := Subtype.ext (by simpa [f,hb,hc'] using hbc)
    exact congrArg Subtype.val (φ.injective hu)
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hi),hm⟩


variable [Fintype K] [∀ e, Fintype (J e)]

private theorem legal_card_le (p : Code H N C) (a : K) (r : Groups J → Bool)
    (h : Internal ω τ (p.region ω)) :
    (legalArrays p a r ω).card ≤ (legalArrays p a r τ).card := by
  choose ρ hρ using edge_bijection h
  let F : Slots J K N → Slots J K N := fun s e => (s e).trans (ρ e).toEmbedding
  have hf : Function.Injective F := by
    intro s t he
    funext e
    apply Function.Embedding.ext
    intro x
    exact (ρ e).injective (congrArg (fun f : Slots J K N => f e x) he)
  have hfirst (s : Slots J K N) (i : Groups J) (k : K) :
      fixedAt (p.region ω) (origin ω s r (i,k)) (origin τ (F s) r (i,k)) := by
    obtain ⟨e,j⟩ := i
    simp only [origin]
    split
    · exact (hρ e (s e (j,k))).2
    · exact (hρ e (s e (j,k))).1
  have hlast (s : Slots J K N) (i : Groups J) (k : K) :
      fixedAt (p.region ω) (target ω s r (i,k)) (target τ (F s) r (i,k)) := by
    obtain ⟨e,j⟩ := i
    simp only [target]
    split
    · exact (hρ e (s e (j,k))).1
    · exact (hρ e (s e (j,k))).2
  have hleg (s : Slots J K N) (hs : Legal p a r ω s) : Legal p a r τ (F s) := by
    have he : stub ω s r a = stub τ (F s) r a := by
      funext i
      rw [stub,stub,(hfirst s i a).2 ((hs.inside i a).mpr rfl)]
      cases hi : r i <;> simp [target,firstSite,secondSite,hi]
    constructor
    · intro i k
      rw [p.region_eq h,← (hfirst s i k).1]
      exact hs.inside i k
    · intro i k
      rw [p.region_eq h,← (hlast s i k).1]
      exact hs.outside i k
    · rw [← he,hs.allStubs,p.region_eq h,h.outgoing_eq]
  unfold legalArrays
  rw [card_image_of_injective _ (origin_injective ω r),card_image_of_injective _ (origin_injective τ r)]
  exact card_le_card_of_injOn F (fun s hs =>
    mem_filter.mpr ⟨mem_univ _,hleg s (mem_filter.mp hs).2⟩) hf.injOn

theorem legal_card_eq (p : Code H N C) (a : K) (r : Groups J → Bool)
    (h : Internal ω τ (p.region ω)) :
    (legalArrays p a r ω).card = (legalArrays p a r τ).card :=
  le_antisymm (legal_card_le p a r h) (legal_card_le p a r (by rw [p.region_eq h]; exact h.symm))

/-- S.uniform for legal arrays. This gives the cardinality premise of
the normalized ordered-array law without a formula for the label count. -/
theorem legalArrays_card_eq (x y : Green.Arrays (legalArrays p a r))
    (he : Green.arrayErase (legalArrays p a r) (legalSlots p a r) (fun _ => r) x =
      Green.arrayErase (legalArrays p a r) (legalSlots p a r) (fun _ => r) y) :
    (legalArrays p a r x.1).card = (legalArrays p a r y.1).card := by
  have h : erased (legalSlots p a r x) x.1 = erased (legalSlots p a r y) y.1 :=
    congrArg (fun t => t.2.2) he
  have hr : Restores x.1 (legalSlots p a r x) y.1 := by
    apply mem_erased.mp
    rw [h]
    exact mem_erased.mpr (Restores.refl _ _)
  exact legal_card_eq p a r (hr.internal (legalSlots_spec x).1.exterior)

end RandomLift.Sampling

