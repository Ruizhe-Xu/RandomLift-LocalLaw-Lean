import RandomLift.Geometry
import RandomLift.Full.Donors

/-!
# Invariance of the traced collar

Only the induced graph on the old collar is recorded. Uniqueness of the
lift of a prescribed step prevents any new path of length at most r from
leaving the collar. We also count the available donor edges for each type.
-/

noncomputable section
open Finset SimpleGraph
namespace RandomLift.Sampling

variable {V X : Type*} [LinearOrder V] {H : SimpleGraph V} [DecidableRel H.Adj]
    {N r : ℕ} {ω τ : Lift H N} {T S : Set (V × Fin N)}

/-- Equality of all internal edges in two completions. -/
def Internal (ω τ : Lift H N) (T : Set (V × Fin N)) : Prop :=
  ∀ x ∈ T, ∀ y ∈ T, (liftGraph ω).Adj x y ↔ (liftGraph τ).Adj x y

theorem Internal.symm (h : Internal ω τ T) : Internal τ ω T :=
  fun x hx y hy => (h x hx y hy).symm

theorem Internal.induce (h : Internal ω τ T) :
    (liftGraph ω).induce T = (liftGraph τ).induce T := by
  ext x y
  exact h _ x.property _ y.property

/-- A prescribed walk is traced identically if its original vertices
were all inside the retained region. -/
theorem Internal.trace (h : Internal ω τ T) {i j : V} (p : H.Walk i j) (a : Fin N)
    (hs : ∀ x ∈ (liftWalk ω p a).2.support, x ∈ T) :
    (liftWalk τ p a).2.support = (liftWalk ω p a).2.support := by
  induction p generalizing a with
  | nil => rfl
  | @cons i j k hij p ih =>
    simp only [liftWalk,Walk.support_cons] at hs ⊢
    have hi := hs (i,a) (by simp)
    have hj := hs (j,edgePerm ω i j a) (by simp)
    have he : edgePerm τ i j a = edgePerm ω i j a := ((h _ hi _ hj).mp ⟨hij,rfl⟩).2
    rw [he,ih _ (fun x hx => hs x (by simp [hx]))]

private theorem next_ball {G : SimpleGraph X} {x y : X} {n : ℕ} :
    y ∈ ball G x (n+1) ↔ ∃ z ∈ ball G x n, z = y ∨ G.Adj z y := by
  constructor
  · intro hy
    obtain ⟨p,hp⟩ := mem_ball_iff_walk.mp (ball_symm hy)
    cases p with
    | nil => exact ⟨_,center_mem_ball _ _ _,Or.inl rfl⟩
    | @cons y z x hyz p =>
      exact ⟨z,ball_symm (mem_ball_iff_walk.mpr ⟨p,by simpa using hp⟩),Or.inr hyz.symm⟩
  · rintro ⟨z,hz,he⟩
    exact ball_trans hz (adjacent_mem_ball he)

/-- All balls whose old vertices were retained are unchanged. -/
theorem Internal.ball_eq (h : Internal ω τ T) (x : V × Fin N)
    (hs : ball (liftGraph ω) x r ⊆ T) :
    ball (liftGraph τ) x r = ball (liftGraph ω) x r := by
  induction r with
  | zero =>
    ext y
    simp only [mem_ball_iff_walk]
    constructor
    · rintro ⟨p,hp⟩
      have he := Walk.eq_of_length_eq_zero (Nat.eq_zero_of_le_zero hp)
      subst y
      exact ⟨.nil,by simp⟩
    · rintro ⟨p,hp⟩
      have he := Walk.eq_of_length_eq_zero (Nat.eq_zero_of_le_zero hp)
      subst y
      exact ⟨.nil,by simp⟩
  | succ n ih =>
    have hsub := (ball_mono (liftGraph ω) x (Nat.le_succ n)).trans hs
    ext y
    rw [next_ball,next_ball,ih hsub]
    constructor
    · rintro ⟨z,hz,hzy⟩
      refine ⟨z,hz,?_⟩
      rcases hzy with he|he
      · exact Or.inl he
      let y' := (y.1,edgePerm ω z.1 y.1 z.2)
      have hold : (liftGraph ω).Adj z y' := ⟨he.1,rfl⟩
      have hy' := hs (next_ball.mpr ⟨z,hz,Or.inr hold⟩)
      have hnew := (h z (hsub hz) y' hy').mp hold
      have heq : y' = y := Prod.ext rfl (hnew.2.symm.trans he.2)
      exact Or.inr (heq ▸ hold)
    · rintro ⟨z,hz,hzy⟩
      refine ⟨z,hz,hzy.imp_right ?_⟩
      exact (h z (hsub hz) y (hs (next_ball.mpr ⟨z,hz,hzy⟩))).mp

/-- r-neighborhood of a traced set. -/
def collarSet (ω : Lift H N) (S : Set (V × Fin N)) (r : ℕ) : Set (V × Fin N) :=
  {y | ∃ x ∈ S, y ∈ ball (liftGraph ω) x r}

theorem Internal.collar_eq (h : Internal ω τ (collarSet ω S r)) :
    collarSet τ S r = collarSet ω S r := by
  ext y
  exact exists_congr fun x => and_congr_right fun hx => by
    rw [h.ball_eq x (fun _ hy => ⟨x,hx,hy⟩)]

/-- An outgoing slot is characterized by its tail and target base type. -/
def outgoing (ω : Lift H N) (T : Set (V × Fin N)) : Set ((V × Fin N) × V) :=
  {p | p.1 ∈ T ∧ H.Adj p.1.1 p.2 ∧ (p.2,edgePerm ω p.1.1 p.2 p.1.2) ∉ T}

theorem Internal.outgoing_subset (h : Internal ω τ T) : outgoing ω T ⊆ outgoing τ T := by
  rintro ⟨⟨i,a⟩,j⟩ ⟨hx,hij,hout⟩
  refine ⟨hx,hij,fun hy => hout ?_⟩
  have he : edgePerm ω i j a = edgePerm τ i j a := ((h _ hx _ hy).mpr ⟨hij,rfl⟩).2
  change (j,edgePerm ω i j a) ∈ T
  rw [he]
  exact hy

theorem Internal.outgoing_eq (h : Internal ω τ T) : outgoing ω T = outgoing τ T :=
  Set.Subset.antisymm h.outgoing_subset h.symm.outgoing_subset

/-- S.collar, traced set and all stubs are invariant even when the
prescribed code fails to be a shortest path in the new lift. -/
theorem protocol {i j : V} (p : H.Walk i j) (a : Fin N)
    (hS : S = {x | x ∈ (liftWalk ω p a).2.support})
    (h : Internal ω τ (collarSet ω S r)) :
    S = {x | x ∈ (liftWalk τ p a).2.support} ∧
    collarSet τ S r = collarSet ω S r ∧
    (liftGraph ω).induce (collarSet ω S r) = (liftGraph τ).induce (collarSet ω S r) ∧
    outgoing τ (collarSet τ S r) = outgoing ω (collarSet ω S r) := by
  have hs : ∀ x ∈ (liftWalk ω p a).2.support, x ∈ collarSet ω S r :=
    fun x hx => ⟨x,by rw [hS]; exact hx,center_mem_ball _ _ _⟩
  exact ⟨by rw [h.trace p a hs]; exact hS,h.collar_eq,h.induce,
    by rw [h.collar_eq,h.outgoing_eq]⟩


/-- Exclude a matching edge whenever either endpoint meets the collar. -/
def pool (ω : Lift H N) (i j : V) (F : Finset (V × Fin N)) : Finset (Fin N) :=
  ((univ.filter (fun a => (i,a) ∈ F)) ∪
    (univ.filter (fun a => (j,edgePerm ω i j a) ∈ F)))ᶜ

@[simp] theorem mem_pool {i j : V} {F : Finset (V × Fin N)} {a : Fin N} :
    a ∈ pool ω i j F ↔ (i,a) ∉ F ∧ (j,edgePerm ω i j a) ∉ F := by
  simp [pool]

/-- An occupied edge can be charged to one of its endpoints in F. -/
theorem pool_bounds (ω : Lift H N) {i j : V} (hij : H.Adj i j) (F : Finset (V × Fin N)) :
    N - F.card ≤ (pool ω i j F).card ∧ (pool ω i j F).card ≤ N := by
  let L := fun a : Fin N => (i,a)
  let R := fun a : Fin N => (j,edgePerm ω i j a)
  let f := fun a => if L a ∈ F then L a else R a
  have hf : Function.Injective f := by
    intro a b he
    unfold f at he
    split_ifs at he
    · exact (Prod.mk.inj he).2
    · exact False.elim (hij.ne (Prod.mk.inj he).1)
    · exact False.elim (hij.ne (Prod.mk.inj he.symm).1)
    · exact (edgePerm ω i j).injective (Prod.mk.inj he).2
  have hc : (pool ω i j F)ᶜ.card ≤ F.card := by
    apply card_le_card_of_injOn f _ hf.injOn
    intro a ha
    have h := mem_compl.mp ha
    unfold f
    split_ifs with hl
    · exact hl
    · by_contra hr
      exact h (mem_pool.mpr ⟨hl,hr⟩)
  rw [card_compl,Fintype.card_fin] at hc
  exact ⟨by omega,by simpa using card_le_univ (pool ω i j F)⟩

private theorem internal_edges {i j : V} (hij : H.Adj i j) (F : Finset (V × Fin N))
    (h : Internal ω τ ↑F) :
    (univ.filter (fun a => (i,a) ∈ F)) ∩
       (univ.filter (fun a => (j,edgePerm ω i j a) ∈ F)) ⊆
    (univ.filter (fun a => (i,a) ∈ F)) ∩
       (univ.filter (fun a => (j,edgePerm τ i j a) ∈ F)) := by
  intro a ha
  simp only [mem_inter,mem_filter,mem_univ,true_and] at ha ⊢
  have he : edgePerm τ i j a = edgePerm ω i j a := ((h _ ha.1 _ ha.2).mp ⟨hij,rfl⟩).2
  exact ⟨ha.1,by rw [he]; exact ha.2⟩

/-- Pool size is an interior invariant. The identity of the available
edges is allowed to change. -/
theorem Internal.pool_card {i j : V} (hij : H.Adj i j) (F : Finset (V × Fin N))
    (h : Internal ω τ ↑F) : (pool ω i j F).card = (pool τ i j F).card := by
  let L := univ.filter (fun a => (i,a) ∈ F)
  let R := fun γ : Lift H N => univ.filter (fun a => (j,edgePerm γ i j a) ∈ F)
  have he : L ∩ R ω = L ∩ R τ :=
    Subset.antisymm (internal_edges hij F h) (internal_edges hij F h.symm)
  have hr : (R ω).card = (R τ).card := by
    apply card_equiv ((edgePerm ω i j).trans (edgePerm τ i j).symm)
    intro a
    simp [R]
  have hc := card_union_add_card_inter L (R ω)
  rw [he,hr] at hc
  have hu : (L ∪ R ω).card = (L ∪ R τ).card :=
    Nat.add_right_cancel (hc.trans (card_union_add_card_inter L (R τ)).symm)
  unfold pool
  rw [card_compl,card_compl,hu]

end RandomLift.Sampling

