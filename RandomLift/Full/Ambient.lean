import RandomLift.Full.Core
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph

/-!
# Geometry of enlarged collars

The two cases use radii 10r or 12r for a common ambient ball, and 2r or
4r for each of two separated pieces. Every collar between the core and
the enlarged collar is connected and contains a cycle whenever the
ambient ball does.
-/

noncomputable section
open SimpleGraph
open scoped Classical
namespace RandomLift.Sampling.Core

section Induce
variable {X : Type*} {G : SimpleGraph X} {x y : X} {S T : Set X}

private theorem lift_walk (p : G.Walk x y) (hx : x ∈ S) (hy : y ∈ S)
    (h : ∀ u ∈ p.support, u ∈ S) :
    ∃ q : (G.induce S).Walk ⟨x,hx⟩ ⟨y,hy⟩,
      q.map (SimpleGraph.Embedding.induce S).toHom = p := by
  induction p with
  | nil => exact ⟨.nil,rfl⟩
  | @cons x z y a p ih =>
    have hs : ∀ u ∈ p.support, u ∈ S := fun _ hu => h _ (by simp [hu])
    have hz := hs _ p.start_mem_support
    obtain ⟨q,hq⟩ := ih hz hy hs
    refine ⟨.cons (show (G.induce S).Adj ⟨x,hx⟩ ⟨z,hz⟩ from a) q, ?_⟩
    rw [Walk.map_cons,hq]

theorem cycle_in_induce {p : G.Walk x x} (hc : p.IsCycle)
    (h : ∀ u ∈ p.support, u ∈ S) : ¬ (G.induce S).IsAcyclic := by
  have hx := h x p.start_mem_support
  obtain ⟨q,hq⟩ := lift_walk p hx hx h
  intro ha
  apply ha q
  let f : G.induce S ↪g G := SimpleGraph.Embedding.induce S
  apply (Walk.map_isCycle_iff_of_injective (f := f.toHom) f.injective).mp
  exact hq.symm ▸ hc

theorem cyclic_mono (hs : S ⊆ T) (hc : ¬(G.induce S).IsAcyclic) :
    ¬(G.induce T).IsAcyclic := by
  intro ha
  apply hc
  intro u p hp
  exact ha (p.map (G.induceHomOfLE hs).toHom)
    (hp.map (G.induceHomOfLE hs).injective)

def inside (T S : Set X) : Set T := {v | v.val ∈ S}

def nest (G : SimpleGraph X) (h : S ⊆ T) : G.induce S ↪g (G.induce T).induce (inside T S) where
  toFun x := ⟨⟨x.1,h x.2⟩,x.2⟩
  inj' := fun _ _ he => Subtype.ext (congrArg (fun a : inside T S => a.val.val) he)
  map_rel_iff' := Iff.rfl

theorem inside_connected (hs : S ⊆ T) (hc : (G.induce S).Connected) :
    ((G.induce T).induce (inside T S)).Connected := by
  have : Nonempty (inside T S) := hc.nonempty.map (nest G hs)
  apply Connected.mk
  intro a b
  exact (hc.preconnected ⟨a.1.1,a.2⟩ ⟨b.1.1,b.2⟩).map (nest G hs).toHom

theorem inside_cyclic (hs : S ⊆ T) (hc : ¬(G.induce S).IsAcyclic) :
    ¬((G.induce T).induce (inside T S)).IsAcyclic := by
  intro ha
  apply hc
  intro u p hp
  exact ha (p.map (nest G hs).toHom) (hp.map (nest G hs).injective)

end Induce

variable {V : Type} [LinearOrder V] [Fintype V] {H : SimpleGraph V} [DecidableRel H.Adj]
    {N r ℓ R : ℕ} {x y : V × Fin N} {ω : Lift H N} {c : ℝ}
    {S T : Set (V × Fin N)}

omit [Fintype V] in
theorem sub_collar (ω : Lift H N) (S : Set (V × Fin N)) (i : ℕ) :
    S ⊆ collarSet ω S i := fun a ha => ⟨a,ha,center_mem_ball ..⟩

omit [Fintype V] in
theorem collar_mono {i j : ℕ} (h : i ≤ j) : collarSet ω S i ⊆ collarSet ω S j := by
  rintro _ ⟨a,ha,hu⟩
  exact ⟨a,ha,ball_mono _ _ h hu⟩

omit [Fintype V] in
theorem collar_connected (hs : ((liftGraph ω).induce S).Connected) (i : ℕ) :
    ((liftGraph ω).induce (collarSet ω S i)).Connected := by
  obtain ⟨u,hu⟩ := hs.nonempty
  apply (liftGraph ω).induce_connected_of_patches _ (sub_collar ω S i hu)
  rintro v ⟨w,hw,hv⟩
  have hsub : ball (liftGraph ω) w i ⊆ collarSet ω S i := fun _ h => ⟨w,hw,h⟩
  exact ⟨S ∪ ball (liftGraph ω) w i,Set.union_subset (sub_collar ..) hsub,
    Or.inl hu,Or.inr hv, ((liftGraph ω).induce_union_connected hs
      (induced_ball_connected _ _ _) ⟨w,hw,center_mem_ball ..⟩).preconnected _ _⟩

/-- A connected interior with a containing ball. Every point of its
enlarged collar has its full radius-r neighbourhood inside that ball. -/
structure Ambient (ω : Lift H N) (r ℓ : ℕ) (S : Set (V × Fin N)) : Prop where
  connected : ((liftGraph ω).induce S).Connected
  enclosure : ∃ u s, s ≤ 12*r ∧
    AtMostOneCycle ((liftGraph ω).induce (ball (liftGraph ω) u s)) ∧
    (∀ v ∈ collarSet ω S (ℓ+1), ball (liftGraph ω) v r ⊆ ball (liftGraph ω) u s) ∧
    (((liftGraph ω).induce (ball (liftGraph ω) u s)).IsAcyclic ∨
      ¬((liftGraph ω).induce S).IsAcyclic)

omit [Fintype V] in
private theorem enlarge {k d : ℕ} (hs : S ⊆ ball (liftGraph ω) x k)
    (h : k+(ℓ+1)+r ≤ d) (v : V × Fin N) (hv : v ∈ collarSet ω S (ℓ+1)) :
    ball (liftGraph ω) v r ⊆ ball (liftGraph ω) x d := by
  obtain ⟨a,ha,hav⟩ := hv
  exact fun _ hu => ball_mono _ _ h (ball_trans (ball_trans (hs ha) hav) hu)

theorem ambient_piece {t : V × Fin N} {k : ℕ}
    {p : (liftGraph ω).Walk x y} {q : (liftGraph ω).Walk x t}
    (hp : p.length ≤ k) (hq : Detour (liftGraph ω) x (k+2*r) q)
    (hk : k ≤ 8*r) (hR : 12*r ≤ R) (hω : ω ∈ barOmega H N R c)
    (hℓ : ℓ+1 ≤ r) : Ambient ω r ℓ {v | v ∈ p.support ∨ v ∈ q.support} := by
  let G := liftGraph ω
  have h1 (v) (hv : v ∈ p.support) : v ∈ ball G x k :=
    mem_ball_iff_walk.mpr ⟨p.takeUntil _ hv, (p.length_takeUntil_le hv).trans hp⟩
  have h2 {v} (hv : v ∈ q.support) := hq.contained hv
  have hu (s : ℕ) (hs : s ≤ 12*r) : AtMostOneCycle (G.induce (ball G x s)) :=
    (barOmega_oneCycle hω x).induce_of_subset (ball_mono G x (hs.trans hR))
  constructor
  · exact G.induce_union_connected p.connected_induce_support q.connected_induce_support
      ⟨x,p.start_mem_support,q.start_mem_support⟩
  rcases hq with ⟨ha,hz⟩ | ⟨w,d,hcy,_,_,_,he⟩
  · refine ⟨x,k+2*r,by omega,hu _ (by omega),enlarge (k := k) ?_ (by omega),Or.inl ha⟩
    rintro v (hv | hv)
    · exact h1 _ hv
    · exact mem_ball_iff_walk.mpr ⟨q.takeUntil _ hv,
        (q.length_takeUntil_le hv).trans (by omega)⟩
  · refine ⟨x,k+4*r,by omega,hu _ (by omega),enlarge (k := k+2*r) ?_ (by omega),
      Or.inr (cycle_in_induce hcy ?_)⟩
    · rintro v (hv | hv)
      · exact ball_mono G x (by omega) (h1 _ hv)
      · exact h2 hv
    · intro u hu'
      exact Or.inr (he.symm ▸ (Walk.mem_support_append_iff w d).mpr (Or.inr hu'))

theorem single_piece {t : V × Fin N} {p : (liftGraph ω).Walk x t}
    (hp : Detour (liftGraph ω) x (2*r) p)
    (hR : 12*r ≤ R) (hω : ω ∈ barOmega H N R c) (hℓ : ℓ+1 ≤ r) :
    Ambient ω r ℓ {v | v ∈ p.support} := by
  have h := ambient_piece (p := Walk.nil) (k := 0) (q := p) (Nat.le_refl 0)
    (by simpa using hp) (by omega) hR hω hℓ
  have he : {v | v ∈ (Walk.nil : (liftGraph ω).Walk x x).support ∨ v ∈ p.support} =
      {v | v ∈ p.support} := by
    ext u
    simp only [Set.mem_setOf_eq, Walk.support_nil, List.mem_singleton]
    exact or_iff_right_of_imp (fun e => e.symm ▸ p.start_mem_support)
  rwa [he] at h

/-- Separation includes the boundary endpoints one edge beyond the collar. -/
def Separated (ω : Lift H N) (r ℓ : ℕ) (S T : Set (V × Fin N)) : Prop :=
  ∀ a ∈ collarSet ω S (ℓ+1), ∀ b ∈ collarSet ω T (ℓ+1),
    b ∉ ball (liftGraph ω) a (2*r+1)

def Enclosed (ω : Lift H N) (r ℓ : ℕ) (S : Set (V × Fin N)) : Prop :=
  Ambient ω r ℓ S ∨
    ∃ U W, S = U ∪ W ∧ Ambient ω r ℓ U ∧ Ambient ω r ℓ W ∧ Separated ω r ℓ U W

/-- B.geometry. The near case has a single connected enlarged collar.
The far case has two, separated by more than 2r + 1. -/
theorem Realizes.enclosed (h : Realizes (liftGraph ω) x y r S)
    (hR : 12*r ≤ R) (hω : ω ∈ barOmega H N R c) (hℓ : ℓ+2 ≤ r) : Enclosed ω r ℓ S := by
  unfold Realizes at h
  split at h
  next hn =>
    obtain ⟨t,p,q,hp,hq,rfl⟩ := h
    have hk := hp.le.trans hn.2
    exact Or.inl (ambient_piece hk (by rwa [show 8*r+2*r=10*r by omega]) (le_refl _)
      hR hω (by omega))
  next hf =>
    obtain ⟨t,u,p,q,hp,hq,rfl⟩ := h
    refine Or.inr ⟨_,_,rfl,single_piece hp hR hω (by omega),
      single_piece hq hR hω (by omega),?_⟩
    rintro a ⟨v,hv,hva⟩ b ⟨w,hw,hwb⟩ hab
    have h1 := ball_trans (hp.contained hv) hva
    have h2 := ball_trans (hq.contained hw) hwb
    exact hf (ball_mono _ _ (by omega) (ball_trans (ball_trans h1 hab) (ball_symm h2)))

theorem selected_enclosed (x y : V × Fin N) (hr : 1 ≤ r)
    (hR : 12*r ≤ R) (hω : ω ∈ barOmega H N R c) (hℓ : ℓ+2 ≤ r) :
    Enclosed ω r ℓ ((code x y ℓ (selected ω x y ℓ hr)).traceSet ω) :=
  (selected_spec ω x y ℓ hr).enclosed hR hω hℓ

omit [Fintype V] in
theorem Ambient.enclosed_collar (ha : Ambient ω r ℓ S) {i : ℕ} (hi : i ≤ ℓ+1) :
    let G := liftGraph ω
    let U := collarSet ω S i
    ∃ K, (G.induce K).Connected ∧ AtMostOneCycle (G.induce K) ∧
      (∀ a b : K, (G.induce K).dist a b ≤ 24*r) ∧
      (∀ v ∈ collarSet ω S (ℓ+1), ball G v r ⊆ K) ∧
      U ⊆ K ∧ ((G.induce K).induce (inside K U)).Connected ∧
      ((G.induce K).IsAcyclic ∨ ¬((G.induce K).induce (inside K U)).IsAcyclic) := by
  obtain ⟨u,s,hs,hK,hmargin,hcy⟩ := ha.enclosure
  have hu : collarSet ω S i ⊆ ball (liftGraph ω) u s :=
    fun v hv => hmargin v (collar_mono hi hv) (center_mem_ball ..)
  refine ⟨_,induced_ball_connected _ u s,hK,?_,hmargin,hu,
    inside_connected hu (collar_connected ha.connected i),?_⟩
  · intro a b
    exact ((induced_same_ball (Set.Subset.refl _) a.2 b.2 (u := a) (v := b)).2).trans
      (by omega)
  · exact hcy.imp_right (fun hc => inside_cyclic hu (cyclic_mono (sub_collar ..) hc))

end RandomLift.Sampling.Core
end
