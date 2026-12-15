import RandomLift.Full.RemoteCut
import RandomLift.Full.AmbientRealm
import RandomLift.Walk

/-!
# Removing a single remote edge

For a close pair the union of the two balls is connected. When some
vertex exterior to this union belongs to a cycle, deleting an incident
non-bridge leaves a tree. Both endpoints are at least the given radius
away from each centre.
-/

noncomputable section
open SimpleGraph Finset
open scoped Classical
namespace RandomLift.Local
variable {V : Type} [LinearOrder V] [Fintype V] {H : SimpleGraph V} [DecidableRel H.Adj]
    {N : ℕ} {τ : Lift H N} {k : ℕ} {x y : Site V N}
    {G : SimpleGraph (Site V N)}

omit [Fintype V] in
private theorem patch_walk {a b : Site V N} (p : (liftGraph τ).Walk a b)
    (h : ∀ i ∈ p.support, i ∈ patch τ k x y) :
    (restricted τ k x y).Reachable a b := by
  induction p with
  | nil => exact Reachable.rfl
  | @cons i j t e p ih =>
    exact (show (restricted τ k x y).Adj i j from
      ⟨h _ (by simp),h _ (by simp),e⟩).reachable.trans (ih (fun u hu => h u (by simp [hu])))

omit [Fintype V] in
theorem patch_connected (hn : y ∈ ball (liftGraph τ) x (2*k+1))
    (a : Site V N) (ha : a ∈ patch τ k x y) : (restricted τ k x y).Reachable x a := by
  rcases ha with h | h
  · obtain ⟨p,hp⟩ := mem_ball_iff_walk.mp h
    exact patch_walk p fun u hu =>
      Or.inl (mem_ball_iff_walk.mpr ⟨p.takeUntil _ hu, (p.length_takeUntil_le hu).trans hp⟩)
  obtain ⟨p,hp⟩ := mem_ball_iff_walk.mp hn
  obtain ⟨q,hq⟩ := mem_ball_iff_walk.mp h
  exact (patch_walk p (k := k) (x := x) (y := y)
    (fun _ hu => WalkSeries.support_short p (by omega) hu)).trans
    (patch_walk q fun u hu =>
      Or.inr (mem_ball_iff_walk.mpr ⟨q.takeUntil _ hu, (q.length_takeUntil_le hu).trans hq⟩))

private theorem avoid_edge {X : Type*} {G : SimpleGraph X} {u v : X}
    (e : G.Adj u v) (h : ¬ G.IsBridge s(u,v)) {a b} (hr : G.Reachable a b) :
    (G.deleteEdges {s(u,v)}).Reachable a b := by
  have h₀ : (G.deleteEdges {s(u,v)}).Reachable u v :=
    Classical.byContradiction fun hn => h (isBridge_iff.mpr ⟨e,hn⟩)
  obtain ⟨p⟩ := hr
  induction p with
  | nil => exact Reachable.rfl
  | @cons i j t e' p ih =>
    apply Reachable.trans _ ih
    by_cases he : s(i,j) = s(u,v)
    · rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact h₀
      · exact h₀.symm
    exact (show (G.deleteEdges {s(u,v)}).Adj i j from
      deleteEdges_adj.mpr ⟨e',fun h' => he (Set.mem_singleton_iff.mp h')⟩).reachable

omit [Fintype V] in
private theorem remote_distance {u v i a : Site V N} (h : G ≤ liftGraph τ)
    (hu : u ∉ ball (liftGraph τ) a k) (e : G.Adj u v) (hi : i ∈ ({u,v} : Finset _))
    (hr : G.Reachable a i) : k ≤ G.dist a i := by
  by_contra! hd
  apply hu
  have hb : i ∈ ball (liftGraph τ) a (G.dist a i) := by
    obtain ⟨p,hp⟩ := hr.exists_walk_length_eq_dist
    exact mem_ball_iff_walk.mpr ⟨p.mapLe h,by simpa using hp.le⟩
  have hn : u ∈ ball (liftGraph τ) i 1 := by
    simp only [mem_insert,mem_singleton] at hi
    rcases hi with rfl | rfl
    · exact center_mem_ball ..
    · exact mem_ball_iff_walk.mpr ⟨.cons (h e.symm) .nil,le_rfl⟩
  exact ball_mono _ _ (by omega) (ball_trans hb hn)


theorem remote_window (hn : y ∈ ball (liftGraph τ) x (2*k+1))
    {K : Set (Site V N)}
    (hU : AtMostOneCycle (restrict τ K))
    (hcon : ∀ a ∈ K, ∀ b ∈ K, (restrict τ K).Reachable a b)
    (hd : ∀ i j, (restrict τ K).dist i j ≤ 24*k)
    (hsub : patch τ k x y ⊆ K)
    (g : Realm τ (restrict τ K) (24*k)) :
    ∃ T : SimpleGraph (Site V N), ∃ S : Finset (Site V N), S.card ≤ 2 ∧
      Realm τ T (24*k) ∧ Remote (restrict τ K) T x y S k ∧
      Nonempty (Trim T (restricted τ k x y) (patch τ k x y)) := by
  let G := restrict τ K
  let W := patch τ k x y
  have inner (i j) : (restricted τ k x y).Adj i j ↔ i ∈ W ∧ j ∈ W ∧ G.Adj i j :=
    ⟨fun h => ⟨h.1,h.2.1,hsub h.1,hsub h.2.1,h.2.2⟩,
      fun h => ⟨h.1,h.2.1,h.2.2.2.2⟩⟩
  have hx : x ∈ W := left_mem_pairBall ..
  have touch (i j) (h : G.Adj i j) : G.Reachable i x := hcon i h.1 x (hsub hx)
  have conn (a) (ha : a ∈ W) (b) (hb : b ∈ W) : (restricted τ k x y).Reachable a b :=
    (patch_connected hn a ha).symm.trans (patch_connected hn b hb)
  by_cases bridges : ∀ i j, i ∉ W → G.Adj i j → G.IsBridge s(i,j)
  · exact ⟨G,∅,by simp,g,⟨le_rfl,by simp [G],by simp,by simp⟩,
      Trim.nonempty inner (fun i j h => ⟨x,hx,touch i j h⟩)
        (fun a ha b hb _ => conn a ha b hb) bridges⟩
  push_neg at bridges
  obtain ⟨u,v,hu,e,he⟩ := bridges
  let T := G.deleteEdges {s(u,v)}
  have ha : T.IsAcyclic := Classical.byContradiction fun h =>
    he (skipped_bridge hU e le_rfl h)
  have hT : T ≤ G := deleteEdges_le _
  refine ⟨T,{u,v},?_,⟨hT.trans g.sub,dist_delete_le hd u v,Or.inl ha⟩,
    ⟨hT,?_,?_,?_⟩,?_⟩
  · exact (card_insert_le ..).trans (by simp)
  · intro i j h ht
    have heq : s(i,j) = s(u,v) := Classical.byContradiction fun hn =>
      ht (deleteEdges_adj.mpr ⟨h,fun hh => hn (Set.mem_singleton_iff.mp hh)⟩)
    rcases Sym2.eq_iff.mp heq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp
  · intro i hi hr
    exact remote_distance g.sub (fun h => hu (Or.inl h)) e hi hr
  · intro i hi hr
    rw [dist_comm]
    exact remote_distance g.sub (fun h => hu (Or.inr h)) e hi hr.symm
  · apply Trim.nonempty _ (fun i j h => ⟨x,hx,avoid_edge e he (touch i j (hT h))⟩)
      (fun a ha b hb _ => conn a ha b hb)
      (fun i j _ h => isAcyclic_iff_forall_adj_isBridge.mp ha h)
    intro i j
    rw [inner]
    refine ⟨fun h => ⟨h.1,h.2.1,deleteEdges_adj.mpr ⟨h.2.2,?_⟩⟩,
      fun h => ⟨h.1,h.2.1,hT h.2.2⟩⟩
    intro hij
    rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp hij) with h' | h'
    · exact hu (h'.1 ▸ h.1)
    · exact hu (h'.2 ▸ h.2.1)


open Sampling Sampling.Core
variable {T : SimpleGraph (Site V N)} [DecidableRel T.Adj]
    {ω : Lift H N} {m : Physical H} {z : ℂ}
    {R ℓ i : ℕ} {S : Set (Site V N)} {γ c L M C K B β ε : ℝ}

/-- The comparison holds at arbitrary marked vertices of a connected
collar, including its outer layer. -/
theorem near_comparison [NeZero N] (ha : Ambient τ k ℓ S) (hi : i ≤ ℓ+1)
    (hT : ∀ u v, T.Adj u v ↔ u ∈ collarSet τ S i ∧
      v ∈ collarSet τ S i ∧ (liftGraph τ).Adj u v)
    (hx : x ∈ collarSet τ S i) (hy : y ∈ collarSet τ S i)
    (hn : y ∈ ball (liftGraph τ) x (2*k+1))
    (hz : 0 < z.im) (reg : Constants m z c L M C β K) (hβ : 0 < β)
    (hB : 0 ≤ B) (hq : ∀ i j, H.Adj i j → ‖Qedge ω z i j‖ ≤ B)
    (had : ∀ i j, H.Adj i j → Qedge ω z i j ≠ 0)
    (hs : perturbation ω m z (24*k) * (pathLength (24*k) * pathCut C K * (pathMass L M K/4)) ≤ 1/2)
    (cost : ∀ n : ℕ, n ≤ 2 → 2 * (residue ω z * pathTotal (24*k) L M K) +
      remoteCost n H.maxDegree k B L K β ≤ ε) :
    IsUnit (frozen T (Qedge ω z) z) ∧
    ‖localEntry τ k x y z (Qedge ω z) - (frozen T (Qedge ω z) z)⁻¹ x y‖ ≤ ε := by
  obtain ⟨U,g,⟨chart⟩,hb,hone,hcon,hd⟩ := ha.realm hi hT
  have hsub : patch τ k x y ⊆ U :=
    Set.union_subset (hb x (collar_mono hi hx)) (hb y (collar_mono hi hy))
  have hg : Realm τ (restrict τ U) (24*k) :=
    ⟨g.sub,fun i j => (hd i j).trans (by omega),g.cycles⟩
  obtain ⟨W,F,hF,t,a,⟨window⟩⟩ := remote_window hn hone hcon hd hsub hg
  obtain ⟨hu,hc⟩ := chart.compare hg hx hy hz reg had hs
  obtain ⟨hw,he⟩ := window.compare t (left_mem_pairBall ..) (right_mem_pairBall ..) hz reg had hs
  have hremote := a.compare hg t hz reg hβ hB hq hs
  refine ⟨hu,le_trans ?_ (cost F.card hF)⟩
  rw [← frozen_local τ k x y hz (Qedge ω z) (fun _ _ h => Qedge_of_nonedge ω z h) hw,
    two_mul,add_right_comm]
  rw [norm_sub_rev] at he hremote
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    (add_le_add ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add he hremote)) hc)


private theorem far_cost (d k : ℕ) (hL : 1 ≤ L) (hβ : 0 < β) (hb : β < 1) (hK : 0 ≤ K)
    (hB : 0 ≤ B) :
    2 * propagation L K β * β^(2*k) + 2 * propagation L K β * β^(2*k) ≤
      remoteCost 2 d k B L K β := by
  have h : 1 ≤ L/β := (one_le_div hβ).mpr (hb.le.trans hL)
  have grow (u : ℝ) (hu : 1 ≤ u) : 1 ≤ growth u K β :=
    hu.trans (le_add_of_nonneg_right (by have hp : 0 ≤ u := zero_le_one.trans hu; positivity))
  have hp : 1 ≤ propagation L K β := grow _ (grow _ h)
  have hn : 0 ≤ propagation L K β := zero_le_one.trans hp
  have hd : 1 ≤ 1 + (d:ℝ) * B := le_add_of_nonneg_right (by positivity)
  unfold remoteCost
  rw [show 2*k=k*2 by omega,pow_mul]
  calc
    _ = 4 * propagation L K β * (β^k)^2 := by ring
    _ ≤ (2 * propagation L K β)^2 * (β^k)^2 :=
      mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (propagation L K β - 1)]) (sq_nonneg _)
    _ ≤ _ := by
      rw [← mul_pow]
      apply le_mul_of_one_le_left (sq_nonneg _)
      exact one_le_mul_of_one_le_of_one_le (by norm_num) hd

/-- If the centres are far apart, each of the two frozen entries already
has decay with twice the radius. No connectedness is required. -/
theorem far_comparison (g : Realm τ T (24*k)) (hR : 3*k+1 ≤ R)
    (ht : τ ∈ barOmega H N R γ) (hn : y ∉ ball (liftGraph τ) x (2*k+1))
    (hz : 0 < z.im) (reg : Constants m z c L M C β K) (hL : 1 ≤ L) (hβ : 0 < β)
    (hB : 0 ≤ B)
    (hs : perturbation ω m z (24*k) * (pathLength (24*k) * pathCut C K * (pathMass L M K/4)) ≤ 1/2)
    (cost : ∀ n : ℕ, n ≤ 2 → 2 * (residue ω z * pathTotal (24*k) L M K) +
      remoteCost n H.maxDegree k B L K β ≤ ε) :
    IsUnit (frozen T (Qedge ω z) z) ∧
    ‖localEntry τ k x y z (Qedge ω z) - (frozen T (Qedge ω z) z)⁻¹ x y‖ ≤ ε := by
  obtain ⟨hd,hc⟩ := global_pairBall hR (barOmega_oneCycle ht) (restricted_adj τ k x y)
  have p : Realm τ (restricted τ k x y) (24*k) :=
    ⟨fun _ _ h => h.2.2,fun i j => (hd i j).trans (by omega),hc⟩
  have far {G : SimpleGraph (Site V N)} (hG : G ≤ liftGraph τ)
      (hr : G.Reachable x y) : 2*k ≤ G.dist x y := by
    by_contra! h
    obtain ⟨a,ha⟩ := hr.exists_walk_length_eq_dist
    exact hn (mem_ball_iff_walk.mpr ⟨a.mapLe hG,by simpa using
      (show a.length ≤ 2*k+1 by omega)⟩)
  obtain ⟨hu,hh⟩ := g.exponential hz reg hβ hs
  obtain ⟨hw,he⟩ := p.exponential hz reg hβ hs
  refine ⟨hu,?_⟩
  rw [← frozen_local τ k x y hz (Qedge ω z) (fun _ _ h => Qedge_of_nonedge ω z h) hw]
  have hr : 0 ≤ residue ω z := max₀_nonneg _ _
  have hM : 0 ≤ pathMass L M K := by
    apply le_max_of_le_left
    unfold pathBound edgeBound
    have := reg.Kn
    have := reg.Ln
    positivity
  have hp : 0 ≤ pathTotal (24*k) L M K := mul_nonneg (starting_pos _).le hM
  exact (norm_sub_le _ _).trans ((add_le_add (he x y (2*k) (far p.sub))
    (hh x y (2*k) (far g.sub))).trans ((far_cost H.maxDegree k hL hβ reg.bl reg.Kn hB).trans
    ((le_add_of_nonneg_left (by positivity)).trans (cost 2 le_rfl))))

end RandomLift.Local
