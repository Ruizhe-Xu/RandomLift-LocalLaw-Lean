import RandomLift.Model
import Mathlib.Data.Finset.Preimage
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Geometry of labelled lifts

Reachability is included explicitly, since the natural-number graph distance
in mathlib is zero on disconnected pairs. Cycle tests are always performed
on the induced graph, including all edges between last-layer vertices.
-/

noncomputable section

open Finset SimpleGraph

namespace RandomLift

variable {X : Type*} {G : SimpleGraph X} {x y z : X} {r s : ℕ}

/-- The closed ball in the component of the centre. -/
def ball (G : SimpleGraph X) (x : X) (r : ℕ) : Set X :=
  {y | G.Reachable x y ∧ G.dist x y ≤ r}

def pairBall (G : SimpleGraph X) (x y : X) (r : ℕ) : Set X :=
  ball G x r ∪ ball G y r

/-- Removal of at most one undirected edge makes the graph a forest. -/
def AtMostOneCycle (G : SimpleGraph X) : Prop :=
  ∃ t : Finset (Sym2 X), t.card ≤ 1 ∧ (G.deleteEdges ↑t).IsAcyclic

@[simp] theorem center_mem_ball (G : SimpleGraph X) (x : X) (r : ℕ) :
    x ∈ ball G x r := ⟨Reachable.rfl, by rw [dist_self]; exact Nat.zero_le _⟩

@[simp] theorem left_mem_pairBall (G : SimpleGraph X) (x y : X) (r : ℕ) :
    x ∈ pairBall G x y r := Or.inl (center_mem_ball ..)

@[simp] theorem right_mem_pairBall (G : SimpleGraph X) (x y : X) (r : ℕ) :
    y ∈ pairBall G x y r := Or.inr (center_mem_ball ..)

theorem mem_ball_iff_walk :
    y ∈ ball G x r ↔ ∃ p : G.Walk x y, p.length ≤ r := by
  constructor
  · rintro ⟨hr,hd⟩
    obtain ⟨p,hp⟩ := hr.exists_walk_length_eq_dist
    exact ⟨p, hp.le.trans hd⟩
  · rintro ⟨p,hp⟩
    exact ⟨p.reachable, (G.dist_le p).trans hp⟩

theorem ball_mono (G : SimpleGraph X) (x : X) (hrs : r ≤ s) :
    ball G x r ⊆ ball G x s := fun _ hy => ⟨hy.1, hy.2.trans hrs⟩

theorem ball_symm (h : y ∈ ball G x r) : x ∈ ball G y r :=
  ⟨h.1.symm, by rw [dist_comm]; exact h.2⟩

theorem ball_trans (h : y ∈ ball G x r) (h' : z ∈ ball G y s) : z ∈ ball G x (r+s) := by
  obtain ⟨p,hp⟩ := mem_ball_iff_walk.mp h
  obtain ⟨q,hq⟩ := mem_ball_iff_walk.mp h'
  exact mem_ball_iff_walk.mpr ⟨p.append q, by rw [Walk.length_append]; exact add_le_add hp hq⟩

open scoped Classical in
def badCenters [Fintype X] (G : SimpleGraph X) (r : ℕ) : Finset X :=
  univ.filter fun x => ¬ (G.induce (ball G x r)).IsAcyclic

@[simp] theorem mem_badCenters [Fintype X] :
    x ∈ badCenters G r ↔ ¬ (G.induce (ball G x r)).IsAcyclic := by
  classical
  simp [badCenters]

section Event
variable {V : Type*} [LinearOrder V] [Fintype V]
  {H : SimpleGraph V} [DecidableRel H.Adj] {N R : ℕ} {c : ℝ} {ω : Lift H N}

open scoped Classical in
/-- The geometry event, with the radius passed explicitly. -/
def barOmega (H : SimpleGraph V) [DecidableRel H.Adj] (N R : ℕ) (c : ℝ) : Finset (Lift H N) :=
  univ.filter fun ω =>
    (∀ x, AtMostOneCycle ((liftGraph ω).induce (ball (liftGraph ω) x R))) ∧
    ((badCenters (liftGraph ω) R).card : ℝ) ≤ (N : ℝ) ^ c

theorem barOmega_mem :
    ω ∈ barOmega H N R c ↔
    (∀ x, AtMostOneCycle ((liftGraph ω).induce (ball (liftGraph ω) x R))) ∧
    ((badCenters (liftGraph ω) R).card : ℝ) ≤ (N : ℝ) ^ c := by
  classical
  simp [barOmega]

theorem barOmega_oneCycle (h : ω ∈ barOmega H N R c) (x : V × Fin N) :
    AtMostOneCycle ((liftGraph ω).induce (ball (liftGraph ω) x R)) :=
  (barOmega_mem.mp h).1 x

theorem card_badCenters_le (h : ω ∈ barOmega H N R c) :
    ((badCenters (liftGraph ω) R).card : ℝ) ≤ (N : ℝ) ^ c :=
  (barOmega_mem.mp h).2

end Event

/-- A cycle in an embedded graph maps to a cycle, including after pulling back
the exceptional undirected edge. -/
theorem AtMostOneCycle.of_injective {Y : Type*} {F : SimpleGraph Y}
    (h : AtMostOneCycle F) (f : X → Y) (hf : Function.Injective f)
    (hmap : ∀ ⦃u v⦄, G.Adj u v → F.Adj (f u) (f v)) : AtMostOneCycle G := by
  classical
  obtain ⟨s,hs,ha⟩ := h
  let t := s.preimage (Sym2.map f) (Sym2.map.injective hf).injOn
  have ht : t.card ≤ 1 := by
    rw [show t = _ from rfl, card_preimage]
    exact (card_filter_le _ _).trans hs
  let ϕ : G.deleteEdges ↑t →g F.deleteEdges ↑s :=
    { toFun := f
      map_rel' := by
        intro a b hab
        rw [deleteEdges_adj] at hab ⊢
        exact ⟨hmap hab.1, fun he => hab.2 (mem_preimage.mpr he)⟩ }
  refine ⟨t,ht,?_⟩
  intro x p hp
  exact ha (p.map ϕ) (Walk.IsCycle.map (f := ϕ) hf hp)

theorem AtMostOneCycle.induce_of_subset {U W : Set X}
    (h : AtMostOneCycle (G.induce W)) (hUW : U ⊆ W) : AtMostOneCycle (G.induce U) :=
  h.of_injective (fun a => ⟨a.1,hUW a.2⟩)
    (fun _ _ h => Subtype.ext (congrArg (fun a : W => a.1) h)) (fun _ _ h => h)

/-- Lift a walk inside a ball to an induced subgraph containing that ball.
All suffixes still end at the centre and have length at most the radius. -/
private theorem walk_to_center {U : Set X} (p : G.Walk y x) (hp : p.length ≤ r)
    (hU : ball G x r ⊆ U) (hy : y ∈ U) (hx : x ∈ U) :
    ∃ q : (G.induce U).Walk ⟨y,hy⟩ ⟨x,hx⟩, q.length = p.length := by
  induction p with
  | nil => exact ⟨.nil,rfl⟩
  | @cons a b c hab p ih =>
    rw [Walk.length_cons] at hp
    have hp' : p.length ≤ r := by omega
    have hb : b ∈ U := hU (ball_symm (mem_ball_iff_walk.mpr ⟨p,hp'⟩))
    obtain ⟨q,hq⟩ := ih hp' hU hb hx
    exact ⟨.cons (show (G.induce U).Adj ⟨a,hy⟩ ⟨b,hb⟩ from hab) q, by simp [hq]⟩

theorem induced_mem_ball {U : Set X} (hU : ball G x r ⊆ U)
    {u : U} (hu : u.1 ∈ ball G x r) :
    u ∈ ball (G.induce U) ⟨x,hU (center_mem_ball ..)⟩ r := by
  obtain ⟨p,hp⟩ := mem_ball_iff_walk.mp (ball_symm hu)
  obtain ⟨q,hq⟩ := walk_to_center p hp hU u.2 (hU (center_mem_ball ..))
  exact ball_symm (mem_ball_iff_walk.mpr ⟨q,hq.le.trans hp⟩)

theorem induced_same_ball {U : Set X} (hU : ball G x r ⊆ U)
    {u v : U} (hu : u.1 ∈ ball G x r) (hv : v.1 ∈ ball G x r) :
    v ∈ ball (G.induce U) u (2*r) := by
  rw [two_mul]
  exact ball_trans (ball_symm (induced_mem_ball hU hu)) (induced_mem_ball hU hv)

theorem induced_ball_connected (G : SimpleGraph X) (x : X) (r : ℕ) :
    (G.induce (ball G x r)).Connected := by
  have : Nonempty (ball G x r) := ⟨⟨x,center_mem_ball ..⟩⟩
  exact Connected.mk (fun u v => (induced_same_ball (Set.Subset.refl _) u.2 v.2
    (u := u) (v := v)).1)

private theorem walk_meets {P Q : X → Prop} (hPQ : ∀ a, P a ∨ Q a)
    (p : G.Walk x y) (hx : P x) (hy : Q y) :
    ∃ a b, P a ∧ Q b ∧ (a = b ∨ G.Adj a b) := by
  induction p with
  | nil => exact ⟨_,_,hx,hy,Or.inl rfl⟩
  | @cons a b c hab p ih =>
    rcases hPQ b with hb | hb
    · exact ih hb hy
    · exact ⟨a,b,hx,hb,Or.inr hab⟩

theorem adjacent_mem_ball (h : x = y ∨ G.Adj x y) : y ∈ ball G x 1 := by
  rcases h with rfl | h
  · exact center_mem_ball ..
  · exact ⟨h.reachable,(dist_eq_one_iff_adj.mpr h).le⟩

private theorem pairBall_from_left {U : Set X} (hU : U = pairBall G x y r)
    {u v : U} (hu : u.1 ∈ ball G x r) (h : (G.induce U).Reachable u v) :
    v ∈ ball (G.induce U) u (4*r+1) ∧ v.1 ∈ ball G x (3*r+1) := by
  have hL : ball G x r ⊆ U := hU.symm ▸ Set.subset_union_left
  have hR : ball G y r ⊆ U := hU.symm ▸ Set.subset_union_right
  have hcover : ∀ a : U, a.1 ∈ ball G x r ∨ a.1 ∈ ball G y r :=
    fun a => (show a.1 ∈ pairBall G x y r from hU ▸ a.2)
  rcases hcover v with hv | hv
  · exact ⟨ball_mono _ _ (by omega) (induced_same_ball hL hu hv),
      ball_mono _ _ (by omega) hv⟩
  obtain ⟨a,b,ha,hb,hab⟩ := walk_meets hcover h.some hu hv
  have h1 := adjacent_mem_ball hab
  have h2 : b.1 ∈ ball G a.1 1 :=
    adjacent_mem_ball (hab.imp (congrArg Subtype.val) (fun h => h))
  constructor
  · have h3 := ball_trans (ball_trans (induced_same_ball hL (u := u) (v := a) hu ha) h1)
      (induced_same_ball hR (u := b) (v := v) hb hv)
    exact ball_mono _ _ (by omega) h3
  · have h3 := ball_trans (ball_trans (ball_trans ha h2) (ball_symm hb)) hv
    exact ball_mono _ _ (by omega) h3

/-- P.balls. Distances are measured in the induced two-centre graph. Each
connected component is also enclosed in one ambient ball of radius 3r+1. -/
theorem pairBall_component (G : SimpleGraph X) (x y : X) (r : ℕ) (u : pairBall G x y r) :
    ∃ c : X, ∀ v : pairBall G x y r, (G.induce (pairBall G x y r)).Reachable u v →
      v ∈ ball (G.induce (pairBall G x y r)) u (4*r+1) ∧ v.1 ∈ ball G c (3*r+1) := by
  rcases u.2 with hu | hu
  · exact ⟨x,fun _ h => pairBall_from_left rfl hu h⟩
  · have hswap : pairBall G x y r = pairBall G y x r := Set.union_comm _ _
    exact ⟨y,fun _ h => pairBall_from_left hswap hu h⟩

theorem pairBall_diameter {u v : pairBall G x y r}
    (h : (G.induce (pairBall G x y r)).Reachable u v) :
    (G.induce (pairBall G x y r)).dist u v ≤ 4*r+1 := by
  obtain ⟨_,hc⟩ := pairBall_component G x y r u
  exact (hc v h).1.2

/-- Every connected component of a two-centre ball embeds in a one-centre
ball controlled by the geometry event. -/
theorem pairBall_oneCycle {R : ℕ} (hr : 3*r+1 ≤ R)
    (h : ∀ c, AtMostOneCycle (G.induce (ball G c R))) (u : pairBall G x y r) :
    let F := G.induce (pairBall G x y r)
    AtMostOneCycle (F.induce {v | F.Reachable u v}) := by
  obtain ⟨c,hc⟩ := pairBall_component G x y r u
  let F := G.induce (pairBall G x y r)
  let U := {v | F.Reachable u v}
  let f : U → ball G c R := fun v => ⟨v.1.1,ball_mono _ _ hr (hc v.1 v.2).2⟩
  apply (h c).of_injective f
  · intro a b hab
    exact Subtype.ext (Subtype.ext (congrArg (fun a : ball G c R => a.1) hab))
  · intro a b hab
    exact hab

section Excess

/-- If deleting an edge removes all cycles of a cyclic connected graph, the
edge cannot be a bridge. -/
private theorem deleting_keeps_connected (hc : G.Connected) (hna : ¬G.IsAcyclic)
    (e : Sym2 X) (he : (G.deleteEdges {e}).IsAcyclic) :
    (G.deleteEdges {e}).Connected := by
  induction e using Sym2.ind with
  | _ u v =>
    apply hc.connected_delete_edge_of_not_isBridge
    intro hbr
    apply hna
    intro a p hp
    have h := (isBridge_iff_mem_and_forall_cycle_not_mem.mp hbr).2 p hp
    have h' : ∀ e ∈ p.edges, e ∉ ({s(u,v)} : Set (Sym2 X)) := by
      intro e hmem heq
      exact h ((Set.mem_singleton_iff.mp heq) ▸ hmem)
    exact he _ (hp.toDeleteEdges G {s(u,v)} h')

variable [Fintype X] [Fintype G.edgeSet]

/-- F.excess. This identity is independent of the choice of spanning tree. -/
theorem excess_of_tree [DecidableEq X] {T : SimpleGraph X} [Fintype T.edgeSet]
    (hT : T.IsTree) (hle : T ≤ G) :
    (G.edgeFinset \ T.edgeFinset).card = G.edgeFinset.card + 1 - Fintype.card X := by
  rw [card_sdiff (edgeFinset_mono hle), ← hT.card_edgeFinset]
  omega

/-- F.excess. Exact characterization by the number of edges, for connected
graphs. In particular it applies to the induced ball by induced_ball_connected. -/
theorem atMostOneCycle_iff_card (hc : G.Connected) :
    AtMostOneCycle G ↔ G.edgeFinset.card ≤ Fintype.card X := by
  classical
  constructor
  · rintro ⟨s,hs,ha⟩
    by_cases h : G.IsAcyclic
    · have hc' := (IsTree.mk hc h).card_edgeFinset
      omega
    have hs' : s.card = 1 := by
      by_contra hn
      have he : s = ∅ := card_eq_zero.mp (by omega)
      subst s
      simp only [coe_empty, deleteEdges_empty] at ha
      exact h ha
    have hc' : (G.deleteEdges ↑s).Connected := by
      obtain ⟨e,rfl⟩ := card_eq_one.mp hs'
      rw [coe_singleton] at ha ⊢
      exact deleting_keeps_connected hc h e ha
    have hT := (IsTree.mk hc' ha).card_edgeFinset
    rw [edgeFinset_deleteEdges] at hT
    have hsd := le_card_sdiff s G.edgeFinset
    omega
  · intro h
    obtain ⟨T,hle,hT⟩ := hc.exists_isTree_le
    refine ⟨G.edgeFinset \ T.edgeFinset,?_,?_⟩
    · rw [excess_of_tree hT hle]
      omega
    · rw [coe_sdiff, coe_edgeFinset, coe_edgeFinset, deleteEdges_sdiff_eq_of_le hle]
      exact hT.IsAcyclic

theorem atMostOneCycle_iff_excess [DecidableEq X] {T : SimpleGraph X}
    [Fintype T.edgeSet] (hc : G.Connected) (hT : T.IsTree) (hle : T ≤ G) :
    AtMostOneCycle G ↔ (G.edgeFinset \ T.edgeFinset).card ≤ 1 := by
  rw [atMostOneCycle_iff_card hc, excess_of_tree hT hle]
  omega

end Excess

section Growth

variable [Fintype X]

open scoped Classical in
/-- One exact breadth-first layer. -/
def layer (G : SimpleGraph X) (x : X) (r : ℕ) : Finset X :=
  univ.filter (fun y => G.Reachable x y ∧ G.dist x y = r)

theorem mem_layer :
    y ∈ layer G x r ↔ G.Reachable x y ∧ G.dist x y = r := by
  classical
  simp [layer]

theorem layer_predecessor (h : y ∈ layer G x (r+1)) :
    ∃ z ∈ layer G x r, G.Adj z y := by
  obtain ⟨hr,hd⟩ := mem_layer.mp h
  obtain ⟨p,hp⟩ := hr.symm.exists_walk_length_eq_dist
  rw [dist_comm, hd] at hp
  cases p with
  | nil => simp at hp
  | @cons _ z _ hyz p =>
    rw [Walk.length_cons, Nat.add_right_cancel_iff] at hp
    refine ⟨z,mem_layer.mpr ⟨p.reachable.symm,?_⟩,hyz.symm⟩
    have hu := G.dist_le p
    rw [dist_comm, hp] at hu
    have hl := (ball_trans (show z ∈ ball G x (G.dist x z) from ⟨p.reachable.symm,le_rfl⟩)
      (adjacent_mem_ball (Or.inr hyz.symm))).2
    omega

theorem zero_layer {y : X} (h : y ∈ layer G x 0) : x = y :=
  (mem_layer.mp h).1.dist_eq_zero_iff.mp (mem_layer.mp h).2

variable [DecidableRel G.Adj] {D : ℕ}

private theorem layer_one_le (hD : ∀ v, G.degree v ≤ D) (x : X) :
    (layer G x 1).card ≤ D := by
  have hsub : layer G x 1 ⊆ G.neighborFinset x := by
    intro y hy
    exact (G.mem_neighborFinset _ _).mpr (dist_eq_one_iff_adj.mp (mem_layer.mp hy).2)
  exact (card_le_card hsub).trans ((G.card_neighborFinset_eq_degree x).le.trans (hD x))

/-- The first step has at most D choices. At all other steps one neighbour
is already in the previous layer. -/
theorem layer_card_le (hD : ∀ v, G.degree v ≤ D) (x : X) (r : ℕ) :
    (layer G x (r+1)).card ≤ D * (D-1)^r := by
  classical
  induction r with
  | zero => simpa using layer_one_le hD x
  | succ r ih =>
    let f (y : X) := (G.neighborFinset y).filter (fun z => z ∈ layer G x (r+1+1))
    have hsub : layer G x (r+1+1) ⊆ (layer G x (r+1)).biUnion f := by
      intro z hz
      obtain ⟨y,hy,hyz⟩ := layer_predecessor hz
      exact mem_biUnion.mpr ⟨y,hy,mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr hyz,hz⟩⟩
    have hf : ∀ y ∈ layer G x (r+1), (f y).card ≤ D-1 := by
      intro y hy
      obtain ⟨w,hw,hwy⟩ := layer_predecessor hy
      have hsub' : f y ⊆ (G.neighborFinset y).erase w := by
        intro z hz
        obtain ⟨ha,hz⟩ := mem_filter.mp hz
        refine mem_erase.mpr ⟨?_,ha⟩
        rintro rfl
        have he := (mem_layer.mp hz).2
        have he' := (mem_layer.mp hw).2
        omega
      apply (card_le_card hsub').trans
      rw [card_erase_of_mem ((G.mem_neighborFinset _ _).mpr hwy.symm),
        card_neighborFinset_eq_degree]
      exact Nat.sub_le_sub_right (hD y) _
    apply ((card_le_card hsub).trans card_biUnion_le).trans
    apply (sum_le_card_nsmul _ _ _ hf).trans
    rw [smul_eq_mul, pow_succ, ← mul_assoc]
    exact Nat.mul_le_mul_right _ ih

/-- F.excess with an explicit constant C_D = D+1. -/
theorem ball_card_le (hD : ∀ v, G.degree v ≤ D) (hd : 3 ≤ D) (x : X) (r : ℕ) :
    (ball G x r).ncard ≤ (D+1) * (D-1)^r := by
  classical
  induction r with
  | zero =>
    have heq : ball G x 0 = {x} := by
      ext y
      constructor
      · intro hy
        exact (hy.1.dist_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hy.2)).symm
      · rintro (rfl : y = x)
        exact center_mem_ball ..
    simp [heq]
  | succ r ih =>
    let T (k : ℕ) := (ball G x k).toFinite.toFinset
    have hsub : T (r+1) ⊆ T r ∪ layer G x (r+1) := by
      intro y hy
      have hy' : y ∈ ball G x (r+1) := (Set.Finite.mem_toFinset _).mp hy
      rcases lt_or_eq_of_le hy'.2 with hl | he
      · exact mem_union.mpr (Or.inl ((Set.Finite.mem_toFinset _).mpr ⟨hy'.1,Nat.le_of_lt_succ hl⟩))
      · exact mem_union.mpr (Or.inr (mem_layer.mpr ⟨hy'.1,he⟩))
    rw [Set.ncard_eq_toFinset_card] at ih ⊢
    apply ((card_le_card hsub).trans (card_union_le _ _)).trans
    apply (add_le_add ih (layer_card_le hD x r)).trans
    rw [pow_succ, ← mul_assoc]
    have hle : D * (D-1)^r ≤ (D+1) * (D-1)^r := Nat.mul_le_mul_right _ (Nat.le_succ _)
    apply (add_le_add_left hle _).trans
    rw [← mul_two]
    exact Nat.mul_le_mul_left _ (by omega)

end Growth

section ShortCycle

private theorem start_edge_of_path {a b c : X} {p : G.Walk a c}
    (hp : p.IsPath) (h : s(a,b) ∈ p.edges) : s(a,p.snd) = s(a,b) := by
  cases p with
  | nil => simp at h
  | @cons u v w huv q =>
    rw [Walk.snd_cons]
    rw [Walk.edges_cons, List.mem_cons] at h
    rcases h with h | h
    · exact h.symm
    · exact ((Walk.cons_isPath_iff _ _).mp hp).2 (q.fst_mem_support_of_mem_edges h)
        |>.elim

/-- Closing an uncovered edge by the two walks to the centre yields a cycle
after removing repetitions from the return walk. -/
private theorem short_cycle_of_edge {a b c : X} (hab : G.Adj a b)
    (p : G.Walk a c) (q : G.Walk b c) (hp : p.length ≤ r) (hq : q.length ≤ r)
    (ha : s(a,b) ∉ p.edges) (hb : s(a,b) ∉ q.edges) :
    ∃ y, ∃ w : G.Walk y y, w.IsCycle ∧ w.length ≤ 2*r+1 := by
  classical
  let t := q.append p.reverse
  have ht : s(a,b) ∉ t.edges := by simp [t,ha,hb]
  have hlen : t.length ≤ 2*r := by
    rw [show t = _ from rfl, Walk.length_append, Walk.length_reverse]
    omega
  refine ⟨a, Walk.cons hab t.toPath.val, (Walk.cons_isCycle_iff _ _).mpr
    ⟨t.toPath.property,fun h => ht (t.edges_toPath_subset h)⟩,?_⟩
  rw [Walk.length_cons]
  exact Nat.succ_le_succ (t.length_bypass_le.trans hlen)

/-- F.excess. The proof uses one shortest path from every vertex to the root.
There are only |V|-1 first edges, so a connected cyclic graph has an edge
not covered by either endpoint's chosen path. -/
theorem short_cycle_of_radius [Fintype X] (hc : G.Connected) (hna : ¬G.IsAcyclic)
    (hr : ∀ a, G.dist a x ≤ r) :
    ∃ y, ∃ w : G.Walk y y, w.IsCycle ∧ w.length ≤ 2*r+1 := by
  classical
  choose p hp using fun a => (hc a x).exists_walk_length_eq_dist
  let f : X → Sym2 X := fun a => s(a,(p a).snd)
  let S := (univ.erase x).image f
  have hS : S.card < Fintype.card X := by
    apply lt_of_le_of_lt card_image_le
    rw [card_erase_of_mem (mem_univ x), card_univ]
    have : Nonempty X := ⟨x⟩
    have := Fintype.card_pos (α := X)
    omega
  have hmem : ∀ a b, s(a,b) ∈ (p a).edges → s(a,b) ∈ S := by
    intro a b hab
    have hne : a ≠ x := by
      intro heq
      have hl := List.length_pos_of_mem hab
      rw [Walk.length_edges, hp, heq, dist_self] at hl
      exact Nat.lt_irrefl _ hl
    exact mem_image.mpr ⟨a,mem_erase.mpr ⟨hne,mem_univ _⟩,
      start_edge_of_path ((p a).isPath_of_length_eq_dist (hp a)) hab⟩
  by_contra hn
  have hsub : G.edgeFinset ⊆ S := by
    intro e
    induction e using Sym2.ind with
    | _ a b =>
      intro he
      have hab : G.Adj a b := mem_edgeFinset.mp he
      by_cases ha : s(a,b) ∈ (p a).edges
      · exact hmem a b ha
      by_cases hb : s(a,b) ∈ (p b).edges
      · rw [Sym2.eq_swap] at hb ⊢
        exact hmem b a hb
      exact (hn (short_cycle_of_edge hab (p a) (p b) ((hp a).le.trans (hr a))
        ((hp b).le.trans (hr b)) ha hb)).elim
  obtain ⟨T,hT,ht⟩ := hc.exists_isTree_le
  have hcard : G.edgeFinset.card ≤ T.edgeFinset.card := by
    have h1 := (card_le_card hsub).trans_lt hS
    have h2 := ht.card_edgeFinset
    omega
  have heq := edgeFinset_inj.mp (eq_of_subset_of_card_le (edgeFinset_mono hT) hcard)
  exact hna (heq ▸ ht.IsAcyclic)

theorem short_cycle_in_ball [Fintype X] (h : x ∈ badCenters G r) :
    ∃ y, ∃ w : (G.induce (ball G x r)).Walk y y, w.IsCycle ∧ w.length ≤ 2*r+1 := by
  classical
  let c : ball G x r := ⟨x,center_mem_ball ..⟩
  apply short_cycle_of_radius (x := c) (induced_ball_connected G x r) (mem_badCenters.mp h)
  intro y
  rw [dist_comm]
  exact (induced_mem_ball (Set.Subset.refl _) (u := y) y.2).2

end ShortCycle

section LiftGeometry

variable {V : Type*} [LinearOrder V] {H : SimpleGraph V} [DecidableRel H.Adj]
  {N R : ℕ} {c : ℝ} {ω : Lift H N}

def liftNeighborEquiv (ω : Lift H N) (u : V × Fin N) :
    (liftGraph ω).neighborSet u ≃ H.neighborSet u.1 where
  toFun v := ⟨v.1.1,v.2.1⟩
  invFun j := ⟨(j.1,edgePerm ω u.1 j.1 u.2),j.2,rfl⟩
  left_inv v := Subtype.ext (Prod.ext rfl v.2.2)
  right_inv _ := rfl

variable [Fintype V]

theorem lift_degree (ω : Lift H N) (u : V × Fin N) :
    (liftGraph ω).degree u = H.degree u.1 := by
  rw [← card_neighborSet_eq_degree, ← card_neighborSet_eq_degree]
  exact Fintype.card_congr (liftNeighborEquiv ω u)

theorem lift_ball_card_le (ω : Lift H N) (hd : 3 ≤ H.maxDegree) (u : V × Fin N) (r : ℕ) :
    (ball (liftGraph ω) u r).ncard ≤ (H.maxDegree+1) * (H.maxDegree-1)^r :=
  ball_card_le (fun v => (lift_degree ω v).le.trans (H.degree_le_maxDegree _)) hd u r

theorem barOmega_pairBall (h : ω ∈ barOmega H N R c) (hr : 3*r+1 ≤ R)
    {u v : V × Fin N} (a : pairBall (liftGraph ω) u v r) :
    let F := (liftGraph ω).induce (pairBall (liftGraph ω) u v r)
    AtMostOneCycle (F.induce {b | F.Reachable a b}) :=
  pairBall_oneCycle hr (barOmega_oneCycle h) a

end LiftGeometry

end RandomLift
