import RandomLift.Full.LegalSlots
import RandomLift.Full.Parameters

/-!
# Prescribed walk codes for the two-centre interior

A single finite index type serves every ordered pair. Its members prescribe
base walks, never choices made after the switch. The near and far cases are
distinguished using reachability, so separate connected components are
always treated as far apart.
-/

noncomputable section
open Finset SimpleGraph Matrix
open scoped Classical
namespace RandomLift.Sampling.Core

section Geometry
variable {X : Type*} {G : SimpleGraph X} {x y t : X} {s r : ℕ}

/-- A shortest approach to a nearest vertex of a short cycle in the ball,
followed by one full turn. On an acyclic ball this is the constant walk. -/
def Detour (G : SimpleGraph X) (x : X) (s : ℕ) {t : X} (w : G.Walk x t) : Prop :=
  ((G.induce (ball G x s)).IsAcyclic ∧ w.length = 0) ∨
    ∃ (p : G.Walk x t) (c : G.Walk t t), c.IsCycle ∧ c.length ≤ 2*s+1 ∧
      (∀ u ∈ c.support, u ∈ ball G x s ∧ G.dist x t ≤ G.dist x u) ∧
      p.length = G.dist x t ∧ w = p.append c

theorem detour_exists [Fintype X] (G : SimpleGraph X) (x : X) (s : ℕ) :
    ∃ t, ∃ w : G.Walk x t, Detour G x s w := by
  by_cases h : (G.induce (ball G x s)).IsAcyclic
  · exact ⟨x,.nil,Or.inl ⟨h,rfl⟩⟩
  obtain ⟨u,q,hq,hl⟩ := short_cycle_in_ball (mem_badCenters.mpr h)
  let f : G.induce (ball G x s) ↪g G := SimpleGraph.Embedding.induce _
  let c := q.map f.toHom
  have hs (y) (hy : y ∈ c.support) : y ∈ ball G x s := by
    rw [show c = q.map f.toHom from rfl, Walk.support_map] at hy
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hy
    exact a.property
  obtain ⟨t,ht,hmin⟩ := exists_min_image c.support.toFinset (G.dist x)
    ⟨_,List.mem_toFinset.mpr c.start_mem_support⟩
  have hm := List.mem_toFinset.mp ht
  have hc : c.IsCycle := Walk.IsCycle.map (f := f.toHom) f.injective hq
  obtain ⟨p,hp⟩ := (hs t hm).1.exists_walk_length_eq_dist
  refine ⟨t,p.append (c.rotate hm),Or.inr ⟨p,c.rotate hm,hc.rotate hm,?_,?_,hp,rfl⟩⟩
  · rw [Walk.rotate,Walk.length_append,add_comm,← Walk.length_append,c.take_spec]
    simpa only [c,Walk.length_map] using hl
  · intro a ha
    rw [Walk.rotate,Walk.mem_support_append_iff,or_comm,← Walk.mem_support_append_iff,
      c.take_spec] at ha
    exact ⟨hs a ha,hmin a (List.mem_toFinset.mpr ha)⟩

theorem Detour.length {w : G.Walk x t} (h : Detour G x s w) :
    w.length ≤ 3*s+1 := by
  rcases h with h | ⟨p,c,_,hl,hs,hp,rfl⟩
  · rw [h.2]; omega
  have ht := (hs t c.start_mem_support).1.2
  rw [Walk.length_append]
  omega

theorem Detour.contained {w : G.Walk x t} (h : Detour G x s w)
    {a : X} (ha : a ∈ w.support) : a ∈ ball G x s := by
  rcases h with h | ⟨p,c,_,_,hs,hp,rfl⟩
  · exact mem_ball_iff_walk.mpr ⟨w.takeUntil _ ha,
      (w.length_takeUntil_le ha).trans (by rw [h.2]; omega)⟩
  rw [Walk.mem_support_append_iff] at ha
  rcases ha with ha | ha
  · exact mem_ball_iff_walk.mpr ⟨p.takeUntil _ ha,
      (p.length_takeUntil_le ha).trans (hp.le.trans (hs t c.start_mem_support).1.2)⟩
  · exact (hs _ ha).1

/-- B.core as a property of the actual interior set. -/
def Realizes (G : SimpleGraph X) (x y : X) (r : ℕ) (S : Set X) : Prop :=
  if y ∈ ball G x (8*r) then
    ∃ t, ∃ p : G.Walk x y, ∃ q : G.Walk x t,
      p.length = G.dist x y ∧ Detour G x (10*r) q ∧
      S = {u | u ∈ p.support ∨ u ∈ q.support}
  else
    ∃ t u, ∃ p : G.Walk x t, ∃ q : G.Walk y u,
      Detour G x (2*r) p ∧ Detour G y (2*r) q ∧
      S = {v | v ∈ p.support ∨ v ∈ q.support}

theorem walks_exist [Fintype X] (G : SimpleGraph X) (x y : X) (hr : 1 ≤ r) :
    ∃ a b, ∃ p : G.Walk x a, ∃ q : G.Walk y b, p.length ≤ 50*r ∧ q.length ≤ 50*r ∧
      Realizes G x y r {v | v ∈ p.support ∨ v ∈ q.support} := by
  by_cases h : y ∈ ball G x (8*r)
  · obtain ⟨p,hp⟩ := h.1.exists_walk_length_eq_dist
    obtain ⟨t,w,hw⟩ := detour_exists G x (10*r)
    refine ⟨t,y,(p.append p.reverse).append w,.nil,?_,by simp,?_⟩
    · rw [Walk.length_append, Walk.length_append, Walk.length_reverse]
      have hm := hw.length
      have ht := h.2
      omega
    rw [Realizes,if_pos h]
    refine ⟨t,p,w,hp,hw,?_⟩
    ext v
    simp only [Set.mem_setOf_eq,Walk.mem_support_append_iff,Walk.support_reverse,
      List.mem_reverse, or_self, Walk.support_nil,List.mem_singleton]
    exact or_iff_left_of_imp (fun he => Or.inl (he.symm ▸ p.end_mem_support))
  · obtain ⟨t,p,hp⟩ := detour_exists G x (2*r)
    obtain ⟨u,q,hq⟩ := detour_exists G y (2*r)
    refine ⟨t,u,p,q,?_,?_,?_⟩
    · have := hp.length; omega
    · have := hq.length; omega
    rw [Realizes,if_neg h]
    exact ⟨t,u,p,q,hp,hq,rfl⟩

end Geometry

variable {V : Type} [LinearOrder V] [Fintype V] {H : SimpleGraph V} [DecidableRel H.Adj]
    {N r ℓ : ℕ} {x y : V × Fin N} {ω τ : Lift H N}

/-- All walks with one prescribed starting vertex and a bounded length. -/
abbrev Word (H : SimpleGraph V) (i : V) (r : ℕ) :=
  Σ n : Fin (50*r+1), Σ j : V, {p : H.Walk i j | p.length = n.val}

def countBound (H : SimpleGraph V) [DecidableRel H.Adj] (r : ℕ) : ℕ :=
  ∑ j ∈ range (50*r+1), H.maxDegree^j

theorem row_walks (H : SimpleGraph V) [DecidableRel H.Adj] (i : V) (n : ℕ) :
    (∑ j, Fintype.card {p : H.Walk i j | p.length = n}) ≤ H.maxDegree^n := by
  have hh (u : V) : Fintype.card {p : H.Walk i u | p.length = n} =
      (H.adjMatrix ℕ ^ n) i u := by
    simpa using (SimpleGraph.adjMatrix_pow_apply_eq_card_walk (G := H) (α := ℕ) n i u).symm
  simp only [hh]
  clear hh
  induction n generalizing i with
  | zero => simp [Matrix.one_apply]
  | succ n ih =>
    rw [pow_succ', pow_succ' H.maxDegree]
    simp only [adjMatrix_mul_apply]
    rw [sum_comm]
    apply (sum_le_sum (fun j _ => ih j)).trans
    rw [sum_const, smul_eq_mul, card_neighborFinset_eq_degree]
    exact Nat.mul_le_mul_right _ (H.degree_le_maxDegree _)

theorem card_word (H : SimpleGraph V) [DecidableRel H.Adj] (i : V) (r : ℕ) :
    Fintype.card (Word H i r) ≤ countBound H r := by
  simp only [Word, Fintype.card_sigma]
  exact (sum_le_sum (fun n _ => row_walks H i n.val)).trans_eq
    (Fin.sum_univ_eq_sum_range (fun n => H.maxDegree^n) _)

def emptyWord (H : SimpleGraph V) (i : V) (r : ℕ) : Word H i r :=
  ⟨⟨0,by omega⟩,i,.nil,rfl⟩

def encoder (H : SimpleGraph V) [DecidableRel H.Adj] (i : V) (r : ℕ) :
    Word H i r ↪ Fin (countBound H r) :=
  Classical.choice (Function.Embedding.nonempty_of_card_le
    (by rw [Fintype.card_fin]; exact card_word H i r))

def decode (H : SimpleGraph V) [DecidableRel H.Adj] (i : V) (r : ℕ) :
    Fin (countBound H r) → Word H i r :=
  letI : Nonempty (Word H i r) := ⟨emptyWord _ _ _⟩
  Function.invFun (encoder H i r)

@[simp] theorem decode_encode (p : Word H i r) : decode H i r (encoder H i r p) = p := by
  letI : Nonempty (Word H i r) := ⟨emptyWord _ _ _⟩
  exact Function.leftInverse_invFun (encoder H i r).injective p

/-- The bound is uniform in the pair, as required for the final union bound. -/
abbrev Index (H : SimpleGraph V) [DecidableRel H.Adj] (r : ℕ) :=
  Fin (countBound H r) × Fin (countBound H r)

omit [LinearOrder V] in
theorem index_card (H : SimpleGraph V) [DecidableRel H.Adj] (r : ℕ) :
    Fintype.card (Index H r) = (∑ j ∈ range (50*r+1), H.maxDegree^j)^2 := by
  rw [Fintype.card_prod,Fintype.card_fin,sq]; rfl

/-- The two labels select a centre and specify a trivial or prescribed walk. -/
def point (x y : V × Fin N) (b : Bool) := if b then x else y


def terms (x y : V × Fin N) (k : Index H r) (c : Bool × Bool) :
    Word H (point x y c.1).1 r :=
  if c.2 then decode H _ r (if c.1 then k.1 else k.2) else emptyWord H _ r

def code (x y : V × Fin N) (ℓ : ℕ) (k : Index H r) : Code H N (Bool × Bool) where
  start c := (point x y c.1).1
  stop c := (terms x y k c).2.1
  walk c := (terms x y k c).2.2.1
  sheet c := (point x y c.1).2
  radius := ℓ

def visited (ω : Lift H N) (x : V × Fin N) (i : Fin (countBound H r)) :=
  (liftWalk ω (decode H x.1 r i).2.2.1 x.2).2.support

theorem trace_pair (ω : Lift H N) (x y : V × Fin N) (ℓ : ℕ) (k : Index H r) :
    (code x y ℓ k).traceSet ω = {u | u ∈ visited ω x k.1 ∨ u ∈ visited ω y k.2} := by
  ext u
  constructor
  · rintro ⟨⟨b,c⟩,h⟩
    cases b <;> cases c
    · change u ∈ [y] at h
      rw [List.mem_singleton] at h
      subst u
      exact Or.inr (liftWalk ω _ _).2.start_mem_support
    · exact Or.inr h
    · change u ∈ [x] at h
      rw [List.mem_singleton] at h
      subst u
      exact Or.inl (liftWalk ω _ _).2.start_mem_support
    · exact Or.inl h
  · rintro (h | h)
    · exact ⟨(true,true),h⟩
    · exact ⟨(false,true),h⟩

theorem encode_walk (p : (liftGraph ω).Walk x y) (h : p.length ≤ 50*r) :
    ∃ i : Fin (countBound H r), visited ω x i = p.support := by
  let w : Word H x.1 r := ⟨⟨p.length,by omega⟩,y.1,p.map (projection ω),Walk.length_map ..⟩
  refine ⟨encoder H x.1 r w,?_⟩
  rw [visited,decode_encode]
  change (liftWalk ω (p.map (projection ω)) x.2).2.support = _
  rw [lift_projectWalk]

theorem code_exists (ω : Lift H N) (x y : V × Fin N) (ℓ : ℕ) (hr : 1 ≤ r) :
    ∃ k : Index H r, Realizes (liftGraph ω) x y r ((code x y ℓ k).traceSet ω) := by
  obtain ⟨a,b,p,q,hp,hq,h⟩ := walks_exist (liftGraph ω) x y hr
  obtain ⟨i,hi⟩ := encode_walk p hp
  obtain ⟨j,hj⟩ := encode_walk q hq
  refine ⟨(i,j),?_⟩
  simpa only [trace_pair,hi,hj] using h

/-- Choose the least code in a fixed order, independently of future switches. -/
def selected (ω : Lift H N) (x y : V × Fin N) (ℓ : ℕ) (hr : 1 ≤ r) : Index H r :=
  let e := Fintype.equivFin (Index H r)
  let P := fun k : Index H r => Realizes (liftGraph ω) x y r ((code x y ℓ k).traceSet ω)
  let S := univ.filter P
  have hn : S.Nonempty := by
    obtain ⟨k,hk⟩ := code_exists ω x y ℓ hr
    exact ⟨k,mem_filter.mpr ⟨mem_univ _,hk⟩⟩
  Classical.choose (exists_min_image S e hn)

theorem selected_spec (ω : Lift H N) (x y : V × Fin N) (ℓ : ℕ) (hr : 1 ≤ r) :
    Realizes (liftGraph ω) x y r ((code x y ℓ (selected ω x y ℓ hr)).traceSet ω) := by
  let e := Fintype.equivFin (Index H r)
  let P := fun k : Index H r => Realizes (liftGraph ω) x y r ((code x y ℓ k).traceSet ω)
  let S := univ.filter P
  have hn : S.Nonempty := by
    obtain ⟨k,hk⟩ := code_exists ω x y ℓ hr
    exact ⟨k,mem_filter.mpr ⟨mem_univ _,hk⟩⟩
  exact (mem_filter.mp (Classical.choose_spec (exists_min_image S e hn)).1).2

/-- The lexicographic identifier consists of the full tail label and
the target base type. Thus tails can occur more than once. -/
def slotKeys (ω : Lift H N) (S : Set (V × Fin N)) :=
  (outgoing ω S).toFinset.image (fun p => toLex (p.1.1,toLex (p.1.2,p.2)))

def slotList (ω : Lift H N) (S : Set (V × Fin N)) :=
  (slotKeys ω S).sort (· ≤ ·)

theorem transport (k : Index H r) (h : Internal ω τ ((code x y ℓ k).region ω)) :
    (code x y ℓ k).traceSet τ = (code x y ℓ k).traceSet ω ∧
    (code x y ℓ k).region τ = (code x y ℓ k).region ω ∧
    slotList τ ((code x y ℓ k).region τ) = slotList ω ((code x y ℓ k).region ω) := by
  refine ⟨Code.trace_eq _ h,Code.region_eq _ h,?_⟩
  unfold slotList slotKeys
  rw [Code.region_eq _ h,← h.outgoing_eq]

theorem trace_bound (x y : V × Fin N) (ℓ : ℕ) (k : Index H r) (ω : Lift H N) :
    ((code x y ℓ k).traceSet ω).toFinset.card ≤ 100*r+2 := by
  have h (v : V × Fin N) (i : Fin (countBound H r)) :
      (visited ω v i).toFinset.card ≤ 50*r+1 := by
    apply (List.toFinset_card_le _).trans
    rw [visited, Walk.length_support]
    have hlen := congrArg Walk.length (project_liftWalk ω (decode H v.1 r i).2.2.1 v.2)
    rw [Walk.length_map, (decode H v.1 r i).2.2.2] at hlen
    rw [hlen]
    exact Nat.succ_le_succ (Nat.le_of_lt_succ (decode H v.1 r i).1.isLt)
  have he : ((code x y ℓ k).traceSet ω).toFinset =
      (visited ω x k.1).toFinset ∪ (visited ω y k.2).toFinset := by
    ext u; simp only [Set.mem_toFinset,trace_pair,Set.mem_setOf_eq,mem_union,List.mem_toFinset]
  rw [he]
  exact (card_union_le _ _).trans ((Nat.add_le_add (h _ _) (h _ _)).trans (by omega))


theorem collar_bound (x y : V × Fin N) (ℓ : ℕ) (k : Index H r) (ω : Lift H N)
    (hd : 3 ≤ H.maxDegree) :
    ((code x y ℓ k).region ω).toFinset.card ≤
      (100*r+2) * ((H.maxDegree+1) * (H.maxDegree-1)^ℓ) := by
  let p := code x y ℓ k
  let b := fun u => (ball (liftGraph ω) u ℓ).toFinset
  have he : (p.region ω).toFinset = (p.traceSet ω).toFinset.biUnion b := by
    ext u
    simp only [Set.mem_toFinset,mem_biUnion,b]
    rfl
  rw [he]
  apply card_biUnion_le.trans
  apply le_trans _ (Nat.mul_le_mul_right _ (trace_bound x y ℓ k ω))
  rw [← smul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro u _
  have hc := lift_ball_card_le ω hd u ℓ
  rw [Set.ncard_eq_toFinset_card'] at hc
  exact hc

omit [LinearOrder V] [Fintype V] in
private theorem geom_sum_le {d : ℕ} (hd : 2 ≤ d) (n : ℕ) :
    (∑ i ∈ range (n+1), d^i) ≤ 2*d^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    have h : 2*d^n ≤ d^(n+1) := by
      rw [pow_succ']
      exact Nat.mul_le_mul_right _ hd
    omega

omit [LinearOrder V] in
/-- The prescribed logarithmic radius gives a linear bound on the number
of pairs of words. The factor four covers both geometric-series sums. -/
theorem polynomial (H : SimpleGraph V) [DecidableRel H.Adj] (hd : 3 ≤ H.maxDegree)
    (hN : 1 ≤ (N : ℝ)) {γ : ℝ} (hg : 0 ≤ γ) (hg' : γ ≤ 1) :
    Fintype.card (Index H (Local.localRadius H.maxDegree N γ)) ≤ 4 * N := by
  let D := H.maxDegree
  let R := Exposure.typicalRadius D N γ
  let r := Local.localRadius D N γ
  let b := D-1
  have hD : 3 ≤ D := hd
  have hr : 50*r ≤ R := Nat.mul_div_le _ _
  have hb : D ≤ b^2 := by
    have he : D = b+1 := by dsimp [b]; omega
    have : 2 ≤ b := by omega
    nlinarith
  have ht : D^(50*r) ≤ (b^R)^2 := by
    apply (Nat.pow_le_pow_left hb _).trans
    rw [← pow_mul, ← pow_mul, Nat.mul_comm 2]
    exact Nat.pow_le_pow_right (by unfold b; omega) (Nat.mul_le_mul_right 2 hr)
  have hR : (b^R)^4 ≤ N := by
    have hh := pow_le_pow_left₀ (by positivity) (Exposure.radius_bound hd hN hg) 4
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _), show γ/4*((4:ℕ):ℝ) = γ by norm_num] at hh
    have hn := hh.trans (Real.rpow_le_rpow_of_exponent_le hN hg')
    rw [Real.rpow_one] at hn
    exact_mod_cast hn
  rw [index_card]
  have h₁ := (geom_sum_le (by omega : 2 ≤ D) (50*r)).trans (Nat.mul_le_mul_left 2 ht)
  apply (Nat.pow_le_pow_left h₁ 2).trans
  rw [mul_pow, ← pow_mul]
  exact Nat.mul_le_mul_left 4 hR

end RandomLift.Sampling.Core
end
