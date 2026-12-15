import RandomLift.Full.Regularity
import RandomLift.Full.Kernel
import Mathlib.Logic.Equiv.Fintype

/-!
# Transport between tree balls of a lift

Choose the unique simple path back to the root of each tree ball. Reading
its edge types in reverse transports a new root sheet to the endpoint.
The resulting isomorphism conjugates the full padded comparison matrices,
including the missing directed slots on the boundary.
-/

noncomputable section
open Finset SimpleGraph
open scoped Classical

namespace RandomLift.Residual

variable {V : Type*} [LinearOrder V] {H : SimpleGraph V} [DecidableRel H.Adj] {N : ℕ}

section Transport

variable {X : Type*} {T : SimpleGraph X} (ω : Lift H N) (π : X → V)

/-- Propagate a sheet from the end of a path back to its starting point. -/
def transport {u v : X} (p : T.Walk u v) (a : Fin N) : Fin N :=
  match p with
  | .nil => a
  | .cons' x y _ _ w => edgePerm ω (π y) (π x) (transport w a)

theorem tree_label (ht : T.IsTree) (root : X) (a : Fin N) :
    ∃ f : X → Fin N, f root = a ∧
      ∀ ⦃x y⦄, T.Adj x y → edgePerm ω (π x) (π y) (f x) = f y := by
  choose p hp using fun x => (ht.existsUnique_path x root).exists
  have uniq {x : X} {w : T.Walk x root} (hw : w.IsPath) : p x = w :=
    (ht.existsUnique_path x root).unique (hp x) hw
  refine ⟨fun x => transport ω π (p x) a, ?_, ?_⟩
  · dsimp only
    rw [uniq Walk.IsPath.nil]
    rfl
  intro x y h
  dsimp only
  by_cases hx : x ∈ (p y).support
  · have htake : (p y).takeUntil x hx = Walk.cons h.symm Walk.nil :=
      (ht.existsUnique_path y x).unique ((hp y).takeUntil hx)
        (Walk.IsPath.nil.cons (by simpa using h.ne.symm))
    have hh := (p y).take_spec hx
    rw [htake, ← uniq ((hp y).dropUntil hx)] at hh
    rw [← hh]
    rfl
  · have hh : p x = Walk.cons h (p y) := uniq ((hp y).cons hx)
    rw [hh]
    simp only [transport, edgePerm_reverse_apply]

/-- Two lifts of a type-preserving walk with the same starting point
agree at the other endpoint. -/
theorem agree_on_walk (F G : T →g liftGraph ω) (htype : ∀ x, (F x).1 = (G x).1)
    {x y : X} (p : T.Walk x y) (hx : F x = G x) : F y = G y := by
  induction p with
  | nil => exact hx
  | @cons x y z h p ih =>
    apply ih
    apply Prod.ext (htype y)
    have hf : edgePerm ω (F x).1 (F y).1 (F x).2 = (F y).2 := (F.map_adj h).2
    rw [hx, htype y] at hf
    exact hf.symm.trans (G.map_adj h).2

end Transport

section Balls

variable {ω : Lift H N} {a b : V × Fin N} {R r : ℕ}

/-- Every graph homomorphism sends a ball into the ball about its image. -/
theorem map_ball {X Y : Type*} {G : SimpleGraph X} {F : SimpleGraph Y}
    (f : G →g F) {x y : X} (h : y ∈ ball G x r) : f y ∈ ball F (f x) r := by
  obtain ⟨w,hw⟩ := mem_ball_iff_walk.mp h
  exact mem_ball_iff_walk.mpr ⟨w.map f, by rwa [Walk.length_map]⟩

def center (ω : Lift H N) (a : V × Fin N) (R : ℕ) :
    ball (liftGraph ω) a R := ⟨a, center_mem_ball ..⟩

abbrev inducedBall (ω : Lift H N) (a : V × Fin N) (R : ℕ) :=
  (liftGraph ω).induce (ball (liftGraph ω) a R)

theorem ball_map (ha : (inducedBall ω a R).IsAcyclic) (hb : a.1 = b.1) :
    ∃ F : inducedBall ω a R →g inducedBall ω b R,
      F (center ω a R) = center ω b R ∧ ∀ x, (F x).val.1 = x.val.1 := by
  let c := center ω a R
  have ht : (inducedBall ω a R).IsTree := ⟨induced_ball_connected ..,ha⟩
  obtain ⟨f,hc,hf⟩ := tree_label ω (fun x : ball (liftGraph ω) a R => x.val.1) ht c b.2
  let F : inducedBall ω a R →g liftGraph ω := {
    toFun := fun x => (x.val.1,f x)
    map_rel' := fun {_ _} h => ⟨h.1,hf h⟩ }
  have hF : F c = b := Prod.ext hb hc
  have hmem (x : ball (liftGraph ω) a R) : F x ∈ ball (liftGraph ω) b R := by
    have hh : x ∈ ball (inducedBall ω a R) c R :=
      induced_mem_ball (Set.Subset.refl _) x.property
    simpa only [hF] using map_ball F hh
  exact ⟨{ toFun := fun x => ⟨F x, hmem x⟩,
           map_rel' := fun {_ _} h => F.map_adj h }, Subtype.ext hF, fun _ => rfl⟩

theorem ball_maps_inverse (F : inducedBall ω a R →g inducedBall ω b R)
    (G : inducedBall ω b R →g inducedBall ω a R)
    (hf : F (center ω a R) = center ω b R) (hg : G (center ω b R) = center ω a R)
    (hF : ∀ x, (F x).val.1 = x.val.1) (hG : ∀ y, (G y).val.1 = y.val.1) :
    Function.LeftInverse G F := by
  let I : inducedBall ω a R →g liftGraph ω :=
    { toFun := Subtype.val, map_rel' := fun {_ _} h => h }
  intro x
  have hw := (induced_ball_connected (liftGraph ω) a R) (center ω a R) x
  apply Subtype.ext
  apply agree_on_walk ω (I.comp (G.comp F)) I (fun y => (hG (F y)).trans (hF y)) hw.some
  change (G (F (center ω a R))).val = _
  rw [hf, hg]
  rfl


/-- A rooted typed isomorphism of the two balls, extended arbitrarily to
a permutation outside them so that padded matrices can be reindexed. -/
structure BallCopy (ω : Lift H N) (a b : V × Fin N) (R : ℕ) where
  e : Equiv.Perm (V × Fin N)
  root : e a = b
  mem : ∀ x, e x ∈ ball (liftGraph ω) b R ↔ x ∈ ball (liftGraph ω) a R
  base : ∀ x, x ∈ ball (liftGraph ω) a R → (e x).1 = x.1
  adj : ∀ x, x ∈ ball (liftGraph ω) a R → ∀ y, y ∈ ball (liftGraph ω) a R →
    ((liftGraph ω).Adj (e x) (e y) ↔ (liftGraph ω).Adj x y)

theorem tree_isomorphism [Fintype V] (ha : (inducedBall ω a R).IsAcyclic)
    (hb : (inducedBall ω b R).IsAcyclic) (he : a.1 = b.1) :
    Nonempty (BallCopy ω a b R) := by
  obtain ⟨F, hf, hF⟩ := ball_map ha he
  obtain ⟨G, hg, hG⟩ := ball_map hb he.symm
  have hl := ball_maps_inverse F G hf hg hF hG
  have hr := ball_maps_inverse G F hg hf hG hF
  let e : {x // x ∈ ball (liftGraph ω) a R} ≃ {x // x ∈ ball (liftGraph ω) b R} :=
    ⟨F, G, hl, hr⟩
  have eF (x) (hx : x ∈ ball (liftGraph ω) a R) :
      e.extendSubtype x = (F ⟨x,hx⟩).val := e.extendSubtype_apply_of_mem x hx
  refine ⟨⟨e.extendSubtype, ?_, ?_, ?_, ?_⟩⟩
  · exact (eF a (center_mem_ball ..)).trans (congrArg Subtype.val hf)
  · intro x
    exact ⟨fun h => by_contra fun hx => e.extendSubtype_not_mem x hx h,
      fun hx => e.extendSubtype_mem x hx⟩
  · intro x hx
    rw [eF x hx]
    exact hF _
  · intro x hx y hy
    rw [eF x hx, eF y hy]
    change (inducedBall ω b R).Adj (F ⟨x,hx⟩) (F ⟨y,hy⟩) ↔
      (inducedBall ω a R).Adj ⟨x,hx⟩ ⟨y,hy⟩
    refine ⟨fun h => ?_, F.map_adj⟩
    have hh := G.map_adj h
    rwa [hl _, hl _] at hh

namespace BallCopy

variable (c : BallCopy ω a b R)

def reverse : BallCopy ω b a R where
  e := c.e.symm
  root := c.e.symm_apply_eq.mpr c.root.symm
  mem x := by simpa using (c.mem (c.e.symm x)).symm
  base x hx := by
    have hh := c.base (c.e.symm x) ((c.mem _).mp (by simpa using hx))
    simpa using hh.symm
  adj x hx y hy := by
    have hh := c.adj (c.e.symm x) ((c.mem _).mp (by simpa using hx))
      (c.e.symm y) ((c.mem _).mp (by simpa using hy))
    simpa using hh.symm

theorem forward {u x : V × Fin N}
    (hu : ball (liftGraph ω) u r ⊆ ball (liftGraph ω) a R)
    (hx : x ∈ ball (liftGraph ω) u r) :
    c.e x ∈ ball (liftGraph ω) (c.e u) r := by
  let F : inducedBall ω a R →g liftGraph ω :=
    { toFun := fun v => c.e v.val
      map_rel' := fun {_ _} h => (c.adj _ (Subtype.property _) _ (Subtype.property _)).mpr h }
  exact map_ball F (induced_mem_ball hu (u := ⟨x,hu hx⟩) hx)

theorem matches_ball {u v : V × Fin N}
    (hu : ball (liftGraph ω) u r ⊆ ball (liftGraph ω) a R)
    (hv : ball (liftGraph ω) v r ⊆ ball (liftGraph ω) b R)
    (he : c.e u = v) (x : V × Fin N) :
    c.e x ∈ ball (liftGraph ω) v r ↔ x ∈ ball (liftGraph ω) u r := by
  subst v
  refine ⟨fun h => ?_, fun h => c.forward hu h⟩
  have h' := c.reverse.forward hv h
  simpa only [reverse, Equiv.symm_apply_apply] using h'

theorem neighbor {j : V} (h : H.Adj a.1 j) (hr : 1 ≤ R) :
    c.e (j,edgePerm ω a.1 j a.2) = (j,edgePerm ω b.1 j b.2) := by
  let w := (j,edgePerm ω a.1 j a.2)
  have hw : (liftGraph ω).Adj a w := ⟨h,rfl⟩
  have hb := ball_mono _ _ hr (adjacent_mem_ball (Or.inr hw))
  have hh := (c.adj _ (center_mem_ball ..) _ hb).mpr hw
  rw [c.root] at hh
  have hh' : edgePerm ω b.1 (c.e w).1 b.2 = (c.e w).2 := hh.2
  rw [c.base _ hb] at hh'
  exact Prod.ext (c.base _ hb) hh'.symm

end BallCopy
end Balls

section Patches

variable [Fintype V] {ω : Lift H N} {r : ℕ} {x y x' y' : V × Fin N}

/-- A slot is missing precisely when no vertex of that type is joined
to the endpoint inside the patch. No knowledge of the exterior is needed. -/
theorem slot_iff (u : V × Fin N) (d : V × V) :
    d ∈ Local.slots ω r x y u ↔
      d.1 = u.1 ∧ H.Adj u.1 d.2 ∧ u ∈ Local.patch ω r x y ∧
      ¬∃ v ∈ Local.patch ω r x y, (liftGraph ω).Adj u v ∧ v.1 = d.2 := by
  simp only [Local.slots, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨hd,hj,hu,hout⟩
    refine ⟨hd,hj,hu,?_⟩
    rintro ⟨v,hv,hv',hv''⟩
    have he : (d.2, edgePerm ω u.1 d.2 u.2) = v := by
      rw [← hv'']
      exact Prod.ext rfl hv'.2
    exact hout (he.symm ▸ hv)
  · rintro ⟨hd,hj,hu,hout⟩
    exact ⟨hd,hj,hu,fun hh => hout ⟨_,hh,⟨hj,rfl⟩,rfl⟩⟩

/-- Missing slots agree as actual directed edges, not just in number. -/
theorem slots_congr (e : Equiv.Perm (V × Fin N))
    (hm : ∀ u, e u ∈ Local.patch ω r x' y' ↔ u ∈ Local.patch ω r x y)
    (hb : ∀ u, u ∈ Local.patch ω r x y → (e u).1 = u.1)
    (ha : ∀ u, u ∈ Local.patch ω r x y → ∀ v, v ∈ Local.patch ω r x y →
      ((liftGraph ω).Adj (e u) (e v) ↔ (liftGraph ω).Adj u v))
    (u : V × Fin N) : Local.slots ω r x' y' (e u) = Local.slots ω r x y u := by
  ext d
  rw [slot_iff, slot_iff, hm]
  by_cases hu : u ∈ Local.patch ω r x y
  · have hh :
        (∃ v ∈ Local.patch ω r x' y', (liftGraph ω).Adj (e u) v ∧ v.1 = d.2) ↔
        ∃ v ∈ Local.patch ω r x y, (liftGraph ω).Adj u v ∧ v.1 = d.2 := by
      constructor
      · rintro ⟨v,hv,hv',hd⟩
        obtain ⟨w,rfl⟩ := e.surjective v
        have hw := (hm w).mp hv
        exact ⟨w, hw, (ha u hu w hw).mp hv', (hb w hw).symm.trans hd⟩
      · rintro ⟨v,hv,hv',hd⟩
        exact ⟨e v, (hm v).mpr hv, (ha u hu v hv).mpr hv', (hb v hv).trans hd⟩
    rw [hb u hu, hh]
  · simp only [hu, false_and, and_false]

theorem local_entry_congr (e : Equiv.Perm (V × Fin N))
    (hx : e x = x') (hy : e y = y')
    (hm : ∀ u, e u ∈ Local.patch ω r x' y' ↔ u ∈ Local.patch ω r x y)
    (hb : ∀ u, u ∈ Local.patch ω r x y → (e u).1 = u.1)
    (ha : ∀ u, u ∈ Local.patch ω r x y → ∀ v, v ∈ Local.patch ω r x y →
      ((liftGraph ω).Adj (e u) (e v) ↔ (liftGraph ω).Adj u v))
    (z : ℂ) (q : Local.Weight V) :
    Local.localEntry ω r x y z q = Local.localEntry ω r x' y' z q := by
  have hc (u v) : Local.cutMatrix ω r x' y' (e u) (e v) =
      Local.cutMatrix ω r x y u v := by
    simp only [Local.cutMatrix, Matrix.of_apply, hm]
    split
    · next h =>
        simp only [adjacency, SimpleGraph.adjMatrix_apply, ha u h.1 v h.2]
    · rfl
  have he : Local.ext ω r x y z q = (Local.ext ω r x' y' z q).submatrix e e := by
    ext u v
    simp only [Local.ext, Tree.extension, Matrix.submatrix_apply, Matrix.sub_apply,
      Matrix.diagonal_apply, hc, Equiv.apply_eq_iff_eq, slots_congr e hm hb ha]
  rw [Local.localEntry, Local.localEntry, he, Matrix.inv_submatrix_equiv,
    Matrix.submatrix_apply, hx, hy]

variable {a b : V × Fin N} {R : ℕ}

theorem BallCopy.comparison (c : BallCopy ω a b R)
    (hx : c.e x = x') (hy : c.e y = y')
    (ux : ball (liftGraph ω) x r ⊆ ball (liftGraph ω) a R)
    (uy : ball (liftGraph ω) y r ⊆ ball (liftGraph ω) a R)
    (vx : ball (liftGraph ω) x' r ⊆ ball (liftGraph ω) b R)
    (vy : ball (liftGraph ω) y' r ⊆ ball (liftGraph ω) b R)
    (z : ℂ) (q : Local.Weight V) :
    Local.localEntry ω r x y z q = Local.localEntry ω r x' y' z q := by
  have hm (u) : c.e u ∈ Local.patch ω r x' y' ↔ u ∈ Local.patch ω r x y :=
    or_congr (c.matches_ball ux vx hx u) (c.matches_ball uy vy hy u)
  have hu : Local.patch ω r x y ⊆ ball (liftGraph ω) a R := Set.union_subset ux uy
  exact local_entry_congr c.e hx hy hm (fun u h => c.base u (hu h))
    (fun u h v h' => c.adj u (hu h) v (hu h')) z q

end Patches

section Exclusions

variable [Fintype V] {ω : Lift H N} {r R : ℕ} {c f U : ℝ} {i j : V} {z : ℂ}

/-- Exclude all bad centres at the geometry radius. This enlargement of
the exceptional set still costs at most the original geometric budget. -/
def excludedLabels (ω : Lift H N) (R : ℕ) (i : V) : Finset (Fin N) :=
  univ.filter fun x => (i,x) ∈ badCenters (liftGraph ω) R

theorem excluded_card (hω : ω ∈ barOmega H N R c) (i : V) :
    ((excludedLabels ω R i).card : ℝ) ≤ (N : ℝ)^c := by
  let g := fun x : Fin N => (i,x)
  have hg : Function.Injective g := fun _ _ he => congrArg Prod.snd he
  have hs : (excludedLabels ω R i).image g ⊆ badCenters (liftGraph ω) R := by
    intro u hu
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
    exact (mem_filter.mp hx).2
  rw [← card_image_of_injective _ hg]
  exact (Nat.cast_le.mpr (card_le_card hs)).trans (card_badCenters_le hω)

theorem retained_tree {x : Fin N} (hx : x ∉ excludedLabels ω R i) :
    (inducedBall ω (i,x) R).IsAcyclic := by
  by_contra hn
  exact hx (mem_filter.mpr ⟨mem_univ _, mem_badCenters.mpr hn⟩)

omit [Fintype V] in
theorem neighbor_ball {a b : V × Fin N} (h : (liftGraph ω).Adj a b) (hr : r+1 ≤ R) :
    ball (liftGraph ω) b r ⊆ ball (liftGraph ω) a R := by
  intro u hu
  apply ball_mono _ _ (show 1+r ≤ R by omega)
  exact ball_trans (adjacent_mem_ball (Or.inr h)) hu

/-- R.entries. On the geometry event, the only remaining comparison
input is a global bound for entries of the local extension. -/
theorem tree_comparison (hω : ω ∈ barOmega H N R c) (hr : r+1 ≤ R)
    (hf : (N : ℝ)^c / N ≤ f) (h : H.Adj i j)
    (hb : ∀ x y, ‖Local.localEntry ω r x y z (Qedge ω z)‖ ≤ U) :
    TreeComparison ω z i j r (excludedLabels ω R i) U f := by
  refine ⟨(div_le_div_of_nonneg_right (excluded_card hω i) (by positivity)).trans hf, hb, ?_⟩
  intro x hx y hy
  obtain ⟨e⟩ := tree_isomorphism (retained_tree hx) (retained_tree hy) rfl
  have hxe : (liftGraph ω).Adj (i,x) (j,edgePerm ω i j x) := ⟨h,rfl⟩
  have hye : (liftGraph ω).Adj (i,y) (j,edgePerm ω i j y) := ⟨h,rfl⟩
  have en := e.neighbor (j := j) h (by omega)
  have hm : r ≤ R := by omega
  have ua := ball_mono (liftGraph ω) (i,x) hm
  have va := ball_mono (liftGraph ω) (i,y) hm
  have ub := neighbor_ball hxe hr
  have vb := neighbor_ball hye hr
  exact ⟨e.comparison e.root e.root ua ua va va z _, e.comparison e.root en ua ub va vb z _,
    e.comparison en en ub ub vb vb z _⟩

end Exclusions
end RandomLift.Residual
