import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import RandomLift.Full.StubCount
import RandomLift.Full.Ambient

/-!
# Existence of an outgoing group

An induced connected graph with at most one cycle cannot be a closed
component of a lift of minimum degree at least three. This supplies an
actual outgoing stub for the near and the separated collar constructions.
-/

noncomputable section

open Finset SimpleGraph
open scoped Classical

namespace RandomLift.Sampling.Core

variable {V : Type} [LinearOrder V] [Fintype V] {H : SimpleGraph V} [DecidableRel H.Adj]
    {N r ℓ : ℕ} {ω : Lift H N} {S : Set (V × Fin N)}

theorem exists_boundary (hS : ((liftGraph ω).induce S).Connected)
    (h1 : AtMostOneCycle ((liftGraph ω).induce S)) (hd : ∀ i, 3 ≤ H.degree i) :
    ∃ x ∈ S, ∃ y ∉ S, (liftGraph ω).Adj x y := by
  by_contra hn
  have hclose (x : S) : (liftGraph ω).neighborSet x.1 ⊆ S := by
    intro y hy
    by_contra hy'
    exact hn ⟨x.val,x.2,y,hy',hy⟩
  have hdeg (x : S) : 3 ≤ ((liftGraph ω).induce S).degree x := by
    rw [degree_induce_of_neighborSet_subset (hclose x),lift_degree]
    exact hd _
  have hsum := Finset.sum_le_sum (s:=univ) (fun x _ => hdeg x)
  rw [sum_const,card_univ,smul_eq_mul, SimpleGraph.sum_degrees_eq_twice_card_edges] at hsum
  have he := (atMostOneCycle_iff_card hS).mp h1
  haveI := hS.nonempty
  have := Fintype.card_pos (α:=S)
  omega

theorem Ambient.boundary (ha : Ambient ω r ℓ S) (hd : ∀ i, 3 ≤ H.degree i) :
    ∃ x ∈ collarSet ω S ℓ, ∃ y ∉ collarSet ω S ℓ, (liftGraph ω).Adj x y := by
  obtain ⟨u,s,_,hK,hmargin,_⟩ := ha.enclosure
  have hs : collarSet ω S ℓ ⊆ ball (liftGraph ω) u s :=
    fun v hv => hmargin v (collar_mono (Nat.le_succ ℓ) hv) (center_mem_ball ..)
  exact exists_boundary (collar_connected ha.connected ℓ) (hK.induce_of_subset hs) hd

theorem Enclosed.boundary (ha : Enclosed ω r ℓ S) (hd : ∀ i, 3 ≤ H.degree i) :
    ∃ x ∈ collarSet ω S ℓ, ∃ y ∉ collarSet ω S ℓ, (liftGraph ω).Adj x y := by
  rcases ha with h | ⟨U,W,rfl,h,_,hsep⟩
  · exact h.boundary hd
  obtain ⟨x,hx,y,hy,hxy⟩ := h.boundary hd
  have hyW : y ∉ collarSet ω W ℓ := fun hy' =>
    hsep x (collar_mono (Nat.le_succ ℓ) hx) y (collar_mono (Nat.le_succ ℓ) hy')
      (ball_mono _ _ (by omega : 1 ≤ 2*r+1) (adjacent_mem_ball (Or.inr hxy)))
  obtain ⟨a,ha,hax⟩ := hx
  refine ⟨x,⟨a,Or.inl ha,hax⟩,y,?_,hxy⟩
  rintro ⟨b,hb | hb,hby⟩
  · exact hy ⟨b,hb,hby⟩
  · exact hyW ⟨b,hb,hby⟩

theorem Enclosed.outgoing_nonempty (ha : Enclosed ω r ℓ S) (hd : ∀ i, 3 ≤ H.degree i) :
    (outgoing ω (collarSet ω S ℓ)).Nonempty := by
  obtain ⟨x,hx,y,hy,hxy⟩ := ha.boundary hd
  refine ⟨(x,y.1),hx,hxy.1,?_⟩
  change (y.1,edgePerm ω x.1 y.1 x.2) ∉ collarSet ω S ℓ
  rw [show edgePerm ω x.1 y.1 x.2 = y.2 from hxy.2]
  exact hy

theorem count_pos {C : Type} (p : Code H N C) (ha : Enclosed ω r p.radius (p.traceSet ω))
    (hd : ∀ i, 3 ≤ H.degree i) :
    0 < Fintype.card (Groups (p.counts ω).J) := by
  rw [← p.card_outgoing]
  exact (Set.ncard_pos (Set.toFinite _)).mpr (ha.outgoing_nonempty hd)

end RandomLift.Sampling.Core
