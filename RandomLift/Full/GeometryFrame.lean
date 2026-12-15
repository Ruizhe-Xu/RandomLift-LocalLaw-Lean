import RandomLift.Full.ForestFrame
import RandomLift.Full.Filled
import RandomLift.Full.PairCut

/-!
# Two cycles in different components

The extra edges are put back one at a time. In the second step the
four endpoint values have not been modified by the first update.
-/

noncomputable section

open Matrix Finset SimpleGraph
open scoped Classical
namespace RandomLift.Local

def forestDiameter (r : ℕ) := 4*(4*(4*r+1)+1)+1
def startingLength (r : ℕ) := (forestDiameter r : ℝ) + 1

def edgeBound (L K : ℝ) := L + K*L*L
def edgeMass (L M K : ℝ) := 2*M + 4*(K*L)^2*M
def edgeCut (C K : ℝ) := 4*(C+K)
def edgeLength (D : ℝ) := 5*D+2

def pathBound (L K : ℝ) := edgeBound (edgeBound L K) K
def pathMass (L M K : ℝ) :=
  max (pathBound L K) (4 * edgeMass (edgeBound L K) (edgeMass L (M+L^2) K) K)
def pathCut (C K : ℝ) := edgeCut (edgeCut C K) K + 1
def pathLength (r : ℕ) := edgeLength (edgeLength (startingLength r)) + 2
def pathTotal (r : ℕ) (L M K : ℝ) := startingLength r * pathMass L M K

variable {V : Type*} [LinearOrder V] [Fintype V] {H : SimpleGraph V} [DecidableRel H.Adj]
    {N : ℕ} {ω : Lift H N} {m : Physical H} {z : ℂ}
    {G : SimpleGraph (Site V N)} [DecidableRel G.Adj]
    {A : Matrix (Site V N) (Site V N) ℂ} {i j k : Site V N}
    {c L M C D β K : ℝ} {mass : Site V N → ℝ}

def expand (p : Tree.Frame A mass L M C D) (hl : 0 ≤ L) (hm : 0 ≤ M)
    (hc : 0 ≤ C) (hd : 0 ≤ D) (hk : 0 ≤ K) :
    Tree.Frame A mass (edgeBound L K) (edgeMass L M K) (edgeCut C K) (edgeLength D) where
  W := p.W
  major := p.major
  symm := p.symm
  bounded a b := (p.bounded a b).trans (le_add_of_nonneg_right (by positivity))
  rows a := (p.rows a).trans (by
    unfold edgeMass
    exact (by linarith : M ≤ 2*M).trans (le_add_of_nonneg_right (by positivity)))
  cuts a b := by
    obtain ⟨s,hs,h⟩ := p.cuts a b
    refine ⟨s,hs.trans (by unfold edgeLength; linarith),?_⟩
    intro x hx
    obtain ⟨t,ht,hc'⟩ := h x hx
    exact ⟨t,ht,hc'.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (show C ≤ edgeCut C K by unfold edgeCut; linarith)
        (p.nonneg _ _)) (sq_nonneg _))⟩

omit [DecidableRel H.Adj] in
theorem fill_close (m : Physical H) (z : ℂ) (h : G.Adj i j)
    (v : Site V N → ℂ) (k : Site V N) :
    (fill m z G *ᵥ v) k =
      (fill m z (G.deleteEdges {s(i,j)}) *ᵥ v) k +
      (if k = i then m.edge z i.1 j.1 * v i + v j else 0) +
      (if k = j then m.edge z j.1 i.1 * v j + v i else 0) := by
  let F := G.deleteEdges {s(i,j)}
  have hi : F.neighborFinset i = (G.neighborFinset i).erase j := by
    ext x
    simp [F,deleteEdges_adj,Sym2.eq_iff,and_comm,h.ne]
  have hj : F.neighborFinset j = (G.neighborFinset j).erase i := by
    ext x
    simp [F,deleteEdges_adj,Sym2.eq_iff,and_comm,h.ne,h.ne.symm]
  rw [fill_action,fill_action]
  by_cases hki : k = i
  · subst k
    rw [if_pos rfl,if_neg h.ne,hi]
    have hh := (G.mem_neighborFinset _ _).mpr h
    linear_combination -Finset.sum_erase_add _ v hh -
      v i * Finset.sum_erase_add _ (fun a => m.edge z i.1 a.1) hh
  by_cases hkj : k = j
  · subst k
    rw [if_neg h.ne.symm,if_pos rfl,hj]
    have hh := (G.mem_neighborFinset _ _).mpr h.symm
    linear_combination -Finset.sum_erase_add _ v hh -
      v j * Finset.sum_erase_add _ (fun a => m.edge z j.1 a.1) hh
  have he : F.neighborFinset k = G.neighborFinset k := by
    ext x
    simp [F,deleteEdges_adj,Sym2.eq_iff,hki,hkj]
  rw [if_neg hki,if_neg hkj,he,add_zero,add_zero]

theorem filled_forest (m : Physical H) (hz : 0 < z.im) (hsub : G ≤ liftGraph ω)
    (ht : G.IsAcyclic) : Forest ω m z G (fill m z G) :=
  ⟨hz,hsub,ht,fill_unit m hz hsub,fill_symm m z G,fill_action m z G⟩

def BaseFrame (m : Physical H) (z : ℂ) (G : SimpleGraph (Site V N)) [DecidableRel G.Adj]
    (mass : Site V N → ℝ) (d : ℕ) (L M C : ℝ) :=
  ∀ (F : SimpleGraph (Site V N)) [DecidableRel F.Adj], F ≤ G → F.IsAcyclic →
    (∀ i j, F.dist i j ≤ d) → Tree.Frame (fill m z F) mass L M C ((d:ℝ)+1)


/-- The input for the zero-, one- and two-edge cases is one uniform
construction for all spanning forests of bounded diameter. -/
theorem assemble (hz : 0 < z.im) (reg : Constants m z c L M C β K)
    (hG : G ≤ liftGraph ω) (hn : ∀ i, 0 ≤ mass i) {r : ℕ}
    (base : BaseFrame m z G mass (forestDiameter r) L (M+L^2) C)
    (hd : ∀ i j, G.dist i j ≤ 4*r+1)
    (hc : G.IsAcyclic ∨ (∃ u v, G.Adj u v ∧ (G.deleteEdges {s(u,v)}).IsAcyclic) ∨
      (∃ u v w t, G.Adj u v ∧ G.Adj w t ∧ ¬G.Reachable u w ∧
        ((G.deleteEdges {s(u,v)}).deleteEdges {s(w,t)}).IsAcyclic)) :
    Nonempty (Tree.Frame (fill m z G) mass (pathBound L K)
      (edgeMass (edgeBound L K) (edgeMass L (M+L^2) K) K)
      (edgeCut (edgeCut C K) K) (edgeLength (edgeLength (startingLength r)))) := by
  have hl := reg.Ln
  have hm := reg.Mn
  have hk := reg.Kn
  have hC := reg.Cn
  have hl' : 0 ≤ edgeBound L K := by unfold edgeBound; positivity
  have hm' : 0 ≤ edgeMass L (M+L^2) K := by unfold edgeMass; positivity
  have hc' : 0 ≤ edgeCut C K := by unfold edgeCut; positivity
  have hd' : 0 ≤ edgeLength (startingLength r) := by unfold edgeLength startingLength; positivity
  rcases hc with ht|⟨u,v,hu,ht⟩|⟨u,v,w,t,hu,hw,hsep,ht⟩
  · let p := base G le_rfl ht (fun i j => (hd i j).trans (by unfold forestDiameter; omega))
    let q := expand p hl (by positivity) hC (by positivity) hk
    exact ⟨expand q hl' hm' hc' hd' hk⟩
  · let F := G.deleteEdges {s(u,v)}
    have hsub : F ≤ G := G.deleteEdges_le _
    have hne : ¬F.Adj v u := by simp [F, deleteEdges_adj, Sym2.eq_iff]
    have hf := filled_forest m hz (hsub.trans hG) ht
    have hclose := hf.close (hG hu.symm) hf.unit rfl rfl rfl rfl (fill_close m z hu)
    have hgap := hf.gap reg (hG hu.symm) hne
    let p := base F hsub ht (fun i j => (dist_delete_le hd u v i j).trans
      (by unfold forestDiameter; omega))
    let q := p.attach hclose hgap.1 hgap.2 hn hC
    exact ⟨expand q hl' hm' hc' hd' hk⟩
  · let T := G.deleteEdges {s(u,v)}
    let F := T.deleteEdges {s(w,t)}
    have htG : T ≤ G := G.deleteEdges_le _
    have hfT : F ≤ T := T.deleteEdges_le _
    have hfG := hfT.trans htG
    have hwu : w ≠ u := fun he => hsep (he ▸ Reachable.rfl)
    have hwv : w ≠ v := fun he => hsep (he.symm ▸ hu.reachable)
    have hwt : T.Adj w t := deleteEdges_adj.mpr ⟨hw, by simp [Sym2.eq_iff,hwu,hwv]⟩
    have hne : ¬F.Adj t w := by simp [F,deleteEdges_adj,Sym2.eq_iff]
    have hne' : ¬F.Adj v u := fun h => (show ¬ T.Adj v u by
      simp [T,deleteEdges_adj,Sym2.eq_iff]) (hfT h)
    have hf := filled_forest m hz (hfG.trans hG) ht
    have h₁ := hf.close (hG hw.symm) hf.unit rfl rfl rfl rfl (fill_close m z hwt)
    have hg₁ := hf.gap reg (hG hw.symm) hne
    have hfix (a b : Site V N) (ha : G.Reachable u a) :
        (fill m z T)⁻¹ a b = (fill m z F)⁻¹ a b := by
      have hzero (x : Site V N) (hx : G.Reachable x w) : (fill m z F)⁻¹ a x = 0 := by
        apply forest_zero m hf.unit hf.action
        intro h
        exact hsep ((ha.trans (h.symm.some.mapLe hfG).reachable).trans hx)
      rw [h₁.inverse hg₁.1,hzero w .rfl,hzero t hw.symm.reachable]
      simp
    have h₂ := hf.close (hG hu.symm) (h₁.isUnit hg₁.1) (hfix u u .rfl)
      (hfix v v hu.reachable) (hfix u v .rfl) (hfix v u hu.reachable) (fill_close m z hu)
    have hg₂ := hf.gap reg (hG hu.symm) hne'
    let p := base F hfG ht (dist_delete_le (dist_delete_le hd u v) w t)
    let q := p.attach h₁ hg₁.1 hg₁.2 hn hC
    exact ⟨q.attach h₂ hg₂.1 hg₂.2 hn hc'⟩

end RandomLift.Local

