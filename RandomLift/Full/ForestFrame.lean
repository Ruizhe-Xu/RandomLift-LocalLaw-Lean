import RandomLift.Full.Cycle
import RandomLift.Full.TreeEntry
import RandomLift.Full.Median
import RandomLift.Full.Typed

/-!
# Uniform frames on spanning forests

The weighted row cost comes directly from the imaginary part of the
finite forest equation. For the convolution estimate we project each vertex
onto the unique path between the two fixed vertices.
-/

noncomputable section
open Finset Matrix SimpleGraph
namespace RandomLift.Local

variable {V : Type*} [LinearOrder V] [Fintype V] {H : SimpleGraph V} [DecidableRel H.Adj]
    {N : ℕ} {ω : Lift H N} {m : Physical H} {z : ℂ}
    {G : SimpleGraph (Site V N)} [DecidableRel G.Adj]
    {A : Matrix (Site V N) (Site V N) ℂ} {i j k : Site V N}

/-- The forest can have isolated vertices. The test is formulated using
the global site set so no reindexing is needed at a subsequent edge update. -/
structure Forest (ω : Lift H N) (m : Physical H) (z : ℂ) (G : SimpleGraph (Site V N))
    [DecidableRel G.Adj] (A : Matrix (Site V N) (Site V N) ℂ) : Prop where
  upper : 0 < z.im
  sub : G ≤ liftGraph ω
  acyclic : G.IsAcyclic
  unit : IsUnit A
  symm : A.IsSymm
  action : ∀ (v : Site V N → ℂ) i, (A *ᵥ v) i = (∑ j ∈ G.neighborFinset i, v j) +
      (1 / m.vertex z i.1 + ∑ j ∈ G.neighborFinset i, m.edge z i.1 j.1) * v i

namespace Forest
variable (f : Forest ω m z G A)
include f

theorem edge (h : G.Adj i j) : H.Adj i.1 j.1 := (f.sub h).1

theorem sym (i j : Site V N) : A⁻¹ i j = A⁻¹ j i := by
  have hs : A⁻¹.IsSymm := by rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv,f.symm.eq]
  exact hs.apply j i

theorem path (p : G.Walk i j) (hp : p.IsPath) :
    A⁻¹ i j = m.vertex z i.1 * treeWeight m z p := by
  rw [f.sym]
  exact forest_entry m f.upper f.acyclic (fun _ _ h => f.edge h) f.unit f.action p hp

theorem diag (i : Site V N) : A⁻¹ i i = m.vertex z i.1 := by
  simpa [treeWeight,walkFactor] using f.path (Walk.nil : G.Walk i i) Walk.IsPath.nil

theorem split (p : G.Walk i k) (q : G.Walk k j) (hp : p.IsPath) (hq : q.IsPath)
    (h : (p.append q).IsPath) :
    A⁻¹ i k * A⁻¹ k j = A⁻¹ i j * m.vertex z k.1 := by
  rw [f.path p hp, f.path q hq, f.path (p.append q) h]
  unfold treeWeight
  rw [walkFactor_append]
  ring

theorem reachable (h : 0 < ‖A⁻¹ i j‖) : G.Reachable i j := by
  by_contra hn
  exact (norm_pos_iff.mp h) (forest_zero m f.unit f.action (fun h => hn h.symm))

theorem cut {C D : ℝ} (hc : ∀ i, 1 ≤ C * ‖m.vertex z i‖)
    (hd : ∀ i j, (G.dist i j : ℝ) + 1 ≤ D) :
    Tree.CutEnvelope (fun i j => ‖A⁻¹ i j‖) C D := by
  intro i j
  obtain ⟨s,hs,hx⟩ := median_cut f.acyclic i j
  refine ⟨s,le_trans (by exact_mod_cast hs) (hd i j),?_⟩
  intro x hpos
  obtain ⟨a,ha,p,q,t,hp,hq,ht,hij,hix,hxj⟩ := hx x
    (f.reachable (pos_of_mul_pos_left hpos (norm_nonneg _)))
    (f.reachable (pos_of_mul_pos_right hpos (norm_nonneg _)))
  refine ⟨a,ha,?_⟩
  have hs₁ := f.split p q hp hq hij
  have hs₂ := f.split p t hp ht hix
  have hs₃ := f.split t.reverse q ht.reverse hq hxj
  rw [f.sym x a] at hs₃
  have hm : m.vertex z a.1 ≠ 0 :=
    norm_pos_iff.mp ((m.vpos z f.upper a.1).trans_le (Complex.im_le_norm _))
  have he : A⁻¹ i x * A⁻¹ x j * m.vertex z a.1 = A⁻¹ i j * A⁻¹ a x ^ 2 := by
    apply mul_right_cancel₀ hm
    calc
      _ = (A⁻¹ i x * m.vertex z a.1) * (A⁻¹ x j * m.vertex z a.1) := by ring
      _ = _ := by
        rw [← hs₂, ← hs₃, ← mul_assoc, mul_assoc (A⁻¹ i a)]
        linear_combination (A⁻¹ a x)^2 * hs₁
  have he' := congrArg norm he
  simp only [norm_mul,norm_pow] at he'
  exact (le_mul_of_one_le_right hpos.le (hc a.1)).trans_eq (by
    rw [← mul_assoc, mul_right_comm, he']; ring)

omit f [Fintype V] in
/-- Distinct neighbors of one site have distinct base types. -/
theorem distinct_type {u i k : Site V N}
    (hu : (liftGraph ω).Adj i u) (hk : (liftGraph ω).Adj i k) (hne : u ≠ k) :
    u.1 ≠ k.1 := by
  intro he
  apply hne
  apply Prod.ext he
  rw [← hu.2, ← hk.2, he]

omit f in
theorem next_dart {u i j : Site V N}
    (hu : (liftGraph ω).Adj u i) (hj : (liftGraph ω).Adj i j) (hne : u ≠ j) :
    (⟨(i.1,j.1),hj.1⟩ : H.Dart) ∈ Physical.successors ⟨(u.1,i.1),hu.1⟩ := by
  rw [Physical.successors, Finset.mem_erase]
  refine ⟨?_,Physical.mem_starts.mpr rfl⟩
  intro he
  exact distinct_type hu.symm hj hne (congrArg (fun a : H.Dart => a.snd) he).symm

omit f in
theorem turn {u i j : Site V N} (hz : 0 < z.im) (hdeg : ∀ i, 3 ≤ H.degree i)
    (hu : (liftGraph ω).Adj u i) (hj : (liftGraph ω).Adj i j) (hne : u ≠ j) :
    (m.edge z i.1 j.1).im ≤ (m.edge z u.1 i.1).im / ‖m.edge z u.1 i.1‖^2 := by
  let e : H.Dart := ⟨(u.1,i.1),hu.1⟩
  let g : H.Dart := ⟨(i.1,j.1),hj.1⟩
  have hb := m.branch hdeg hz
  have h := hb.step (δ := 0) (fun _ _ _ => (hb.probability_pos _ _).le)
    (e := e) (f := g) (next_dart hu hj hne)
  rw [hb.norm_sq_mul_potential,sub_zero,one_mul] at h
  exact h

/-- The cost of a continuation from the head of a directed edge can be
charged to the imaginary part at that edge. The terminal test t can vary
with the endpoint, in particular it can be a final missing edge. -/
theorem continuation (hdeg : ∀ i, 3 ≤ H.degree i)
    {u : Site V N} (p : G.Walk i j) {h : G.Adj u i} (hp : (Walk.cons h p).IsPath)
    {t : ℝ} (ht : ∀ k, G.Adj k j → t ≤ (m.edge z k.1 j.1).im / ‖m.edge z k.1 j.1‖^2) :
    ‖treeWeight m z p‖^2 * t ≤ (m.edge z u.1 i.1).im / ‖m.edge z u.1 i.1‖^2 := by
  induction p generalizing u with
  | nil => simpa [treeWeight,walkFactor] using ht u h
  | @cons i k j h₁ p ih =>
    have hp' := (Walk.cons_isPath_iff _ _).mp hp
    have hne : u ≠ k := fun he => hp'.2 (by
      rw [he,Walk.support_cons]; exact List.mem_cons_of_mem _ p.start_mem_support)
    have hn : 0 < ‖m.edge z i.1 k.1‖ :=
      (m.epos _ f.upper _ _ (f.edge h₁)).trans_le (Complex.im_le_norm _)
    refine le_trans ?_ (turn (m := m) f.upper hdeg (f.sub h) (f.sub h₁) hne)
    rw [show treeWeight m z (Walk.cons h₁ p) =
      -m.edge z i.1 k.1 * treeWeight m z p from rfl, norm_mul, norm_neg,mul_pow,mul_assoc]
    exact (mul_le_mul_of_nonneg_left (ih hp'.1 ht) (sq_nonneg _)).trans_eq
      (mul_div_cancel₀ _ (pow_pos hn 2).ne')

theorem bounded {L c : ℝ} (hdeg : ∀ i, 3 ≤ H.degree i)
    (hl : 0 ≤ L) (hc : 0 < c)
    (hvertex : ∀ i, ‖m.vertex z i‖ ≤ L)
    (hupper : ∀ i, (m.vertex z i).im ≤ c * L ^ 2)
    (hlower : ∀ i j, H.Adj i j → c ≤ (m.edge z i j).im / ‖m.edge z i j‖^2)
    (i j : Site V N) : ‖A⁻¹ i j‖ ≤ L := by
  by_cases h : G.Reachable i j
  · obtain ⟨p,hp,_⟩ := h.exists_path_of_dist
    cases p with
    | nil => rw [f.diag]; exact hvertex _
    | @cons i k j h p =>
      have hn : 0 < ‖m.edge z i.1 k.1‖ :=
        (m.epos _ f.upper _ _ (f.edge h)).trans_le (Complex.im_le_norm _)
      have ht := f.continuation hdeg p hp (t := c) (fun _ hk => hlower _ _ (f.edge hk))
      have hm : 0 < ‖m.vertex z i.1‖ :=
        (m.vpos _ f.upper _).trans_le (Complex.im_le_norm _)
      have hfirst : (m.edge z i.1 k.1).im ≤ (m.vertex z i.1).im / ‖m.vertex z i.1‖ ^ 2 := by
        have he := congrArg Complex.im (m.vdyson z f.upper i.1)
        have he' : (m.vertex z i.1).im / ‖m.vertex z i.1‖^2 =
            z.im + ∑ b, (m.edge z i.1 b).im := by
          simpa [Complex.div_im, neg_div, Complex.normSq_eq_norm_sq, Complex.im_sum] using he
        rw [he']
        refine le_trans ?_ (le_add_of_nonneg_left f.upper.le)
        apply Finset.single_le_sum (f := fun b => (m.edge z i.1 b).im) _ (mem_univ k.1)
        intro b _
        by_cases hab : H.Adj i.1 b
        · exact (m.epos _ f.upper _ _ hab).le
        · simp [m.off _ _ _ hab]
      apply le_of_sq_le_sq _ hl
      apply le_of_mul_le_mul_left _ hc
      refine le_trans ?_ (hupper i.1)
      rw [f.path _ hp, show treeWeight m z (Walk.cons h p) =
        -m.edge z i.1 k.1 * treeWeight m z p from rfl, norm_mul,norm_mul,norm_neg,mul_pow,mul_pow]
      have hh := (le_div_iff₀ (pow_pos hm 2)).mp hfirst
      have hs := mul_le_mul_of_nonneg_right ((le_div_iff₀ (pow_pos hn 2)).mp ht)
        (sq_nonneg ‖m.vertex z i.1‖)
      exact le_trans (le_of_eq (by ring)) (hs.trans hh)
  · exact (le_of_not_gt fun ht => h (f.reachable ht)).trans hl


/-- One traversal along the path and the closing edge contracts by β,
including the initial and terminal cavity factors. -/
theorem full_turn (hdeg : ∀ i, 3 ≤ H.degree i) {β : ℝ} (hb : 0 ≤ β)
    (hprob : ∀ e g, g ∈ Physical.successors e →
      1 - β^2 ≤ Tree.probability Physical.successors (m.onDarts z) e g)
    (he : (liftGraph ω).Adj j i) (hn : ¬ G.Adj j i)
    (p : G.Walk i j) (hp : p.IsPath) :
    ‖m.edge z j.1 i.1 * treeWeight m z p‖ ≤ β := by
  cases p with
  | nil => exact (he.ne rfl).elim
  | @cons i k j h p =>
    have hne : j ≠ k := fun heq => hn (heq.symm ▸ h.symm)
    have ht : ∀ l, G.Adj l j → (m.edge z j.1 i.1).im ≤
        (m.edge z l.1 j.1).im / ‖m.edge z l.1 j.1‖^2 := by
      intro l hl
      exact turn f.upper hdeg (f.sub hl) he (fun h => hn (h ▸ hl.symm))
    have hv := f.continuation hdeg p hp ht
    let e : H.Dart := ⟨(j.1,i.1),he.1⟩
    let g : H.Dart := ⟨(i.1,k.1),f.edge h⟩
    have hbr := m.branch hdeg f.upper
    have hstep := hbr.step hprob (e := e) (f := g) (next_dart he (f.sub h) hne)
    rw [hbr.norm_sq_mul_potential, sub_sub_cancel] at hstep
    change (m.edge z i.1 k.1).im ≤ β^2 *
      ((m.edge z j.1 i.1).im / ‖m.edge z j.1 i.1‖^2) at hstep
    have hn₁ := pow_pos (hbr.norm_pos e) 2
    have hn₂ := pow_pos (hbr.norm_pos g) 2
    rw [← mul_div_assoc] at hstep
    have hs := (le_div_iff₀ hn₁).mp hstep
    have h₁ := mul_le_mul_of_nonneg_right ((le_div_iff₀ hn₂).mp hv) hn₁.le
    apply le_of_sq_le_sq _ hb
    apply le_of_mul_le_mul_right _ (m.epos _ f.upper _ _ he.1)
    rw [show treeWeight m z (Walk.cons h p) =
      -m.edge z i.1 k.1 * treeWeight m z p from rfl,norm_mul,norm_mul,norm_neg,mul_pow,mul_pow]
    exact le_trans (le_of_eq (by simp only [Physical.onDarts,e,g]; ring)) (h₁.trans hs)

end Forest

/-- Pointwise regularity data and explicit constants for the forest and
cycle estimates. The probability lower bound follows from Branch.prob_lower. -/
structure Constants (m : Physical H) (z : ℂ) (c L M C β K : ℝ) : Prop where
  degree : ∀ i, 3 ≤ H.degree i
  cpos : 0 < c
  Ln : 0 ≤ L
  Mn : 0 ≤ M
  Cn : 0 ≤ C
  Kn : 0 ≤ K
  bn : 0 ≤ β
  bl : β < 1
  vertex : ∀ i, ‖m.vertex z i‖ ≤ L
  lower : ∀ i, 1 ≤ C * ‖m.vertex z i‖
  row : ∀ i, (m.vertex z i).im ≤ c*M
  upper : ∀ i, (m.vertex z i).im ≤ c * L^2
  edge : ∀ i j, H.Adj i j → c ≤ (m.edge z i j).im
  potential : ∀ i j, H.Adj i j → c ≤ (m.edge z i j).im / ‖m.edge z i j‖^2
  probability : ∀ e g, g ∈ Physical.successors e →
      1 - β^2 ≤ Tree.probability Physical.successors (m.onDarts z) e g
  ratio : ∀ i j, H.Adj i j → 2 * ‖1 - m.edge z i j * m.edge z j i‖ ≤ K * (1-β)

variable {c L M C D β K : ℝ} {mass : Site V N → ℝ}

def Forest.frame (f : Forest ω m z G A) (h : Constants m z c L M C β K)
    (hd : ∀ i j, (G.dist i j : ℝ) + 1 ≤ D)
    {Adj : Matrix (Site V N) (Site V N) ℂ} {d : Site V N → ℂ}
    (he : A = Adj - diagonal d) (ha : Adj.IsHermitian)
    (hb : ∀ i, c*mass i ≤ (d i).im) : Tree.Frame A mass L M C D where
  W i j := ‖A⁻¹ i j‖
  major _ _ := le_rfl
  symm i j := congrArg norm (f.sym i j)
  bounded := f.bounded h.degree h.Ln h.cpos h.vertex h.upper h.potential
  rows := forest_mass f.symm he ha hb h.cpos (fun i => by rw [f.diag]; exact h.row _) f.unit
  cuts := f.cut h.lower hd


namespace Forest
variable (f : Forest ω m z G A)
include f

theorem endpoint (he : H.Adj j.1 i.1) :
    let a := m.edge z j.1 i.1
    let b := m.edge z i.1 j.1
    1 - a*b ≠ 0 ∧ A⁻¹ i i = a * (1-a*b)⁻¹ := by
  have hn := norm_pos_iff.mp ((m.epos z f.upper _ _ he).trans_le (Complex.im_le_norm _))
  have hv := norm_pos_iff.mp ((m.vpos z f.upper i.1).trans_le (Complex.im_le_norm _))
  have hr := Algebra.vertex_shift hv hn
    (dyson_head_identity (m := m.vertex z) (mE := m.edge z) (i := j.1) (j := i.1)
      (m.vdyson z f.upper _) (m.edyson z f.upper _ _ he))
  exact ⟨hr.1, (f.diag i).trans (hr.2.1.trans (div_eq_mul_inv _ _))⟩

theorem gap (h : Constants m z c L M C β K)
    (he : (liftGraph ω).Adj j i) (hn : ¬ G.Adj j i) :
    let d := (1 - m.edge z j.1 i.1 * m.edge z i.1 j.1)⁻¹
    d + A⁻¹ i j ≠ 0 ∧ 2 / ‖d + A⁻¹ i j‖ ≤ K := by
  let d := (1 - m.edge z j.1 i.1 * m.edge z i.1 j.1)⁻¹
  have hd := f.endpoint (i := i) (j := j) he.1
  have hp : 0 < ‖d‖ := norm_pos_iff.mpr (inv_ne_zero hd.1)
  have hs : ‖A⁻¹ i j‖ ≤ β * ‖d‖ := by
    by_cases hh : G.Reachable i j
    · obtain ⟨p,ht,_⟩ := hh.exists_path_of_dist
      have hturn := f.full_turn h.degree h.bn h.probability he hn p ht
      rw [f.path p ht,← f.diag i,hd.2,mul_right_comm, norm_mul]
      exact mul_le_mul_of_nonneg_right hturn hp.le
    · exact (le_of_not_gt fun ht => hh (f.reachable ht)).trans (mul_nonneg h.bn hp.le)
  have hl : (1-β)*‖d‖ ≤ ‖d + A⁻¹ i j‖ := by
    have hb := norm_sub_norm_le d (-A⁻¹ i j)
    rw [norm_neg,sub_neg_eq_add] at hb
    linarith only [hb,hs]
  have hh := (mul_pos (sub_pos.mpr h.bl) hp).trans_le hl
  refine ⟨norm_pos_iff.mp hh, (div_le_iff₀ hh).mpr ?_⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hl h.Kn)
  rw [← mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (h.ratio _ _ he.1) hp.le)
  rw [mul_assoc, show d = (1 - m.edge z j.1 i.1 * m.edge z i.1 j.1)⁻¹ from rfl, norm_inv, mul_inv_cancel₀ (norm_pos_iff.mpr hd.1).ne',
    mul_one]

variable {B T : Matrix (Site V N) (Site V N) ℂ}

/-- T can be the original forest or the result of closing a first cycle
in a different component. Only the four endpoint entries are needed. -/
theorem close (he : (liftGraph ω).Adj j i)
    (ht : IsUnit T)
    (hii : T⁻¹ i i = A⁻¹ i i) (hjj : T⁻¹ j j = A⁻¹ j j)
    (hij : T⁻¹ i j = A⁻¹ i j) (hji : T⁻¹ j i = A⁻¹ j i)
    (ha : ∀ (v : Site V N → ℂ) k, (B *ᵥ v) k = (T *ᵥ v) k +
      (if k = i then m.edge z i.1 j.1 * v i + v j else 0) +
      (if k = j then m.edge z j.1 i.1 * v j + v i else 0)) :
    Tree.Closure T B i j (m.edge z j.1 i.1) (m.edge z i.1 j.1)
      (1 - m.edge z j.1 i.1 * m.edge z i.1 j.1)⁻¹ (A⁻¹ i j) where
  unit := ht
  action := ha
  denom := mul_inv_cancel₀ (f.endpoint (i := i) (j := j) he.1).1
  uu := hii.trans (f.endpoint (i := i) (j := j) he.1).2
  vv := hjj.trans (by rw [mul_comm (m.edge z j.1 i.1)]; exact
    (f.endpoint (i := j) (j := i) he.1.symm).2)
  uv := hij
  vu := hji.trans (f.sym j i)

end Forest
end RandomLift.Local

