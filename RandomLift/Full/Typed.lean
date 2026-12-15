import RandomLift.Local
import Mathlib.Combinatorics.SimpleGraph.Dart

/-!
# The physical branch on the directed edges of the base

These estimates need only the physical Dyson equations and positivity on
the upper half-plane. The height comparison follows from the two-parameter
bound, without assuming an integral representation of the solution.
-/

noncomputable section
open Finset SimpleGraph
open scoped ComplexConjugate
namespace RandomLift.Local.Physical
open Continuation

variable {V : Type*} [LinearOrder V] [Fintype V] {H : SimpleGraph V} [DecidableRel H.Adj]
  (m : Physical H) {z w : ℂ}

def starts (H : SimpleGraph V) [DecidableRel H.Adj] (i : V) : Finset H.Dart :=
  univ.filter fun e => e.fst = i

def successors (e : H.Dart) : Finset H.Dart := (starts H e.snd).erase e.symm

def onDarts (z : ℂ) (e : H.Dart) : ℂ := m.edge z e.fst e.snd

theorem mem_starts {e : H.Dart} {i : V} : e ∈ starts H i ↔ e.fst = i := by
  simp [starts]

theorem sum_starts (z : ℂ) (i : V) :
    ∑ e ∈ starts H i, m.onDarts z e = ∑ j, m.edge z i j := by
  calc
    _ = ∑ j ∈ H.neighborFinset i, m.edge z i j := by
      refine Finset.sum_bij (fun e _ => e.snd) ?_ ?_ ?_ ?_
      · intro e he
        dsimp only; rw [← mem_starts.mp he]
        exact (H.mem_neighborFinset _ _).mpr e.adj
      · intro a ha b hb h
        exact Dart.ext _ _ (Prod.ext ((mem_starts.mp ha).trans (mem_starts.mp hb).symm) h)
      · intro j hj
        exact ⟨⟨(i,j),(H.mem_neighborFinset _ _).mp hj⟩, mem_starts.mpr rfl, rfl⟩
      · intro e he
        rw [onDarts, mem_starts.mp he]
    _ = _ := by
      exact Finset.sum_subset (Finset.subset_univ _) fun j _ hj =>
        m.off _ _ _ (fun h => hj ((H.mem_neighborFinset _ _).mpr h))

theorem card_starts (H : SimpleGraph V) [DecidableRel H.Adj] (i : V) :
    (starts H i).card = H.degree i := by
  rw [← H.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun e _ => e.snd) ?_ ?_ ?_
  · intro e he
    dsimp only; rw [← mem_starts.mp he]
    exact (H.mem_neighborFinset _ _).mpr e.adj
  · intro a ha b hb h
    exact Dart.ext _ _ (Prod.ext ((mem_starts.mp ha).trans (mem_starts.mp hb).symm) h)
  · intro j hj
    exact ⟨⟨(i,j),(H.mem_neighborFinset _ _).mp hj⟩, mem_starts.mpr rfl, rfl⟩

theorem sum_successors (z : ℂ) (e : H.Dart) :
    ∑ f ∈ successors e, m.onDarts z f = outgoingExcept (m.edge z) e.fst e.snd := by
  have h : e.symm ∈ starts H e.snd := mem_starts.mpr rfl
  apply add_right_cancel (b := m.onDarts z e.symm)
  rw [successors, sum_erase_add _ _ h, m.sum_starts]
  exact (Finset.sum_erase_add univ (m.edge z e.snd) (mem_univ e.fst)).symm

theorem branch (hdeg : ∀ i, 3 ≤ H.degree i) (hz : 0 < z.im) :
    Tree.Branch successors (m.onDarts z) z where
  height := hz
  upper e := m.epos _ hz _ _ e.adj
  dyson e := by rw [m.sum_successors]; exact m.edyson _ hz _ _ e.adj
  choices e := by
    have h : e.symm ∈ starts H e.snd := mem_starts.mpr rfl
    rw [successors, card_erase_of_mem h, card_starts]
    have := hdeg e.snd
    omega

theorem edge_variation (hdeg : ∀ i, 3 ≤ H.degree i) (hz : 0 < z.im) (hw : 0 < w.im)
    {i j : V} (hij : H.Adj i j) : ‖m.edge z i j - m.edge w i j‖ ≤
      ‖z-w‖ / Tree.overlap z w * Tree.overlap (m.edge z i j) (m.edge w i j) :=
  (m.branch hdeg hz).variation (m.branch hdeg hw) ⟨(i,j),hij⟩

theorem vertex_variation (hdeg : ∀ i, 3 ≤ H.degree i) (hz : 0 < z.im) (hw : 0 < w.im)
    (i : V) : ‖m.vertex z i - m.vertex w i‖ ≤
      ‖z-w‖ / Tree.overlap z w * Tree.overlap (m.vertex z i) (m.vertex w i) := by
  apply (m.branch hdeg hz).vertex_variation (m.branch hdeg hw)
    (m.vpos _ hz i) (m.vpos _ hw i) (s := starts H i)
  · rw [m.sum_starts,m.vdyson _ hz]
  · rw [m.sum_starts,m.vdyson _ hw]


/-- The algebraic Schwarz–Pick comparison on a vertical line. -/
private theorem ratio {A B s t : ℝ} (ha : 0 < A) (hb : 0 < B)
    (ht : 0 < t) (hs : t ≤ s)
    (h : A - B ≤ (s-t) / (Real.sqrt s * Real.sqrt t) * (Real.sqrt A * Real.sqrt B)) :
    A / s ≤ B / t := by
  have hs' := ht.trans_le hs
  have he : (Real.sqrt A * Real.sqrt t - Real.sqrt B * Real.sqrt s) *
      (Real.sqrt A * Real.sqrt s + Real.sqrt B * Real.sqrt t) =
      (A-B) * (Real.sqrt s * Real.sqrt t) - (s-t) * (Real.sqrt A * Real.sqrt B) := by
    calc
      _ = ((Real.sqrt A)^2-(Real.sqrt B)^2) * (Real.sqrt s * Real.sqrt t) -
          ((Real.sqrt s)^2-(Real.sqrt t)^2) * (Real.sqrt A * Real.sqrt B) := by ring
      _ = _ := by rw [Real.sq_sqrt ha.le,Real.sq_sqrt hb.le,Real.sq_sqrt hs'.le,Real.sq_sqrt ht.le]
  have hx : Real.sqrt A * Real.sqrt t ≤ Real.sqrt B * Real.sqrt s := by
    apply sub_nonpos.mp
    apply nonpos_of_mul_nonpos_left _ (show
      0 < Real.sqrt A * Real.sqrt s + Real.sqrt B * Real.sqrt t by positivity)
    rw [he]
    apply sub_nonpos.mpr
    rw [div_mul_eq_mul_div] at h
    exact (le_div_iff₀ (by positivity)).mp h
  rw [div_le_div_iff₀ hs' ht]
  have hy := pow_le_pow_left₀ (by positivity) hx 2
  rwa [mul_pow,mul_pow,Real.sq_sqrt ha.le,Real.sq_sqrt hb.le,
    Real.sq_sqrt ht.le,Real.sq_sqrt hs'.le] at hy

theorem vertex_monotone (hdeg : ∀ i, 3 ≤ H.degree i) (E : ℝ) {t s : ℝ}
    (ht : 0 < t) (hs : t ≤ s) (i : V) :
    (m.vertex (point E s) i).im / s ≤ (m.vertex (point E t) i).im / t := by
  have hz : 0 < (point E s).im := by simpa using ht.trans_le hs
  have hw : 0 < (point E t).im := by simpa using ht
  apply ratio (m.vpos _ hz i) (m.vpos _ hw i) ht hs
  have hp := point_dist E s E t
  rw [sub_self,abs_zero,zero_add,abs_of_nonneg (sub_nonneg.mpr hs)] at hp
  have h := m.vertex_variation hdeg hz hw i
  rw [Tree.overlap,point_im,point_im,Tree.overlap] at h
  rw [← Complex.sub_im]
  refine (Complex.im_le_norm _).trans (h.trans ?_)
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hp (by positivity))
    (by positivity)


/-- Reflection across the imaginary axis preserves the Dyson equations. -/
theorem reflected (hdeg : ∀ i, 3 ≤ H.degree i) (hz : 0 < z.im) :
    Tree.Branch successors (fun e => -conj (m.onDarts z e)) (-conj z) where
  height := by simpa using hz
  upper e := by simpa using (m.branch hdeg hz).upper e
  choices := (m.branch hdeg hz).choices
  dyson e := by
    have h := congrArg (fun x : ℂ => -conj x) ((m.branch hdeg hz).dyson e)
    simpa [add_comm, map_sum, neg_div, div_neg, Finset.sum_neg_distrib] using h

theorem edge_re_zero (hdeg : ∀ i, 3 ≤ H.degree i) (hz : 0 < z.im) (hzero : z.re = 0)
    (i j : V) : (m.edge z i j).re = 0 := by
  by_cases hij : H.Adj i j
  · have he : -conj z = z := by apply Complex.ext <;> simp [hzero]
    have hr := m.reflected hdeg hz
    rw [he] at hr
    have h := congrFun ((m.branch hdeg hz).unique hr) ⟨(i,j),hij⟩
    change m.edge z i j = -conj (m.edge z i j) at h
    have h' := congrArg Complex.re h
    rw [Complex.neg_re, Complex.conj_re] at h'
    linarith only [h']
  · simp [m.off _ _ _ hij]

theorem vertex_re_zero (hdeg : ∀ i, 3 ≤ H.degree i) (hz : 0 < z.im) (hzero : z.re = 0)
    (i : V) : (m.vertex z i).re = 0 := by
  have h := congrArg Complex.re (m.vdyson _ hz i)
  have hn : m.vertex z i ≠ 0 := fun he => by
    have hp := m.vpos _ hz i
    simp [he] at hp
  have ht : -(m.vertex z i).re / Complex.normSq (m.vertex z i) = 0 := by
    simpa [Complex.div_re, Complex.re_sum, hzero, m.edge_re_zero hdeg hz hzero] using h
  exact neg_eq_zero.mp ((div_eq_zero_iff.mp ht).resolve_right (Complex.normSq_pos.mpr hn).ne')

/-- T.zero. A lower bound on the modulus at imaginary heights is a lower
bound on the density coordinate itself. -/
theorem vertex_im_at_zero (hdeg : ∀ i, 3 ≤ H.degree i) {t : ℝ} (ht : 0 < t) (i : V) :
    (m.vertex (point 0 t) i).im = ‖m.vertex (point 0 t) i‖ := by
  have hz : 0 < (point 0 t).im := by simpa using ht
  have he := m.vertex_re_zero hdeg hz (point_re 0 t) i
  have hn := Complex.normSq_eq_norm_sq (m.vertex (point 0 t) i)
  rw [Complex.normSq_apply, he, zero_mul, zero_add, ← sq] at hn
  exact (sq_eq_sq₀ (m.vpos _ hz i).le (norm_nonneg _)).mp hn

open Filter Topology in
theorem origin_positive (hdeg : ∀ i, 3 ≤ H.degree i) (i : V) {c L : ℝ} (hc : 0 < c)
    (hreg : ∀ᶠ t in 𝓝[>] (0 : ℝ), c ≤ ‖m.vertex (point 0 t) i‖)
    (hlim : Tendsto (fun t => (m.vertex (point 0 t) i).im) (𝓝[>] (0 : ℝ)) (𝓝 L)) :
    0 < L := by
  apply hc.trans_le
  apply ge_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin, hreg] with t ht h
  rwa [m.vertex_im_at_zero hdeg ht]

/-- Consecutive endpoints, independently of whether immediate reversals
are allowed. The reversal identity holds for both conventions. -/
def joins : V → List H.Dart → V → Prop
  | i, [], j => i = j
  | i, e :: p, j => e.fst = i ∧ joins e.snd p j

omit [LinearOrder V] [Fintype V] [DecidableRel H.Adj] in
private theorem weight_append (q : H.Dart → ℂ) (p t : List H.Dart) :
    Tree.Branch.weight q (p ++ t) = Tree.Branch.weight q p * Tree.Branch.weight q t := by
  induction p with
  | nil => simp [Tree.Branch.weight]
  | cons e p ih => simp [Tree.Branch.weight, ih, mul_assoc]

omit [DecidableRel H.Adj] in
/-- T.paths. Exact reversal with the vertex factors on an actual sequence
of oriented edges of the base graph. -/
theorem reverse_weight (hz : 0 < z.im) {i j : V} {p : List H.Dart} (hp : joins i p j) :
    m.vertex z i * Tree.Branch.weight (m.onDarts z) p =
      m.vertex z j * Tree.Branch.weight (m.onDarts z) (p.reverse.map Dart.symm) := by
  have hv (u : V) : m.vertex z u ≠ 0 := fun h => by
    have ht := m.vpos _ hz u
    simp [h] at ht
  have he (u v : V) (h : H.Adj u v) : m.edge z u v ≠ 0 := fun h' => by
    have ht := m.epos _ hz _ _ h
    simp [h'] at ht
  induction p generalizing i with
  | nil =>
    change i = j at hp
    simp [hp]
  | cons e p ih =>
    obtain ⟨hi,hp⟩ := hp
    subst i
    have hr : m.vertex z e.fst * m.onDarts z e =
        m.vertex z e.snd * m.onDarts z e.symm :=
      dyson_reciprocal hv he (m.vdyson _ hz) (m.edyson _ hz) e.adj
    simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
      weight_append, Tree.Branch.weight]
    linear_combination -Tree.Branch.weight (m.onDarts z) p * hr - m.onDarts z e.symm * ih hp

end RandomLift.Local.Physical

