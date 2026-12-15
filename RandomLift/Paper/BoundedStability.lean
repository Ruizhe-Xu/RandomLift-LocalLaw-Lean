import RandomLift.Full.Stability
import RandomLift.Full.HighDyson

/-!
# Bounded-domain Dyson input suffices

The only endpoints where a stability input is needed lie in the disk
of radius twice the maximum degree. Outside it the upper-half-plane
Dyson equations imply contraction in the sup norm.
-/

noncomputable section
open Finset
namespace RandomLift.Local
open Continuation Scale

variable {V : Type*} [LinearOrder V] [Fintype V] {H : SimpleGraph V} [DecidableRel H.Adj]
    {m : Physical H} {q : Weight V} {z : ℂ} {b c C : ℝ} {I : Set ℝ} {B : Bands}

/-- The branch selected by a continuous ray must satisfy the appropriate
bound at its initial point inside the disk. The ray can be restricted
to any finite upper height in the edge and cusp estimates. -/
def BoundedStability (m : Physical H) (I : Set ℝ) (B : Bands) (c C : ℝ) : Prop :=
  ∀ E ∈ I, ∀ t : ℝ, 0 < t → ‖point E t‖ ≤ 2 * H.maxDegree →
  ∀ b : ℝ, 0 < b → b ≤ c →
  ∀ q : ℝ → Weight V, ∀ v : V → ℂ,
  (∀ i j, ContinuousOn (fun s => q s i j) (Set.Ici t)) →
  (∀ s ≥ t, ∀ i j, ¬H.Adj i j → q s i j = 0) →
  (∀ s ≥ t, ∀ i j, H.Adj i j → q s i j ≠ 0) →
  (∀ s ≥ t, gap (q s) (m.edge (point E s)) ≤ c) →
  (∀ s ≥ t, ∀ i j, H.Adj i j →
    ‖Algebra.residual (q s i j) (point E s) (outgoingExcept (q s) i j)‖ ≤ b) →
  (∀ i, v i ≠ 0) →
  (∀ i, -1/v i = point E t + ∑ j, q t i j) →
  (∀ σ : V → ℂ, (∀ i j, H.Adj i j → σ i = -σ j) →
    ∑ i, σ i * (v i - m.vertex (point E t) i) = 0) →
  BranchBound B (point E t) b C (gap (q t) (m.edge (point E t)))

private theorem outgoing_gap (off : ∀ i j, ¬H.Adj i j → q i j = 0) (i j : V) :
    ‖outgoingExcept q i j - outgoingExcept (m.edge z) i j‖ ≤
      H.maxDegree * gap q (m.edge z) := by
  let T := (H.neighborFinset j).erase i
  have hT : T ⊆ univ.erase i := by
    intro x hx
    exact mem_erase.mpr ⟨(mem_erase.mp hx).1,mem_univ _⟩
  have hcard : T.card ≤ H.maxDegree :=
    (card_le_card (erase_subset ..)).trans (by
      rw [SimpleGraph.card_neighborFinset_eq_degree]
      exact H.degree_le_maxDegree j)
  have hsum : (∑ k ∈ T, (q j k - m.edge z j k)) =
      ∑ k ∈ univ.erase i, (q j k - m.edge z j k) := by
    apply sum_subset hT
    intro k hk hk'
    have hn : ¬H.Adj j k := fun h =>
      hk' (mem_erase.mpr ⟨(mem_erase.mp hk).1,(H.mem_neighborFinset j k).mpr h⟩)
    rw [off j k hn,m.off z j k hn,sub_self]
  rw [outgoingExcept,outgoingExcept,← sum_sub_distrib,← hsum]
  apply (norm_sum_le _ _).trans
  apply (sum_le_sum (fun k _ => gap_entry q (m.edge z) j k)).trans
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (max₀_nonneg ..)

private theorem scalar_contraction {D u v : ℝ}
    (hd : 3 ≤ D) (hb : 0 ≤ b) (hu : 0 ≤ u)
    (hm : v ≤ 1 / D) :
    (b + D * u) * (7 / 12 * v) ≤ 7 / 12 * (b/3 + u) := by
  have hd' : 0 < D := by linarith
  have hv' : v ≤ 1/3 := hm.trans (one_div_le_one_div_of_le (by norm_num) hd)
  linarith only [mul_le_mul_of_nonneg_left hv' hb,
    mul_le_mul_of_nonneg_left ((le_div_iff₀ hd').mp hm) hu]

/-- A large-modulus residual bound for arbitrary approximate solutions. -/
theorem high_stability (hd : 3 ≤ H.maxDegree) (deg : ∀ i, 3 ≤ H.degree i)
    (hz : 0 < z.im) (hlarge : 2 * H.maxDegree ≤ ‖z‖)
    (hb : 0 ≤ b) (off : ∀ i j, ¬H.Adj i j → q i j = 0)
    (hn : ∀ i j, H.Adj i j → q i j ≠ 0)
    (hclose : gap q (m.edge z) ≤ 1/4)
    (hr : ∀ i j, H.Adj i j → ‖Algebra.residual (q i j) z (outgoingExcept q i j)‖ ≤ b) :
    gap q (m.edge z) ≤ b := by
  have h₃ : (3:ℝ) ≤ H.maxDegree := by exact_mod_cast hd
  have hD : 0 < (H.maxDegree:ℝ) := by linarith
  have hH : WalkSeries.High H z H.maxDegree :=
    ⟨hD,fun i => Nat.cast_le.mpr (H.degree_le_maxDegree i),hlarge⟩
  have hg : 0 ≤ gap q (m.edge z) := max₀_nonneg ..
  suffices gap q (m.edge z) ≤ 7/12 * (b/3 + gap q (m.edge z)) by linarith
  refine gap_le (by positivity) ?_
  intro i j
  by_cases h : H.Adj i j
  · have hm := (m.large_modulus hz h₃ deg hH i j).trans
      (show 2/‖z‖ ≤ 1/H.maxDegree from
        (div_le_div_iff₀ hH.zpos hD).mpr (by linarith))
    have hq : ‖q i j‖ ≤ 7/12 := by
      linarith only [hm.trans (one_div_le_one_div_of_le (by norm_num) h₃),
        (gap_entry q (m.edge z) i j).trans hclose,norm_sub_norm_le (q i j) (m.edge z i j)]
    have hmn := norm_pos_iff.mp ((m.epos z hz i j h).trans_le (Complex.im_le_norm _))
    have hzero : Algebra.residual (m.edge z i j) z (outgoingExcept (m.edge z) i j) = 0 := by
      rw [Algebra.residual,m.edyson z hz i j h,add_sub_cancel_left,sub_self]
    have hident : q i j - m.edge z i j =
        (Algebra.residual (q i j) z (outgoingExcept q i j) +
          (outgoingExcept q i j - outgoingExcept (m.edge z) i j)) * (q i j * m.edge z i j) := by
      rw [← sub_zero (Algebra.residual (q i j) _ _),← hzero,
        Algebra.residual_diff (hn i j h) hmn,sub_add_cancel,div_mul_cancel₀ _ (mul_ne_zero (hn i j h) hmn)]
    rw [hident,norm_mul,norm_mul]
    exact (mul_le_mul ((norm_add_le _ _).trans (add_le_add (hr i j h) (outgoing_gap off i j)))
      (mul_le_mul_of_nonneg_right hq (norm_nonneg _)) (by positivity) (by positivity)).trans
        (scalar_contraction h₃ hb hg hm)
  rw [off _ _ h,m.off _ _ _ h,sub_self,norm_zero]
  positivity


private theorem enlarge_bound {u : ℝ} (h : BranchBound B z b C u) (hb : 0 < b) :
    BranchBound B z b (max C 1) u := by
  rcases h with h | ⟨τ, hτ, h⟩ | ⟨τ, hτ, h⟩
  · exact Or.inl (h.trans (mul_le_mul_of_nonneg_right (le_max_left ..) hb.le))
  · exact Or.inr (Or.inl ⟨τ, hτ, h.trans (mul_le_mul_of_nonneg_right
      (le_max_left ..) (by unfold amp; positivity))⟩)
  · exact Or.inr (Or.inr ⟨τ, hτ, h.trans (mul_le_mul_of_nonneg_right
      (le_max_left ..) (by unfold amp; positivity))⟩)

/-- T.stability in the bounded spectral domain implies the ray estimate
used in the continuation. -/
theorem BoundedStability.extend (st : BoundedStability m I B c C)
    (hd : 3 ≤ H.maxDegree) (deg : ∀ i, 3 ≤ H.degree i) :
    Stability m I B (min c (1/4)) (max C 1) := by
  intro E hE t ht b hb hc q v hcont hoff hn hclose hr hv hdy hbal
  rcases le_total ‖point E t‖ (2 * (H.maxDegree:ℝ)) with h|h
  · exact enlarge_bound (st E hE t ht h b hb (hc.trans (min_le_left ..)) q v
      hcont hoff hn (fun s hs => (hclose s hs).trans (min_le_left ..)) hr hv hdy hbal) hb
  refine Or.inl ?_
  exact (high_stability hd deg (by simpa only [point_im] using ht) h hb.le
    (hoff t le_rfl) (hn t le_rfl) ((hclose t le_rfl).trans (min_le_right ..))
    (hr t le_rfl)).trans (le_mul_of_one_le_left hb.le (le_max_right ..))

end RandomLift.Local
end

