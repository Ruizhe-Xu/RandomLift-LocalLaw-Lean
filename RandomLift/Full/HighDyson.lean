import RandomLift.Full.DirectStart
import RandomLift.Full.Typed

/-!
# Initialization from the upper-half-plane Dyson equations

The physical solution has the small large-modulus branch automatically.
Use the square root of each imaginary part as a weight in the maximum
principle. This avoids any analytic continuation assumption at infinity.
-/

noncomputable section
open Finset SimpleGraph
namespace RandomLift.Tree.Branch
variable {E : Type*} {next : E → Finset E} {m : E → ℂ} {z : ℂ} {D : ℝ}

theorem weighted_step (h : Branch next m z) (hD : 1 < D)
    (hd : ∀ i, ((next i).card : ℝ) ≤ D) (i : E) :
    ‖m i‖ * (∑ j ∈ next i, Real.sqrt (m j).im) <
      D * Real.sqrt (m i).im := by
  have hD' : 0 < D := by linarith
  have hsum : (∑ j ∈ next i, Real.sqrt (m j).im)^2 ≤ D * potential m i := by
    have hcs := sum_mul_sq_le_sq_mul_sq (next i) (fun _ => (1:ℝ))
      (fun j => Real.sqrt (m j).im)
    simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one,
      Real.sq_sqrt (h.upper _).le] at hcs
    exact hcs.trans (mul_le_mul (hd i) (by rw [h.transition]; exact le_add_of_nonneg_left h.height.le)
      (h.denom i).le hD'.le)
  have hi := h.upper i
  apply (sq_lt_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow,mul_pow,Real.sq_sqrt hi.le]
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left hsum (sq_nonneg ‖m i‖))
  rw [mul_left_comm, h.norm_sq_mul_potential]
  exact mul_lt_mul_of_pos_right (by nlinarith) hi

theorem high_bound [Fintype E] (h : Branch next m z) (hD : 1 < D)
    (hd : ∀ i, ((next i).card : ℝ) ≤ D) (hz : 2 * D ≤ ‖z‖) (i : E) :
    ‖m i‖ ≤ 2 / ‖z‖ := by
  let w := fun j => Real.sqrt (m j).im
  let b := 2 / ‖z‖
  have hw (j) : 0 < w j := Real.sqrt_pos.mpr (h.upper _)
  have hz' : 0 < ‖z‖ := by linarith
  have hb : 0 < b := by unfold b; positivity
  have hzb : ‖z‖ * b = 2 := mul_div_cancel₀ _ hz'.ne'
  obtain ⟨u,_,hu⟩ := exists_max_image (univ : Finset E)
    (fun j => (‖m j‖ - b) / w j) ⟨i,mem_univ _⟩
  by_contra hbad
  let t := (‖m u‖ - b) / w u
  have ht : 0 < t :=
    (div_pos (sub_pos.mpr (lt_of_not_ge hbad)) (hw i)).trans_le (hu i (mem_univ i))
  have hmax : t * w u = ‖m u‖ - b := div_mul_cancel₀ _ (hw u).ne'
  have hval (j) : ‖m j‖ ≤ b + t * w j := by
    have hj : ‖m j‖ - b ≤ t * w j := (div_le_iff₀ (hw j)).mp (hu j (mem_univ _))
    linarith only [hj]
  have hsum : ‖∑ j ∈ next u, m j‖ ≤ ‖z‖/2 + t * (∑ j ∈ next u, w j) := by
    apply (norm_sum_le _ _).trans
    apply (sum_le_sum (fun j _ => hval j)).trans
    rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    refine add_le_add (le_trans (mul_le_mul_of_nonneg_right (hd u) hb.le) ?_) le_rfl
    linarith only [hz,hD,hzb,mul_le_mul_of_nonneg_right hz hb.le]
  have hdy : ‖z‖ * ‖m u‖ ≤ 1 + ‖∑ j ∈ next u, m j‖ * ‖m u‖ := by
    have hi := norm_sub_le (-1 / m u) (∑ j ∈ next u, m j)
    rw [show -1 / m u - (∑ j ∈ next u, m j) = z by rw [h.dyson, add_sub_cancel_right],
      norm_div,norm_neg,norm_one] at hi
    simpa only [add_mul,div_mul_cancel₀ _ (h.norm_pos u).ne'] using
      mul_le_mul_of_nonneg_right hi (h.norm_pos u).le
  have hwt : ‖m u‖ * (∑ j ∈ next u, w j) < ‖z‖ / 2 * w u :=
    (h.weighted_step hD hd u).trans_le (mul_le_mul_of_nonneg_right (by linarith) (hw u).le)
  linarith only [hdy, hzb, congrArg (fun a => ‖z‖ * a) hmax,
    mul_le_mul_of_nonneg_right hsum (h.norm_pos u).le, mul_lt_mul_of_pos_left hwt ht]

end RandomLift.Tree.Branch

namespace RandomLift.Local
open WalkSeries
variable {V : Type*} [LinearOrder V] [Fintype V] {H : SimpleGraph V}
  [DecidableRel H.Adj] {N R r : ℕ} {ω : Lift H N} {z : ℂ} {D c β : ℝ}
  {m : Physical H}

theorem Physical.large_modulus (m : Physical H) (hz : 0 < z.im) (hD : 3 ≤ D)
    (hd : ∀ i, 3 ≤ H.degree i) (hH : High H z D) (i j : V) :
    ‖m.edge z i j‖ ≤ 2 / ‖z‖ := by
  by_cases hij : H.Adj i j
  · have hb (e : H.Dart) : ((Physical.successors e).card : ℝ) ≤ D := by
      apply le_trans _ (hH.degree e.snd)
      rw [← Physical.card_starts]
      exact Nat.cast_le.mpr (card_le_card (erase_subset _ _))
    exact (m.branch hd hz).high_bound (by linarith : 1 < D) hb hH.large ⟨(i,j),hij⟩
  · rw [m.off z i j hij, norm_zero]
    positivity

/-- C.start with no assumptions on Green functions, covers or matching walks. -/
theorem direct_start [NeZero N] {B : Scale.Bands} {ε : ℂ → ℝ} {L : ℝ}
    (hz : 0 < z.im) (hD : 3 ≤ D) (hd : ∀ i, 3 ≤ H.degree i) (hH : High H z D)
    (hω : ω ∈ barOmega H N R c) (hr : r + 1 ≤ R)
    (hβ : (1/4:ℝ)^r ≤ β^r) (hc : (N:ℝ)^c ≤ (N:ℝ) * β^r)
    (hsize : StartSize (Fintype.card V) D β r z L (ε z)) :
    (tests ω r m B ε).Tight L z :=
  start_finite hz hD hH hω hr hβ hc (m.large_modulus hz hD hd hH) hsize

end RandomLift.Local
end
