import RandomLift.Full.Order
import RandomLift.Full.Typed

noncomputable section
namespace RandomLift.Local
open Continuation Scale
variable {V : Type*} [LinearOrder V] [Fintype V] {H : SimpleGraph V} [DecidableRel H.Adj]
  {N : ℕ} [NeZero N] (g : Regime N) (m : Physical H)
  {z w : ℂ}

theorem height_order (deg : ∀ i, 3 ≤ H.degree i) (E : ℝ)
    {s t : ℝ} (ht : 0 < t) (hs : t ≤ s) :
    height m (point E s) / ((N:ℝ)*s) ≤ height m (point E t) / (N*t) := by
  have hN : 0 < (N:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hs' := ht.trans_le hs
  have hm : 0 ≤ height m (point E t) := max₀_nonneg _ _
  rw [div_le_div_iff₀ (by positivity) (by positivity),mul_left_comm,mul_left_comm _ (N:ℝ)]
  apply mul_le_mul_of_nonneg_left _ hN.le
  rw [← le_div_iff₀ ht]
  refine max₀_le (by positivity) fun i _ => ?_
  have hv := (div_le_div_iff₀ hs' ht).mp (m.vertex_monotone deg E ht hs i)
  have hp := m.vpos (point E s) (by simpa) i
  rw [abs_of_pos hp,le_div_iff₀ ht]
  exact hv.trans (mul_le_mul_of_nonneg_right
    ((le_abs_self _).trans (le_max₀ (fun i => |(m.vertex (point E t) i).im|) (Finset.mem_univ i))) hs'.le)

/-- P.order, vertical part for the actual physical height function. -/
theorem ordered (deg : ∀ i, 3 ≤ H.degree i) : Ordered g m := by
  intro E _ t s ht hs
  have ht' := g.d.hb.trans_le ht
  have hN : 0 < (N:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  unfold Regime.eps epsilon
  rw [point_im,point_im]
  exact mul_le_mul_of_nonneg_left (raw_vertical _ _ (mul_pos hN ht')
    (mul_le_mul_of_nonneg_left hs hN.le) (height_order m deg E ht' hs)
    (fun τ => norm_vertical _ τ ht' hs)) (pow_nonneg g.log_pos.le _)

omit [NeZero N] in
theorem dist_near (h : 10*‖z-w‖ ≤ z.im) (τ : ℝ) :
    ‖w-τ‖ ≤ 11/10*‖z-τ‖ := by
  have hv := (Complex.im_le_norm (z-τ))
  simp only [Complex.sub_im,Complex.ofReal_im,sub_zero] at hv
  have hx := norm_sub_le_norm_sub_add_norm_sub w z (τ:ℂ)
  rw [norm_sub_rev w z] at hx
  linarith

omit [NeZero N] in
theorem overlap_le {a b : ℂ} (ha : 0 < a.im) (hb : 0 < b.im) :
    2 * Tree.overlap a b ≤ a.im + b.im := by
  unfold Tree.overlap
  linarith only [sq_nonneg (Real.sqrt a.im - Real.sqrt b.im),
    Real.sq_sqrt ha.le, Real.sq_sqrt hb.le]

omit [NeZero N] in
theorem overlap_min (hz : 0 < z.im) (hw : 0 < w.im) :
    min z.im w.im ≤ Tree.overlap z w := by
  have ht := lt_min hz hw
  unfold Tree.overlap
  calc
    _ = Real.sqrt (min z.im w.im) * Real.sqrt (min z.im w.im) :=
      (Real.mul_self_sqrt ht.le).symm
    _ ≤ _ := mul_le_mul (Real.sqrt_le_sqrt (min_le_left ..))
      (Real.sqrt_le_sqrt (min_le_right ..)) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

omit [NeZero N] in
theorem height_near (deg : ∀ i, 3 ≤ H.degree i) (hz : 0 < z.im) (hw : 0 < w.im)
    (hd : 10 * ‖z-w‖ ≤ min z.im w.im) :
    height m z ≤ 6/5 * height m w := by
  have hr : ‖z-w‖ / Tree.overlap z w ≤ 1/10 := by
    rw [div_le_iff₀ (Tree.overlap_pos hz hw)]
    linarith [overlap_min hz hw]
  refine max_mul (by norm_num) fun i _ => ?_
  have ha := m.vpos z hz i
  have hb := m.vpos w hw i
  have hdif := (Complex.im_le_norm _).trans ((m.vertex_variation deg hz hw i).trans
    (mul_le_mul_of_nonneg_right hr (Tree.overlap_pos ha hb).le))
  rw [Complex.sub_im] at hdif
  rw [abs_of_pos ha,abs_of_pos hb]
  linarith only [hdif,overlap_le ha hb,hb]

theorem eps_near (deg : ∀ i, 3 ≤ H.degree i) (hz : g.d.All z) (hw : g.d.All w)
    (hd : 10 * ‖z-w‖ ≤ min z.im w.im) : g.eps m z ≤ 5/4 * g.eps m w := by
  have hN : 0 < (N:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hz' := g.d.hb.trans_le hz.2
  have hw' := g.d.hb.trans_le hw.2
  have h₁ := hd.trans (min_le_left ..)
  have h₂ := hd.trans (min_le_right ..)
  have hx := Complex.abs_im_le_norm (z-w)
  rw [Complex.sub_im,abs_le] at hx
  unfold Regime.eps epsilon
  rw [mul_left_comm (5/4:ℝ)]
  refine mul_le_mul_of_nonneg_left (raw_near g.B (mul_pos hN hz') (mul_pos hN hw') ?_ ?_
    (dist_near h₁) (max₀_nonneg ..) (height_near m deg hz' hw' hd) g.ht)
    (pow_nonneg g.log_pos.le _)
  · rw [mul_left_comm (11/10:ℝ)]; exact mul_le_mul_of_nonneg_left (by linarith) hN.le
  · rw [mul_left_comm (11/10:ℝ)]; exact mul_le_mul_of_nonneg_left (by linarith) hN.le

theorem envelope_near (deg : ∀ i, 3 ≤ H.degree i) (hz : g.d.All z) (hw : g.d.All w)
    (hd : 10 * ‖z-w‖ ≤ min z.im w.im) : g.envelope m z ≤ 2*g.envelope m w := by
  exact star_near _ (g.eps_pos m hz) (g.eps_pos m hw) (eps_near g m deg hz hw hd)
    (eps_near g m deg hw hz (by rw [norm_sub_rev,min_comm]; exact hd))
    (dist_near (hd.trans (min_le_left ..)))
end RandomLift.Local
