import RandomLift.Full.Stability

/-! Monotonicity and finite-ratio bounds for the actual scales of the paper. -/
noncomputable section
namespace RandomLift.Scale
open Continuation
variable {n k a d e u v : ℝ}

theorem correction_alt (hn : 0 < n) (ha : 0 ≤ a) (hd : 0 ≤ d) :
    correction n a d = cutoff n a * (cutoff n a / (cutoff n a + d)) ^ a := by
  have hc := cutoff_pos hn a
  rw [correction, ← cutoff_eq hn ha, Real.div_rpow hc.le (by positivity),mul_div_assoc]

theorem correction_mono (hn : 0 < n) (hnk : n ≤ k) (ha : 0 ≤ a) (hd : 0 ≤ d) (he : d ≤ e) :
    correction k a e ≤ correction n a d := by
  have hk := hn.trans_le hnk
  have hc := cutoff_pos hn a
  have hc' := cutoff_pos hk a
  have he' := hd.trans he
  have h : cutoff k a ≤ cutoff n a :=
    Real.rpow_le_rpow_of_nonpos hn hnk (div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity))
  rw [correction_alt hn ha hd,correction_alt hk ha he']
  refine mul_le_mul h (Real.rpow_le_rpow (by positivity) ?_ ha) (by positivity) hc.le
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul h he hd hc.le]

theorem norm_vertical (E τ : ℝ) {t s : ℝ} (ht : 0 < t) (hs : t ≤ s) :
    ‖point E t - τ‖ ≤ ‖point E s - τ‖ := by
  simp only [Complex.norm_eq_sqrt_sq_add_sq,Complex.sub_re,Complex.sub_im,point_im,point_re,
    Complex.ofReal_im,sub_zero]
  exact Real.sqrt_le_sqrt (add_le_add le_rfl (pow_le_pow_left₀ ht.le hs 2))

theorem raw_vertical {z w : ℂ} (B : Bands) (tail : ℝ) (hn : 0 < n)
    (hnk : n ≤ k) (hs : v/k ≤ u/n) (hd : ∀ τ : ℝ, ‖z-τ‖ ≤ ‖w-τ‖) :
    raw B w k v tail ≤ raw B z n u tail := by
  have h (S : Finset ℝ) (a : ℝ) (ha : 0 ≤ a) :
      max₀ S (fun τ => correction k a ‖w-τ‖) ≤ max₀ S (fun τ => correction n a ‖z-τ‖) := by
    refine max₀_le (max₀_nonneg ..) fun τ hτ => ?_
    exact (correction_mono hn hnk ha (norm_nonneg _) (hd τ)).trans (le_max₀ (fun t : ℝ => correction n a ‖z-t‖) hτ)
  exact add_le_add (add_le_add (add_le_add (add_le_add le_rfl (Real.sqrt_le_sqrt hs))
    (one_div_le_one_div_of_le hn hnk)) (h _ _ (by norm_num))) (h _ _ (by norm_num))

/-- Multiplicative perturbation of a fraction with a fractional power
in its denominator. -/
theorem ratio_bound {A B K : ℝ} (hK : 1 ≤ K) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hA : 0 < A) (hB : 0 < B) (hAB : B ≤ K*A) (hv : 0 ≤ v) (hu : u ≤ K*v) :
    u/A^a ≤ K^2*(v/B^a) := by
  have hk : 0 < K := by linarith
  have hx : B^a ≤ K*A^a := by
    refine (Real.rpow_le_rpow hB.le hAB ha).trans ?_
    rw [Real.mul_rpow hk.le hA.le]
    exact mul_le_mul_of_nonneg_right
      (by simpa using Real.rpow_le_rpow_of_exponent_le hK ha') (by positivity)
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  exact (mul_le_mul hu hx (by positivity) (by positivity)).trans_eq (by ring)

theorem correction_near (hn : 0 < n) (hk : 0 < k)
    (h₁ : k ≤ (11/10)*n) (h₂ : n ≤ (11/10)*k) (hd : 0 ≤ d) (he : 0 ≤ e)
    (hr : e ≤ (11/10)*d) (ha : 0 ≤ a) (ha' : a ≤ 1) :
    correction n a d ≤ (5/4)*correction k a e := by
  have hcut : cutoff k a ≤ (11/10) * cutoff n a := by
    have hs : -1 ≤ -1/(1+a) := by rw [le_div_iff₀ (by positivity)]; linarith
    have h := Real.rpow_le_rpow_of_nonpos hn h₂ (show -1/(1+a) ≤ 0 from
      div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity))
    rw [Real.mul_rpow (by norm_num) hk.le] at h
    have hb := Real.rpow_le_rpow_of_exponent_le (show (1:ℝ) ≤ 11/10 by norm_num) hs
    rw [Real.rpow_neg_one] at hb
    have hkk := (cutoff_pos hk a).le
    unfold cutoff at *
    norm_num only [inv_div] at hb
    linarith only [h,mul_le_mul_of_nonneg_right hb hkk]
  have hcn := cutoff_pos hn a
  have hck := cutoff_pos hk a
  have inv : 1/n ≤ 11/10 * (1/k) := by
    rw [← mul_div_assoc,div_le_div_iff₀ hn hk]; linarith
  unfold correction
  refine (ratio_bound (B := cutoff k a + e) (by norm_num : (1:ℝ) ≤ 11/10) ha ha' (by positivity)
    (by positivity) (by linarith only [hcut,hr]) (by positivity) inv).trans ?_
  exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

theorem star_near (B : Bands) {z w : ℂ} (hu : 0 < u) (hv : 0 < v)
    (h₁ : u ≤ 5/4*v) (h₂ : v ≤ 5/4*u)
    (hr : ∀ τ : ℝ, ‖w-τ‖ ≤ 11/10 * ‖z-τ‖) :
    star B z u ≤ 2 * star B w v := by
  have h (S : Finset ℝ) (a : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1) :
      max₀ S (fun τ => amp u a ‖z-τ‖) ≤ 2*max₀ S (fun τ => amp v a ‖w-τ‖) := by
    refine max_mul (by norm_num) fun τ _ => ?_
    unfold amp
    refine (ratio_bound (B := v+‖w-τ‖) (by norm_num : (1:ℝ) ≤ 5/4) ha ha' (by positivity) (by positivity)
      (by linarith only [hr τ,norm_nonneg (z-τ),h₂]) hv.le h₁).trans ?_
    exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  unfold star
  rw [mul_add,mul_add]
  exact add_le_add (add_le_add (by linarith) (h _ _ (by norm_num) (by norm_num)))
    (h _ _ (by norm_num) (by norm_num))

theorem raw_near (B : Bands) {z w : ℂ} (hn : 0 < n) (hk : 0 < k)
    (h₁ : k ≤ (11/10)*n) (h₂ : n ≤ (11/10)*k)
    (hr : ∀ τ : ℝ, ‖w-τ‖ ≤ 11/10 * ‖z-τ‖) (hv : 0 ≤ v)
    (hu : u ≤ 6/5*v) {t : ℝ} (ht : 0 ≤ t) :
    raw B z n u t ≤ (5/4) * raw B w k v t := by
  have h (S : Finset ℝ) (a : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1) :
      max₀ S (fun τ => correction n a ‖z-τ‖) ≤ (5/4)*max₀ S (fun τ => correction k a ‖w-τ‖) :=
    max_mul (by norm_num) fun τ _ => correction_near hn hk h₁ h₂
      (norm_nonneg _) (norm_nonneg _) (hr τ) ha ha'
  have hi : 1/n ≤ 5/4*(1/k) := by
    rw [← mul_div_assoc,div_le_div_iff₀ hn hk]; linarith
  have hs : Real.sqrt (u/n) ≤ 5/4*Real.sqrt (v/k) := by
    rw [Real.sqrt_le_iff, mul_pow, Real.sq_sqrt (by positivity), ← mul_div_assoc,
      div_le_div_iff₀ hn hk]
    exact ⟨by positivity, by linarith only [mul_le_mul hu h₁ hk.le (by positivity), mul_nonneg hv hn.le]⟩
  unfold raw
  rw [mul_add,mul_add,mul_add,mul_add]
  exact add_le_add (add_le_add (add_le_add (add_le_add (by linarith) hs) hi)
    (h _ _ (by norm_num) (by norm_num))) (h _ _ (by norm_num) (by norm_num))

end RandomLift.Scale
