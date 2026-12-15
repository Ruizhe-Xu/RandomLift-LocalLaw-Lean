import RandomLift.Budget

/-!
# The power form of the local law

The logarithmic and tail inequalities used to enter the asymptotic regime
are explicit. The stability loss is applied to the actual edge and cusp
maxima, including when either set is empty.
-/

noncomputable section
namespace RandomLift.Scale

variable {u C n c : ℝ}

/-- Decay of the stability envelope costs a factor of three in the exponent. -/
theorem star_power (B : Bands) (z : ℂ) (hn : 1 ≤ n) (hc : 0 ≤ c)
    (hC : 1 ≤ C) (hu : 0 < u) (hub : u ≤ C * n ^ (-3*c)) :
    star B z u ≤ 3 * C * n ^ (-c) := by
  have hn' : 0 < n := by linarith
  have hC' : 0 < C := by linarith
  have he : u ≤ C * n ^ (-c) :=
    hub.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hn (by linarith)) hC'.le)
  have h (S : Finset ℝ) (a : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 2/3) :
      max₀ S (fun τ => amp u a ‖z - τ‖) ≤ C * n ^ (-c) := by
    refine max₀_le (by positivity) fun τ _ => (amp_le_pow hu ha (norm_nonneg _)).trans ?_
    apply (Real.rpow_le_rpow hu.le hub (by linarith : 0 ≤ 1 - a)).trans
    rw [Real.mul_rpow hC'.le (by positivity), ← Real.rpow_mul hn'.le]
    have hc' : C ^ (1-a) ≤ C := by
      simpa using Real.rpow_le_rpow_of_exponent_le hC (by linarith : 1-a ≤ 1)
    exact mul_le_mul hc' (Real.rpow_le_rpow_of_exponent_le hn
      (by nlinarith only [mul_le_mul_of_nonneg_left ha' hc])) (by positivity) hC'.le
  unfold star
  linarith only [he, h B.edges (1/2) (by norm_num) (by norm_num),
    h B.cusps (2/3) (by norm_num) (by norm_num)]

theorem power_exponent_pos {κ : ℝ} (hκ : 0 < κ) : 0 < min (κ/6) (1/15) :=
  lt_min (by positivity) (by norm_num)

/-- M.power. All logarithmic losses are absorbed at the indicated finite size.
The constant permits a non-unit coefficient in the exponential tail. -/
theorem power (B : Bands) (z : ℂ) {n N L κ s S t T : ℝ} {a : ℕ}
    (hn : 1 ≤ n) (hN : n ≤ N) (hκ : 0 < κ) (hL : 0 < L)
    (h₁ : L ^ (3*a) ≤ N ^ (κ/2)) (h₂ : L ^ (3*a) ≤ n ^ (3/10:ℝ))
    (hs : s ≤ S) (ht : 0 ≤ t) (hT : 0 ≤ T) (hTail : t ≤ T * N ^ (-κ)) :
    star B z (L^(3*a) * raw B z n s t) ≤
      3 * (T + Real.sqrt S + 3) * n ^ (-min (κ/6) (1/15):ℝ) := by
  have hn' : 0 < n := by linarith
  have hN' : 0 < N := hn'.trans_le hN
  have he := raw_pos B z hn' ht s
  have hC : 1 ≤ T + Real.sqrt S + 3 := by linarith [Real.sqrt_nonneg S]
  apply star_power B z hn (power_exponent_pos hκ).le hC (mul_pos (by positivity) he)
  let b := -3 * min (κ/6) (1/15)
  have htail : L^(3*a) * t ≤ T * n ^ b := by
    calc
      _ ≤ N ^ (κ/2) * (T * N ^ (-κ)) := mul_le_mul h₁ hTail ht (by positivity)
      _ = T * N ^ (κ/2 + -κ) := by rw [Real.rpow_add hN']; ring
      _ ≤ T * n ^ (κ/2 + -κ) := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos hn' hN (by linarith)) hT
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn
        (by unfold b; linarith [min_le_left (κ/6) (1/15 : ℝ)])) hT
  have hhalf : L^(3*a) * n ^ (-(1/2):ℝ) ≤ n ^ b := by
    apply (mul_le_mul_of_nonneg_right h₂ (by positivity : 0 ≤ n ^ (-(1/2):ℝ))).trans
    rw [← Real.rpow_add hn']
    apply Real.rpow_le_rpow_of_exponent_le hn
    unfold b
    linarith [min_le_right (κ/6) (1/15:ℝ)]
  have hr : Real.sqrt (s/n) ≤ Real.sqrt S * n ^ (-(1/2):ℝ) := by
    rw [Real.sqrt_div' s hn'.le, Real.sqrt_eq_rpow n, div_eq_mul_inv, Real.rpow_neg hn'.le]
    exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hs) (by positivity)
  have hi : 1/n ≤ n ^ (-(1/2):ℝ) := by
    rw [one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hn (by norm_num)
  have hraw : raw B z n s t ≤ t + (Real.sqrt S + 3) * n ^ (-(1/2):ℝ) := by
    linarith only [hr, hi, raw_upper B z hn s t]
  apply (mul_le_mul_of_nonneg_left hraw (by positivity : 0 ≤ L^(3*a))).trans
  change _ ≤ (T + Real.sqrt S + 3) * n ^ b
  linarith only [htail, mul_le_mul_of_nonneg_left hhalf
    (by positivity : 0 ≤ Real.sqrt S + 3)]

end RandomLift.Scale
end
