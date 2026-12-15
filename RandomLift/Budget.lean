import RandomLift.Scale
import Mathlib.Tactic.GCongr

noncomputable section
open Finset
namespace RandomLift.Scale

variable {u a n d θ s t L : ℝ} {B : Bands} {z : ℂ}

theorem max_mul {ι : Type*} {S : Finset ι} {f g : ι → ℝ} {c : ℝ}
    (hc : 0 ≤ c) (h : ∀ i ∈ S, f i ≤ c * g i) :
    max₀ S f ≤ c * max₀ S g := by
  refine max₀_le (mul_nonneg hc (max₀_nonneg ..)) ?_
  exact fun i hi => (h i hi).trans (mul_le_mul_of_nonneg_left (le_max₀ g hi) hc)

/-- The stability envelope is uniformly sublinear under a downward rescaling. -/
theorem star_gain (B : Bands) (z : ℂ) (hu : 0 < u) (ht : 0 < θ) (ht' : θ ≤ 1) :
    star B z (θ*u) ≤ θ ^ (1/3:ℝ) * star B z u := by
  have hθ : θ ≤ θ ^ (1/3:ℝ) := by
    simpa using Real.rpow_le_rpow_of_exponent_ge ht ht' (by norm_num : (1/3:ℝ) ≤ 1)
  unfold star
  rw [mul_add, mul_add]
  refine add_le_add (add_le_add (mul_le_mul_of_nonneg_right hθ hu.le) ?_) ?_
  · exact max_mul (by positivity) fun _ _ =>
      amp_gain hu ht ht' (by norm_num) (by norm_num) (norm_nonneg _)
  · exact max_mul (by positivity) fun _ _ =>
      amp_gain hu ht ht' (by norm_num) (by norm_num) (norm_nonneg _)

theorem raw_lower (B : Bands) (z : ℂ) (n s t : ℝ) :
    t + Real.sqrt (s/n) + 1/n ≤ raw B z n s t :=
  (le_add_of_nonneg_right (max₀_nonneg _ _)).trans (le_add_of_nonneg_right (max₀_nonneg _ _))

theorem raw_pos (B : Bands) (z : ℂ) (hn : 0 < n) (ht : 0 ≤ t) (s : ℝ) :
    0 < raw B z n s t :=
  lt_of_lt_of_le (by positivity) (raw_lower B z n s t)

theorem raw_upper (B : Bands) (z : ℂ) (hn : 1 ≤ n) (s t : ℝ) :
    raw B z n s t ≤ t + Real.sqrt (s/n) + 1/n + 2 * n ^ (-(1/2):ℝ) := by
  have hp : 0 < n := by linarith
  have h (S : Finset ℝ) (a : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1) :
      max₀ S (fun τ => correction n a ‖z-τ‖) ≤ n ^ (-(1/2):ℝ) := by
    refine max₀_le (by positivity) fun τ _ => (correction_le hp ha (norm_nonneg _)).trans ?_
    apply Real.rpow_le_rpow_of_exponent_le hn
    apply (div_le_iff₀ (by positivity : 0 < 1+a)).2
    linarith
  unfold raw
  linarith only [h B.edges (1/2) (by norm_num) (by norm_num),
    h B.cusps (2/3) (by norm_num) (by norm_num)]

theorem star_numeric {u : ℝ} (hu : 0 < u) (h : u ≤ 1) (S : Finset ℝ)
    (z : ℂ) (ha : 0 ≤ a) (ha' : a ≤ 1) :
    max₀ S (fun τ => amp u a ‖z-τ‖) ≤ 1 := by
  refine max₀_le (by norm_num) fun τ _ => (amp_le_pow hu ha (norm_nonneg _)).trans ?_
  simpa using Real.rpow_le_rpow_of_exponent_ge hu h (sub_nonneg.mpr ha')

/-- A consequence of P.cross involving the exact maximum over each exceptional set. -/
theorem amplified_over_n (S : Finset ℝ) (z : ℂ) (hn : 0 < n) (hu : 0 < u)
    (ha : 0 ≤ a) (ha' : a ≤ 1) {e : ℝ}
    (hs : max₀ S (fun τ => correction n a ‖z-τ‖) ≤ e) (heu : e ≤ u) :
    max₀ S (fun τ => amp u a ‖z-τ‖) / n ≤ 4 * e * u := by
  have he : 0 ≤ e := (max₀_nonneg ..).trans hs
  apply (div_le_iff₀ hn).2
  refine max₀_le (by positivity) fun τ hτ => ?_
  have ht : correction n a ‖z-τ‖ ≤ e := (le_max₀ _ hτ).trans hs
  have hx := (cross hn ha ha' (norm_nonneg (z-τ)) hu (ht.trans heu)).trans
    (mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 4))
  apply (div_le_iff₀ hn).mp
  calc
    _ = (1/n) / (u+‖z-τ‖)^a * u := by unfold amp; ring
    _ ≤ 4 * e * u := mul_le_mul_of_nonneg_right hx hu.le

/-- Ward budget for the exact epsilon, epsilon-star and raw errors. -/
theorem ward_budget (hn : 0 < n) (ht : 0 ≤ t) (hs : 0 ≤ s)
    (hu : raw B z n s t ≤ u) :
    (s + star B z u + u) / n ≤ 11 * raw B z n s t * u := by
  let e := raw B z n s t
  have he : 0 < e := raw_pos B z hn ht s
  have hu' : 0 < u := he.trans_le hu
  have h₁ := max₀_nonneg B.edges (fun τ => correction n (1/2) ‖z-τ‖)
  have h₂ := max₀_nonneg B.cusps (fun τ => correction n (2/3) ‖z-τ‖)
  have h₃ : 0 ≤ t + Real.sqrt (s/n) + 1/n := by positivity
  have h₄ : max₀ B.edges (fun τ => correction n (1/2) ‖z-τ‖) ≤ e := by
    unfold e raw; linarith only [h₂, h₃]
  have h₅ : max₀ B.cusps (fun τ => correction n (2/3) ‖z-τ‖) ≤ e := by
    unfold e raw; linarith only [h₁, h₃]
  have h₆ := amplified_over_n B.edges z hn hu' (by norm_num) (by norm_num) h₄ hu
  have h₇ := amplified_over_n B.cusps z hn hu' (by norm_num) (by norm_num) h₅ hu
  have hraw : t + Real.sqrt (s/n) + 1/n ≤ e := raw_lower B z n s t
  have h₈ : u / n ≤ e * u := by
    rw [show u / n = (1/n)*u by ring]
    exact mul_le_mul_of_nonneg_right
      (by linarith [Real.sqrt_nonneg (s/n)] : 1/n ≤ e) hu'.le
  have h₉ : s / n ≤ e * u := by
    have hs' : Real.sqrt (s/n) ≤ e := by linarith [one_div_pos.mpr hn]
    rw [← Real.mul_self_sqrt (div_nonneg hs hn.le)]
    exact mul_le_mul hs' (hs'.trans hu) (Real.sqrt_nonneg _) he.le
  change (s + star B z u + u) / n ≤ 11 * e * u
  unfold star
  simp only [add_div]
  linarith only [h₆,h₇,h₈,h₉]

/-- The logarithmic saving used by both rematching arguments.
Here L ≥ 1 and a ≥ 12, and the constant 4 dominates √11. -/
theorem phi_bound {k : ℕ} (hk : 12 ≤ k) (hL : 1 ≤ L)
    (hn : 0 < n) (ht : 0 ≤ t) (hs : 0 ≤ s)
    (hu : u = L ^ (3*k) * raw B z n s t) :
    phi L k s n u (star B z u) ≤ 4 * u / L^5 := by
  have hLp : 0 < L := by linarith
  have he := raw_pos B z hn ht s
  have hub : raw B z n s t ≤ u := hu.symm ▸ le_mul_of_one_le_left he.le (one_le_pow₀ hL)
  have hu' := he.trans_le hub
  have hwb := ward_budget hn ht hs hub
  have hpow : L ^ (2*(k+1) + 10) ≤ L ^ (3*k) :=
    pow_le_pow_right₀ hL (by omega)
  have hstar : 0 ≤ star B z u := hu'.le.trans (star_lower ..)
  have hph : 0 ≤ phi L k s n u (star B z u) := by unfold phi; positivity
  apply le_of_sq_le_sq _ (by positivity)
  rw [phi, mul_pow, Real.sq_sqrt (by positivity), div_pow, ← pow_mul, ← pow_mul]
  apply (le_div_iff₀ (by positivity)).mpr
  have hη : 0 ≤ (s + star B z u + u) / n := by positivity
  calc
    _ = L ^ (2*(k+1)+10) * ((s + star B z u + u) / n) := by
      rw [pow_add, mul_comm 2 (k+1)]; ring
    _ ≤ L ^ (3*k) * (11 * raw B z n s t * u) :=
      mul_le_mul hpow hwb hη (by positivity)
    _ = 11 * u^2 := by nth_rw 2 [hu]; rw [hu]; ring
    _ ≤ (4*u)^2 := by nlinarith [sq_nonneg u]

end RandomLift.Scale
