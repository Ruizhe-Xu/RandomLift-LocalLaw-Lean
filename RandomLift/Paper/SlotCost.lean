import RandomLift.Paper.GroupCost

/-! Numerical estimates for the Schur remainder, with a polylogarithmic
number of boundary slots. -/
noncomputable section
namespace RandomLift.Green
open Boundary Local
variable {K L e μ C ε φ u v w : ℝ}

theorem growth_order {a : ℕ} (hl : 1 ≤ L) (ha : 4 ≤ a)
    (hm : 1 ≤ μ) (hm' : μ^2 ≤ L^a) (he : 0 < e)
    (he' : e ≤ K/L^(2*a)) :
    μ^3 * e ≤ K / L^2 := by
  have hl' : 0 < L := zero_lt_one.trans_le hl
  have hm₀ : 0 < μ := zero_lt_one.trans_le hm
  have h₁ : μ * L^2 ≤ L^a := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,← pow_mul,← pow_mul]
    refine (mul_le_mul hm' (pow_le_pow_right₀ hl (by omega : 2*2 ≤ a))
      (by positivity) (by positivity)).trans ?_
    rw [← pow_add, mul_two]
  rw [le_div_iff₀ (by positivity)]
  have hh : μ^3*L^2 ≤ L^(2*a) := by
    rw [two_mul,pow_add]
    exact le_trans (le_of_eq (by ring : μ^3*L^2 = μ^2*(μ*L^2)))
      (mul_le_mul hm' h₁ (by positivity) (by positivity))
  linarith only [mul_le_mul_of_nonneg_right hh he.le,
    (le_div_iff₀ (by positivity : 0 < L^(2*a))).mp he']

theorem remainder (hk : 1 ≤ K) (hl : 16384*K^10 ≤ L) (hm : 1 ≤ μ) (he : 0 < e)
    (hg : μ^3*e ≤ K/L^2)
    (hc : 0 ≤ C) (hC : C ≤ K)
    (hε : 0 ≤ ε) (hε' : ε ≤ K*μ*e)
    (hφ : 0 ≤ φ) (hφ' : φ ≤ K*e/L^2)
    (hu : 0 ≤ u) (hu' : u ≤ K*μ)
    (_hv : 0 ≤ v) (hv' : v ≤ K)
    (hw : 0 ≤ w) (hw' : w ≤ K) :
    u * size (2*C) ε φ ≤ 1/2 ∧ leadingError (2*C) ε φ u v w ≤ e/L/16 := by
  have hK : 0 < K := zero_lt_one.trans_le hk
  have hμ : 0 < μ := zero_lt_one.trans_le hm
  have hL : 1 ≤ L := by linarith [one_le_pow₀ hk (n := 10)]
  have hp := zero_lt_one.trans_le hL
  have hf : φ ≤ K*μ*e := by
    refine hφ'.trans ((div_le_self (by positivity) (one_le_pow₀ hL)).trans ?_)
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hK.le hm) he.le
  have hsum : ε+φ ≤ 2*K*μ*e := by linarith
  have hsize : size (2*C) ε φ ≤ 16*K^3*μ*e := by
    unfold size
    calc
      _ ≤ 2*(2*K)^2*(2*K*μ*e) := by gcongr
      _ = _ := by ring
  have hs : 0 ≤ size (2*C) ε φ := by unfold size; positivity
  have hs' : 0 ≤ effectiveError (2*C) ε φ := by unfold effectiveError; positivity
  constructor
  · calc
      _ ≤ (K*μ)*(16*K^3*μ*e) := mul_le_mul hu' hsize hs (by positivity)
      _ = 16*K^4*(μ^2*e) := by ring
      _ ≤ 16*K^4*(K/L^2) := by
        exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ hm (by decide : 2 ≤ 3)) he.le).trans hg) (by positivity)
      _ ≤ _ := by
        rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
        linarith only [hl, pow_le_pow_right₀ hk (by decide : 5 ≤ 10),
          le_self_pow₀ hL (by decide : 2 ≠ 0),one_le_pow₀ hk (n := 5)]
  have hEff : effectiveError (2*C) ε φ ≤
      80*K^5*μ^2*e^2 + 4*K^3*e/L^2 := by
    unfold effectiveError
    calc
      _ ≤ 2*(2*K)^3*(2*K*μ*e)^2 + (2*K)^2*(K*e/L^2) +
          2*(2*K)^3*(K*μ*e)^2 := by gcongr
      _ = _ := by ring
  have h₁ : μ^2*e ≤ K/L^2 :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hm (by decide : 2 ≤ 3)) he.le).trans hg
  calc
    _ ≤ K*(2*(K*μ)*(16*K^3*μ*e)^2 + (80*K^5*μ^2*e^2 + 4*K^3*e/L^2))*K := by
      unfold leadingError
      gcongr
    _ = 512*K^9*e*(μ^3*e) + 80*K^7*e*(μ^2*e) + 4*K^5*e/L^2 := by ring
    _ ≤ 512*K^9*e*(K/L^2) + 80*K^7*e*(K/L^2) + 4*K^5*e/L^2 := by gcongr
    _ = (512*K^10+80*K^8+4*K^5)*e/L^2 := by ring
    _ ≤ _ := by
      have hcost : 512*K^10+80*K^8+4*K^5 ≤ L/16 := by
        linarith only [hl,pow_le_pow_right₀ hk (by decide : 8 ≤ 10),
          pow_le_pow_right₀ hk (by decide : 5 ≤ 10),one_le_pow₀ hk (n := 10)]
      rw [div_div,div_le_div_iff₀ (by positivity) (by positivity)]
      linarith only [mul_le_mul_of_nonneg_right hcost (show 0 ≤ e*L by positivity)]

end RandomLift.Green
