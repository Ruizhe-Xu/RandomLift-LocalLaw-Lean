import RandomLift.Paper.Drawings

/-! Parameters for the permutation test. This calculation includes the loss
for the two vertices, both base walks, and the oriented count vector. -/
noncomputable section
open Filter Finset
namespace RandomLift.Green
open Local

def fixedCut (L : ℝ) := ⌈L^2⌉₊
def rowSize (K L : ℝ) := K/L^3
def rowVariance (K L e : ℝ) := (rowSize K L)^2*K*(K*e)^2

variable {K L e : ℝ} {q : ℕ}

theorem exp_cost (hk : 0 < K) (hl : 0 < L) (he : 0 < e) :
    -(e/L/16)^2/(4*rowVariance K L e) = -(L^4/(1024*K^5)) := by
  unfold rowVariance rowSize
  field_simp
  ring

theorem exp_small {D : ℕ} (hd : 3 ≤ D) (hk : 0 < K) (q : ℕ) :
    ∀ᶠ N : ℕ in atTop,
      8 * Real.exp (-(lengthScale D N ^ 4 / (1024*K^5))) ≤ 1/(N:ℝ)^q := by
  let b : ℝ := (D-1:ℕ)
  have hb : 1 < b := branching_gt hd
  have hb' := Real.log_pos hb
  filter_upwards [eventually_ge_atTop 8,
    (lengthScale_growth hd).eventually (eventually_ge_atTop (1:ℝ)),
    (lengthScale_growth hd).eventually
      (eventually_ge_atTop ((q+1:ℝ)*Real.log b*(1024*K^5)))] with N hN hL hK
  let l := lengthScale D N
  have hn : (8:ℝ) ≤ N := by exact_mod_cast hN
  have hp : 0 < (N:ℝ) := by linarith
  have hl : l * Real.log b = Real.log N := by
    exact div_mul_cancel₀ _ hb'.ne'
  have hx : Real.log N * (q+1:ℝ) ≤ l^4/(1024*K^5) := by
    rw [← hl,le_div_iff₀ (by positivity)]
    have h₁ : (q+1:ℝ)*Real.log b*(1024*K^5) ≤ l := hK
    have h₂ : l^2 ≤ l^4 := pow_le_pow_right₀ hL (by decide)
    linarith only [h₂,mul_le_mul_of_nonneg_left h₁ (zero_le_one.trans hL)]
  have h : (N:ℝ)^(q+1) ≤ Real.exp (l^4/(1024*K^5)) := by
    rw [← Real.rpow_natCast,Real.rpow_def_of_pos hp]
    push_cast
    exact Real.exp_le_exp.mpr hx
  rw [Real.exp_neg,← one_div]
  exact (mul_le_mul hn (one_div_le_one_div_of_le (pow_pos hp _) h)
    (by positivity) hp.le).trans_eq (by rw [pow_succ]; field_simp; ring)

theorem group_tail (D q : ℕ) (hd : 3 ≤ D) (hk : 0 < K) :
    ∀ᶠ N : ℕ in atTop, ∀ e : ℝ, 0 < e →
      let L := lengthScale D N
      4*Real.exp (-(e/L/16)^2/(4*rowVariance K L e)) +
        1/((fixedCut L).factorial:ℝ) ≤ 1/(N:ℝ)^q := by
  filter_upwards [exp_small hd hk q, residual_tail hd 1 q,
    (lengthScale_growth hd).eventually (eventually_gt_atTop (0:ℝ)),
    eventually_ge_atTop 1] with N h₁ h₂ h₃ hn e he
  have hp : 1 ≤ (N:ℝ) := by exact_mod_cast hn
  have h₄ : 1/(N:ℝ)^(q+2) ≤ 1/(N:ℝ)^q :=
    one_div_le_one_div_of_le (pow_pos (zero_lt_one.trans_le hp) _)
      (pow_le_pow_right₀ hp (by omega))
  norm_num only [Nat.cast_one,one_pow,one_mul] at h₂
  dsimp only [fixedCut]
  rw [exp_cost hk h₃ he]
  linarith only [h₁,h₂,h₄]

theorem fixed_factor (hl : 1 ≤ L) : (fixedCut L:ℝ) ≤ 2*L^2 := by
  have ht : 1 ≤ L^2 := one_le_pow₀ hl
  exact (Nat.ceil_lt_add_one (sq_nonneg L)).le.trans (by linarith)

/-- A deterministic tolerance for the five terms of the slot equation.
The remaining half of the final tolerance is reserved for freezing. -/
theorem iteration_cost (hk : 1 ≤ K) (hl : 128*K^3 ≤ L) (he : 0 < e)
    {r d u : ℝ} (hr : r ≤ e/L/16) (hd : d ≤ K*e/L^3) (hu : u ≤ e/L/16) :
    e/L/16 + K*d + (fixedCut L : ℝ)^2 * (rowSize K L)^2 * (K*e) + u + r ≤ e/L/2 := by
  have hk' : 0 < K := zero_lt_one.trans_le hk
  have hk3 : 1 ≤ K^3 := one_le_pow₀ hk
  have hl' : 1 ≤ L := by linarith
  have hp : 0 < L := zero_lt_one.trans_le hl'
  have hx : (4*K)^2 ≤ L^2 := pow_le_pow_left₀ (by positivity)
    (by linarith only [hl,hk3,le_self_pow₀ hk (by decide : 3 ≠ 0)]) _
  have h₁ : K*d ≤ e/L/16 := by
    refine (mul_le_mul_of_nonneg_left hd hk'.le).trans ?_
    rw [← mul_div_assoc,div_div,div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right hx (show 0 ≤ e*L by positivity)]
  have h₂ : (fixedCut L:ℝ)^2*(rowSize K L)^2*(K*e) ≤ e/L/16 := by
    calc
      _ ≤ (2*L^2)^2*(rowSize K L)^2*(K*e) := by
        gcongr; exact fixed_factor hl'
      _ = (4*K^3*e) / L^2 := by unfold rowSize; field_simp; ring
      _ ≤ _ := by
        rw [div_div,div_le_div_iff₀ (by positivity) (by positivity)]
        linarith only [mul_le_mul_of_nonneg_right (show 64*K^3 ≤ L by linarith)
          (show 0 ≤ e*L by positivity)]
  linarith only [h₁,h₂,hr,hu,show 0 ≤ e/L by positivity]
end RandomLift.Green
