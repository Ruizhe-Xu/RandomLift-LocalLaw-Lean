import RandomLift.Full.Parameters

/-! P.size. The logarithmic collar and the integral sample budgets. -/

noncomputable section
open Filter

namespace RandomLift.Local

def collarRadius (D : ℕ) (L C : ℝ) : ℕ :=
  ⌈C * Real.logb ((D-1:ℕ):ℝ) L⌉₊

variable {D N a : ℕ} {γ β C L K : ℝ}

private theorem collar_power {b : ℝ} (hb : 1 < b) (hL : 0 < L) (hβ : 0 < β) (C : ℝ) :
    β ^ (C*Real.logb b L) = L ^ (C*Real.logb b β) := by
  have hp := zero_lt_one.trans hb
  calc
    _ = (b ^ Real.logb b β) ^ (C*Real.logb b L) := by rw [Real.rpow_logb hp hb.ne' hβ]
    _ = (b ^ Real.logb b L) ^ (C*Real.logb b β) := by
      rw [← Real.rpow_mul hp.le,← Real.rpow_mul hp.le]
      congr 1
      ring
    _ = _ := by rw [Real.rpow_logb hp hb.ne' hL]

theorem collar_bounds (hd : 3 ≤ D) (hL : 1 < L) (hβ : 0 < β) (hβ' : β < 1)
    (hC : 3 / (-Real.logb ((D-1:ℕ):ℝ) β) ≤ C) :
    let ℓ := collarRadius D L C
    1 ≤ ℓ ∧ β^ℓ ≤ 1/L^3 ∧ ((D-1:ℕ):ℝ)^(ℓ+1) ≤ ((D-1:ℕ):ℝ)^2 * L^C := by
  let b : ℝ := ((D-1:ℕ):ℝ)
  have hb : 1 < b := branching_gt hd
  have hb' := zero_lt_one.trans hb
  have hp := zero_lt_one.trans hL
  have hlog : 0 < -Real.logb b β := neg_pos.mpr (Real.logb_neg hb hβ hβ')
  have hC' : 0 < C := (div_pos (by norm_num : (0:ℝ) < 3) hlog).trans_le hC
  have hlen := mul_pos hC' (Real.logb_pos hb hL)
  refine ⟨Nat.ceil_pos.mpr hlen,?_,?_⟩
  · rw [← Real.rpow_natCast]
    apply (Real.rpow_le_rpow_of_exponent_ge hβ hβ'.le (Nat.le_ceil (C*Real.logb b L))).trans
    rw [collar_power hb hp hβ,one_div,← Real.rpow_natCast,← Real.rpow_neg hp.le]
    apply Real.rpow_le_rpow_of_exponent_le hL.le
    push_cast
    linarith only [(div_le_iff₀ hlog).mp hC]
  · have hceil : ((collarRadius D L C + 1 : ℕ):ℝ) ≤ 2 + Real.logb b L*C := by
      rw [Nat.cast_add,Nat.cast_one]
      change ((⌈C*Real.logb b L⌉₊ : ℕ):ℝ) + 1 ≤ _
      linarith only [Nat.ceil_lt_add_one hlen.le]
    rw [← Real.rpow_natCast]
    apply (Real.rpow_le_rpow_of_exponent_le hb.le hceil).trans
    rw [Real.rpow_add hb',Real.rpow_two,Real.rpow_mul hb'.le,Real.rpow_logb hb' hb.ne' hp]

theorem collar_fits (hd : 3 ≤ D) (hγ : 0 < γ) (hC : 0 < C) :
    ∀ᶠ N : ℕ in atTop, 4*collarRadius D (lengthScale D N) C ≤ localRadius D N γ := by
  let b : ℝ := ((D-1:ℕ):ℝ)
  have hb : 1 < b := branching_gt hd
  have hb' := Real.log_pos hb
  have ho := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<1)).bound
    (by positivity : 0 < γ*Real.log b/(1600*C))
  filter_upwards [(lengthScale_growth hd).eventually ho,
    (lengthScale_growth hd).eventually (eventually_ge_atTop (1600/γ)),
    (lengthScale_growth hd).eventually (eventually_gt_atTop 1)] with N h hn hL
  let L := lengthScale D N
  have hp : 0 < L := zero_lt_one.trans hL
  have hlog : Real.log L ≤ γ*Real.log b/(1600*C)*L := by
    simp only [Real.norm_eq_abs,Real.rpow_one,abs_of_pos (zero_lt_one.trans hL)] at h
    exact (le_abs_self _).trans h
  have hu : C * Real.logb b L ≤ γ*L/1600 := by
    rw [Real.logb]
    apply (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hlog hb'.le) hC.le).trans
    exact le_of_eq (by field_simp; ring)
  rw [localRadius_floor]
  apply Nat.le_floor
  rw [Nat.cast_mul]
  change ((4:ℕ):ℝ)*((⌈C*Real.logb b L⌉₊:ℕ):ℝ) ≤ L * γ / 200
  push_cast
  have hlen := mul_pos hC (Real.logb_pos hb hL)
  linarith only [(div_le_iff₀ hγ).mp hn,hu,Nat.ceil_lt_add_one hlen.le]

theorem small_sample (hL : 4 ≤ L) (ha : 12 ≤ a) :
    ((2*⌈L^6⌉₊ : ℕ):ℝ) ≤ L^a := by
  have hp : 1 ≤ L := by linarith
  have hp' := zero_lt_one.trans_le hp
  have hs : 1 ≤ L^6 := one_le_pow₀ hp
  have hceil := Nat.ceil_lt_add_one (by positivity : 0 ≤ L^6)
  rw [Nat.cast_mul,Nat.cast_ofNat]
  apply le_trans _ (pow_le_pow_right₀ hp (show 7 ≤ a by omega))
  rw [show L^7 = L^6*L from pow_succ _ 6]
  linarith only [hceil,hs,mul_le_mul_of_nonneg_left hL (by positivity : 0 ≤ L^6)]

private theorem budget_real {m μ : ℕ} {W : ℝ} (hL : 1 ≤ L) (hW : 0 ≤ W)
    (ha : 2*C+5 ≤ (a:ℝ)) (ha' : C+12 ≤ (a:ℝ)) (hbig : 5*W+2*W^2 ≤ L)
    (hm : ((m+μ:ℕ):ℝ) ≤ W*L^(C+1)) :
    let k := ⌈max (μ:ℝ) (L^8)⌉₊
    ((m + 2*μ*k:ℕ):ℝ) ≤ L^a := by
  let k := ⌈max (μ:ℝ) (L^8)⌉₊
  let F := W*L^(C+1)
  have hp := zero_lt_one.trans_le hL
  rw [Nat.cast_add] at hm
  have hμ : (μ:ℝ) ≤ F := (le_add_of_nonneg_left (Nat.cast_nonneg m)).trans hm
  have hm' : (m:ℝ) ≤ F := (le_add_of_nonneg_right (Nat.cast_nonneg μ)).trans hm
  have hk : (k:ℝ) ≤ F+L^8+1 := by
    apply (Nat.ceil_lt_add_one (le_max_of_le_left (Nat.cast_nonneg μ) :
      0 ≤ max (μ:ℝ) (L^8))).le.trans
    exact add_le_add_right (max_le
      (hμ.trans (le_add_of_nonneg_right (by positivity))) (le_add_of_nonneg_left
        ((Nat.cast_nonneg μ).trans hμ))) _
  change ((m+2*μ*k:ℕ):ℝ) ≤ _
  push_cast
  have hF : 0 ≤ F := (Nat.cast_nonneg μ).trans hμ
  have h₁ := Real.rpow_le_rpow_of_exponent_le hL (by linarith : C+1 ≤ (a:ℝ)-1)
  have h₂ := Real.rpow_le_rpow_of_exponent_le hL (by push_cast; linarith : (C+1)*((2:ℕ):ℝ) ≤ (a:ℝ)-1)
  have h₃ := Real.rpow_le_rpow_of_exponent_le hL (by push_cast; linarith :
    C+1+((8:ℕ):ℝ) ≤ (a:ℝ)-1)
  rw [Real.rpow_mul_natCast hp.le] at h₂
  rw [Real.rpow_add hp,Real.rpow_natCast] at h₃
  calc
    _ ≤ F+2*F*(F+L^8+1) := add_le_add hm' (mul_le_mul
      (mul_le_mul_of_nonneg_left hμ (by norm_num)) hk (Nat.cast_nonneg k) (by positivity))
    _ = 3*W*L^(C+1) + 2*W^2*(L^(C+1))^2 + 2*W*(L^(C+1)*L^8) := by unfold F; ring
    _ ≤ (5*W+2*W^2)*L^((a:ℝ)-1) := by
      linarith only [mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ 3*W),
        mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ 2*W^2),
        mul_le_mul_of_nonneg_left h₃ (by positivity : 0 ≤ 2*W)]
    _ ≤ L * L^((a:ℝ)-1) := mul_le_mul_of_nonneg_right hbig (by positivity)
    _ = _ := by rw [Real.rpow_sub hp,Real.rpow_one,Real.rpow_natCast]; field_simp

/-- P.size for the large simultaneous rematching sample. The only fixed
constants in the lower cutoff for N are those from the parameter choice. -/
theorem collar_budget (hd : 3 ≤ D) (hγ : 0 < γ) (hγ' : γ < 1)
    (hβ : 0 < β) (hβ' : β < 1)
    (hC : 3 / (-Real.logb ((D-1:ℕ):ℝ) β) ≤ C) (hK : 0 ≤ K)
    (ha : 12 ≤ a) (ha' : 2*C+5 ≤ (a:ℝ)) (ha'' : C+12 ≤ (a:ℝ)) :
    ∀ᶠ N : ℕ in atTop,
      let L := lengthScale D N
      let ℓ := collarRadius D L C
      let r := localRadius D N γ
      1 ≤ ℓ ∧ 4*ℓ ≤ r ∧ β^ℓ ≤ 1/L^3 ∧ ((2*⌈L^6⌉₊:ℕ):ℝ) ≤ L^a ∧
      ∀ m μ : ℕ, ((m+μ:ℕ):ℝ) ≤ K*r*((D-1:ℕ):ℝ)^(ℓ+1) →
        ((m + 2*μ*⌈max (μ:ℝ) (L^8)⌉₊:ℕ):ℝ) ≤ L^a := by
  let W := K*((D-1:ℕ):ℝ)^2
  have hW : 0 ≤ W := by unfold W; positivity
  have hc := (div_pos (by norm_num : (0:ℝ)<3)
    (neg_pos.mpr (Real.logb_neg (branching_gt hd) hβ hβ'))).trans_le hC
  filter_upwards [collar_fits hd hγ hc,
    (lengthScale_growth hd).eventually (eventually_ge_atTop 4),
    (lengthScale_growth hd).eventually (eventually_ge_atTop (5*W+2*W^2))] with N hf hL hbig
  have hL' : 1 < lengthScale D N := by linarith
  have hL₀ := zero_lt_one.trans hL'
  obtain ⟨h1,h2,h3⟩ := collar_bounds hd hL' hβ hβ' hC
  refine ⟨h1,hf,h2,small_sample hL ha,?_⟩
  intro m μ hm
  apply budget_real hL'.le hW ha' ha'' hbig
  have hr : (localRadius D N γ:ℝ) ≤ lengthScale D N := by
    rw [localRadius_floor]
    apply (Nat.floor_le (by positivity)).trans
    nlinarith
  apply hm.trans
  apply (mul_le_mul (mul_le_mul_of_nonneg_left hr hK) h3 (by positivity) (by positivity)).trans
  rw [Real.rpow_add hL₀,Real.rpow_one]
  exact le_of_eq (by unfold W; ring)

/-- The decay constant can be increased before taking either integer exponent.
These choices work simultaneously for all sheet counts. -/
theorem exists_parameters {β₀ : ℝ} (hd : 3 ≤ D) (hγ : 0 < γ) (hγ' : γ < 1)
    (h₀ : β₀ < 1) :
    ∃ β C : ℝ, ∃ a b₀ : ℕ, 1/4 ≤ β ∧ β₀ ≤ β ∧ β < 1 ∧
      2*decayExponent D γ β ≤ 1-γ ∧ 3/(-Real.logb ((D-1:ℕ):ℝ) β) ≤ C ∧
      12 ≤ a ∧ 2*C+5 ≤ (a:ℝ) ∧ C+12 ≤ (a:ℝ) ∧ 10*a ≤ b₀ := by
  let b : ℝ := ((D-1:ℕ):ℝ)
  have hb : 1 < b := branching_gt hd
  let β := max (max (1/4:ℝ) β₀) (b^(γ-1))
  have hβ : 1/4 ≤ β := (le_max_left ..).trans (le_max_left ..)
  have hβ₀ : β₀ ≤ β := (le_max_right ..).trans (le_max_left ..)
  have hβ' : β < 1 := by
    have hx := Real.rpow_lt_rpow_of_exponent_lt hb (show γ-1 < 0 by linarith)
    rw [Real.rpow_zero] at hx
    exact max_lt (max_lt (by norm_num) h₀) hx
  have hx : γ-1 ≤ Real.logb b β :=
    (Real.le_logb_iff_rpow_le hb (by linarith : 0 < β)).mpr (le_max_right ..)
  have hk : 2*decayExponent D γ β ≤ 1-γ := by
    change 2*(-γ * Real.logb b β / 200) ≤ _
    linarith only [mul_le_mul_of_nonneg_left hx hγ.le,
      mul_nonneg (sub_nonneg.mpr hγ'.le) (sub_nonneg.mpr hγ'.le),hγ']
  let C := 3/(-Real.logb b β)
  let a := max 12 ⌈max (2*C+5) (C+12)⌉₊
  have hbound : max (2*C+5) (C+12) ≤ (a:ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right ..))
  exact ⟨β,C,a,10*a,hβ,hβ₀,hβ',hk,le_rfl,le_max_left ..,(le_max_left ..).trans hbound,
    (le_max_right ..).trans hbound,le_rfl⟩

/-- The two uniform little-o estimates in P.bounds. Given any fixed tolerance
τ, the same cutoff works for all regimes, energies and physical inputs
satisfying the indicated bound. -/
theorem negligible_errors {V : Type*} [LinearOrder V] [Fintype V] {H : SimpleGraph V}
    (hd : 3 ≤ D) {M τ : ℝ} (hM : 0 ≤ M) (hτ : 0 < τ) :
    ∀ᶠ N : ℕ in atTop, ∀ {γ β δ : ℝ} {a b₀ : ℕ} {S : Finset ℝ} {B : Scale.Bands}
      {g : Regime N} {m : Physical H} {z : ℂ},
      Canonical D γ β δ a b₀ S B g → g.d.All z → (∀ i, ‖m.vertex z i‖ ≤ M) →
      g.eps m z ≤ 1 ∧ g.envelope m z ≤ 3 * (g.eps m z)^(1/3:ℝ) ∧
      (1+(localRadius D N γ:ℝ))*g.envelope m z ≤ τ ∧
      g.L^(5*(a:ℝ)/4)*(g.eps m z)^2 ≤ τ*(g.eps m z / g.L) := by
  let K := 7+Real.sqrt M
  have hk : 0 < K := by unfold K; positivity
  have grow := lengthScale_growth hd
  filter_upwards [grow.eventually (eventually_ge_atTop K),
    grow.eventually (eventually_ge_atTop (6*K/τ))] with N h1 h2
  intro γ β δ a b₀ S B g m z h hz hm
  rw [← h.log] at h1 h2
  haveI : NeZero N := ⟨by exact_mod_cast (zero_lt_one.trans_le h.pos).ne'⟩
  have hl := g.log_pos
  have ha := h.amin
  have he := h.eps_upper hz hm hM
  have hp := g.eps_pos m hz
  have hu := he.trans (div_le_one_of_le₀ (h1.trans
    (le_self_pow₀ g.hL (by omega : 2*a ≠ 0))) (by positivity))
  have hk' := (div_le_iff₀ hτ).mp h2
  refine ⟨hu,Scale.star_upper g.B z hp hu,?_,?_⟩
  · apply (mul_le_mul (add_le_add g.hL h.rle) (h.envelope_upper hz hm hM)
      (g.env_pos m hz).le (by positivity)).trans
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    change (g.L + g.L)*(3*K) ≤ τ*g.L^8
    have hg := mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ g.hL (by norm_num : 2 ≤ (8:ℕ))) hτ.le
    linarith only [hg,mul_le_mul_of_nonneg_right hk' hl.le]
  · have hpow : g.L^(5*(a:ℝ)/4)*g.L^2 ≤ g.L^(2*a) := by
      rw [← Real.rpow_natCast g.L 2,← Real.rpow_add hl,← Real.rpow_natCast g.L (2*a)]
      apply Real.rpow_le_rpow_of_exponent_le g.hL
      push_cast
      linarith only [show (12:ℝ) ≤ a by exact_mod_cast ha]
    have heK := (le_div_iff₀ (by positivity)).mp he
    have step : g.L^(5*(a:ℝ)/4) * g.eps m z * g.L ≤ τ := by
      apply le_of_mul_le_mul_right _ hl
      change g.eps m z*g.L^(2*a) ≤ K at heK
      linarith only [hk',hk,heK,mul_le_mul_of_nonneg_left hpow hp.le]
    rw [← mul_div_assoc,le_div_iff₀ hl]
    linarith only [mul_le_mul_of_nonneg_right step hp.le]

end RandomLift.Local
