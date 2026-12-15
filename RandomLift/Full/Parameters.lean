import RandomLift.Full.GeometryRate
import RandomLift.Full.Spectrum

/-!
# Canonical large-N parameters

The radius floors and the logarithm base are part of the definition.
The disc mesh, power losses and lower spectral cutoff are derived for this
same choice, rather than supplied as extra asymptotic hypotheses.
-/

noncomputable section

open Filter Finset

namespace RandomLift.Local
open Exposure Scale

def lengthScale (D N : ℕ) : ℝ := Real.logb ((D-1:ℕ):ℝ) N

def localRadius (D N : ℕ) (γ : ℝ) : ℕ := typicalRadius D N γ / 50

def decayExponent (D : ℕ) (γ β : ℝ) : ℝ :=
  -γ * Real.logb ((D-1:ℕ):ℝ) β / 200

variable {D N a b₀ : ℕ} {γ β δ : ℝ}

theorem localRadius_floor (D N : ℕ) (γ : ℝ) :
    localRadius D N γ = ⌊lengthScale D N * γ / 200⌋₊ := by
  unfold localRadius typicalRadius lengthScale
  rw [← Nat.floor_div_natCast]
  congr 1
  push_cast
  ring

theorem branching_gt (hd : 3 ≤ D) : 1 < ((D-1:ℕ):ℝ) :=
  by exact_mod_cast (show 1 < D-1 by omega)

theorem exponent_pos (hd : 3 ≤ D) (hγ : 0 < γ) (hβ : 0 < β) (hβ' : β < 1) :
    0 < decayExponent D γ β := by
  have h := Real.logb_neg (branching_gt hd) hβ hβ'
  exact div_pos (mul_pos_of_neg_of_neg (neg_neg_of_pos hγ) h) (by norm_num)

theorem lengthScale_growth (hd : 3 ≤ D) : Tendsto (lengthScale D) atTop atTop :=
  (Real.tendsto_logb_atTop (branching_gt hd)).comp tendsto_natCast_atTop_atTop

/-- Any fixed logarithmic power is eventually bounded by any positive
power of the sheet count. -/
theorem lengthScale_absorb (hd : 3 ≤ D) (q : ℕ) {s : ℝ} (hs : 0 < s) :
    ∀ᶠ N : ℕ in atTop, lengthScale D N ^ q ≤ (N:ℝ)^s := by
  have hp := Real.log_pos (branching_gt hd)
  have ho := (isLittleO_log_rpow_rpow_atTop (q:ℝ) hs).bound (pow_pos hp q)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually ho] with N h
  simp only [Real.norm_eq_abs,Real.rpow_natCast,abs_of_nonneg
    (Real.rpow_nonneg (Nat.cast_nonneg N) s)] at h
  rw [lengthScale,Real.logb,div_pow]
  apply (div_le_iff₀ (pow_pos hp q)).mpr
  rw [mul_comm]
  exact (le_abs_self _).trans h

private theorem decay_exact (hd : 3 ≤ D) (hN : 0 < (N:ℝ)) (hβ : 0 < β) :
    β^(lengthScale D N * γ / 200) = (N:ℝ)^(-decayExponent D γ β) := by
  have hb := branching_gt hd
  have hb' := zero_lt_one.trans hb
  let b : ℝ := ((D-1:ℕ):ℝ)
  have h1 := Real.rpow_logb hb' hb.ne' hβ
  have h2 := Real.rpow_logb hb' hb.ne' hN
  calc
    _ = (b ^ Real.logb b β) ^ (lengthScale D N * γ / 200) :=
      congrArg (fun a : ℝ => a ^ (lengthScale D N * γ / 200)) h1.symm
    _ = (b ^ Real.logb b N) ^ (-decayExponent D γ β) := by
      rw [← Real.rpow_mul hb'.le, ← Real.rpow_mul hb'.le]
      congr 1
      unfold lengthScale decayExponent b
      ring
    _ = _ := congrArg (fun a : ℝ => a ^ (-decayExponent D γ β)) h2

/-- P.size. Two-sided comparison, with the cost of rounding at most four. -/
theorem decay_comparison (hd : 3 ≤ D) (hγ : 0 < γ) (hβ : 1/4 ≤ β) (hβ' : β < 1)
    (hN : 1 ≤ (N:ℝ)) :
    (N:ℝ)^(-decayExponent D γ β) ≤ β^localRadius D N γ ∧
    β^localRadius D N γ ≤ 4*(N:ℝ)^(-decayExponent D γ β) := by
  have hp : 0 < β := by linarith
  have hL : 0 ≤ lengthScale D N := Real.logb_nonneg (branching_gt hd) hN
  rw [← decay_exact hd (zero_lt_one.trans_le hN) hp,localRadius_floor,← Real.rpow_natCast]
  constructor
  · exact Real.rpow_le_rpow_of_exponent_ge hp hβ'.le (Nat.floor_le (by positivity))
  · have h := Real.rpow_le_rpow_of_exponent_ge hp hβ'.le
      (Nat.lt_floor_add_one (lengthScale D N * γ / 200)).le
    rw [Real.rpow_add hp,Real.rpow_one] at h
    linarith only [h,mul_le_mul_of_nonneg_left hβ
      (Real.rpow_nonneg hp.le (⌊lengthScale D N * γ / 200⌋₊:ℝ))]

/-- An actual choice of all scalar fields of a regime for the circular
spectral domain. The random-event part remains separate. -/
structure Canonical (D : ℕ) (γ β δ : ℝ) (a b₀ : ℕ) (S : Finset ℝ) (B : Bands)
    {N : ℕ} (g : Regime N) : Prop where
  disk_eq : ∃ ht hD hh, g.d = disk D δ (lengthScale D N^b₀/N) (1/N) S ht hD hh
  energy : g.d.I = energies D δ S
  degree : g.d.D = D
  step : g.d.step = 1/N
  top : g.d.top = cap D
  bands : g.B = B
  log : g.L = lengthScale D N
  aeq : g.a = a
  beq : g.b = b₀
  tail : g.tail = β^localRadius D N γ
  κeq : g.κ = decayExponent D γ β
  Teq : g.T = 4
  rmin : 8 ≤ localRadius D N γ
  rsize : 3*localRadius D N γ+1 ≤ typicalRadius D N γ
  rle : (localRadius D N γ : ℝ) ≤ g.L
  lower : (N:ℝ)^(-g.κ) ≤ g.tail
  absorb5 : g.L^(5*a) ≤ (N:ℝ)^g.κ
  amin : 12 ≤ a
  pos : 1 ≤ (N:ℝ)

/-- P.scales and P.size, including existence of the finite-size regime. -/
theorem eventually_canonical (hd : 3 ≤ D) (hγ : 0 < γ) (hγ' : γ < 1)
    (hβ : 1/4 ≤ β) (hβ' : β < 1) (ha : 12 ≤ a) (hb : 10*a ≤ b₀)
    (δ : ℝ) (S : Finset ℝ) (B : Bands) :
    ∀ᶠ N : ℕ in atTop, ∃ g : Regime N, Canonical D γ β δ a b₀ S B g := by
  have hκ := exponent_pos hd hγ (by linarith : 0 < β) hβ'
  filter_upwards [eventually_ge_atTop 1,
    (lengthScale_growth hd).eventually (eventually_ge_atTop (1600/γ)),
    (lengthScale_growth hd).eventually (eventually_ge_atTop 1),
    lengthScale_absorb hd b₀ (by norm_num : (0:ℝ) < 1),
    lengthScale_absorb hd (3*a) (half_pos hκ), lengthScale_absorb hd (5*a) hκ]
    with N hn hlarge hL hb' habs h5
  have hN : 1 ≤ (N:ℝ) := by exact_mod_cast hn
  have hp := zero_lt_one.trans_le hN
  have hl := zero_lt_one.trans_le hL
  have hr : 8 ≤ localRadius D N γ := by
    rw [localRadius_floor]
    apply Nat.le_floor
    push_cast
    linarith only [(div_le_iff₀ hγ).mp hlarge]
  have hr' : 3*localRadius D N γ+1 ≤ typicalRadius D N γ := by
    unfold localRadius at hr ⊢
    omega
  have hrl : (localRadius D N γ : ℝ) ≤ lengthScale D N := by
    rw [localRadius_floor]
    apply (Nat.floor_le (by positivity)).trans
    nlinarith
  have hb₁ : lengthScale D N ^ b₀ / N ≤ (D:ℝ) := by
    rw [Real.rpow_one] at hb'
    exact (div_le_one_of_le₀ hb' hp.le).trans (by exact_mod_cast (show 1 ≤ D by omega))
  have ht := decay_comparison hd hγ hβ hβ' hN
  have ht₁ : 0 < lengthScale D N ^ b₀ / N := by positivity
  have hh : 0 < 1/(N:ℝ) := by positivity
  let d := disk D δ _ _ S ht₁ hb₁ hh
  let g : Regime N :=
    ⟨d,B,lengthScale D N,a,b₀,β^localRadius D N γ,decayExponent D γ β,4,
      hL,rfl,hb,hκ,habs,pow_nonneg (by linarith) _,by norm_num,ht.2⟩
  exact ⟨g,⟨ht₁,hb₁,hh,rfl⟩,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
    hr,hr',hrl,ht.1,h5,ha,hN⟩

namespace Canonical

variable {V : Type*} [LinearOrder V] [Fintype V] {H : SimpleGraph V}
  {m : Physical H} {M : ℝ} {z : ℂ} {g : Regime N} {S : Finset ℝ} {B : Bands}
  (h : Canonical D γ β δ a b₀ S B g)
include h

theorem eps_lower (m : Physical H) (z : ℂ) :
    g.L^(3*a) * (g.tail + 1/((N:ℝ)*z.im)) ≤ g.eps m z := by
  rw [Regime.eps,epsilon,h.aeq]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg g.log_pos.le _)
  exact le_trans (add_le_add_right (le_add_of_nonneg_right (Real.sqrt_nonneg _)) _)
    (raw_lower ..)

/-- P.bounds. The constant is uniform over all admissible spectral parameters. -/
theorem eps_upper (hz : g.d.All z) (hm : ∀ i, ‖m.vertex z i‖ ≤ M) (hM : 0 ≤ M) :
    g.eps m z ≤ (7+Real.sqrt M) / g.L^(2*a) := by
  have hN := zero_lt_one.trans_le h.pos
  haveI : NeZero N := ⟨by exact_mod_cast hN.ne'⟩
  have hL := g.log_pos
  let n := (N:ℝ)*z.im
  have hn : g.L^(10*a) ≤ n := by
    apply le_trans _ (g.n_lower hz)
    exact pow_le_pow_right₀ g.hL (h.aeq ▸ g.bmin)
  have hn' : 1 ≤ n := (one_le_pow₀ g.hL).trans hn
  have hn0 := zero_lt_one.trans_le hn'
  have hsq : g.L^(5*a) ≤ Real.sqrt n := by
    rw [Real.le_sqrt (by positivity) hn0.le,← pow_mul,show 5*a*2 = 10*a by omega]
    exact hn
  have ht : g.tail ≤ 4 / g.L^(5*a) := by
    apply g.tail_bound.trans
    rw [h.Teq,Real.rpow_neg hN.le,← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) h.absorb5
  have hs : height m z ≤ M := max₀_le hM fun i _ => (Complex.abs_im_le_norm _).trans (hm i)
  have hs' : Real.sqrt (height m z / n) ≤ Real.sqrt M / g.L^(5*a) := by
    rw [Real.sqrt_div' _ hn0.le]
    exact div_le_div₀ (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt hs) (by positivity) hsq
  have hp : n ^ (-(1/2):ℝ) ≤ 1/g.L^(5*a) := by
    rw [Real.rpow_neg hn0.le,← Real.sqrt_eq_rpow,← one_div]
    exact one_div_le_one_div_of_le (by positivity) hsq
  have hi : 1/n ≤ n ^ (-(1/2):ℝ) := by
    rw [one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hn' (by norm_num)
  have he : raw g.B z n (height m z) g.tail ≤ (7+Real.sqrt M) / g.L^(5*a) := by
    rw [add_div]
    apply (raw_upper g.B z hn' _ _).trans
    simp only [div_eq_mul_inv] at hp ht hs' hi ⊢
    linarith only [hp,hi,hs',ht]
  rw [Regime.eps,epsilon,h.aeq]
  apply (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ g.L^(3*a))).trans
  rw [show 5*a = 3*a+2*a by omega,pow_add]
  exact le_of_eq (by field_simp; ring)

theorem envelope_upper (hz : g.d.All z) (hm : ∀ i, ‖m.vertex z i‖ ≤ M) (hM : 0 ≤ M) :
    g.envelope m z ≤ 3*(7+Real.sqrt M) / g.L^8 := by
  haveI : NeZero N := ⟨by exact_mod_cast (zero_lt_one.trans_le h.pos).ne'⟩
  have hL := g.log_pos
  have hc : 1 ≤ 7+Real.sqrt M := by linarith [Real.sqrt_nonneg M]
  have hub : g.eps m z ≤ (7+Real.sqrt M)*g.L^(-3*8:ℝ) := by
    apply (h.eps_upper hz hm hM).trans
    rw [show (-3*8:ℝ) = -((24:ℕ):ℝ) by norm_num,Real.rpow_neg hL.le,
      Real.rpow_natCast,← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_right₀ g.hL (by have := h.amin; omega))
  have he := star_power g.B z g.hL (by norm_num : (0:ℝ) ≤ 8) hc (g.eps_pos m hz) hub
  rw [Real.rpow_neg hL.le,show (8:ℝ) = ((8:ℕ):ℝ) by norm_num,Real.rpow_natCast,
    ← div_eq_mul_inv] at he
  exact he

theorem phi_upper (hz : g.d.All z) (m : Physical H) :
    phi g.L a (height m z) ((N:ℝ)*z.im) (g.eps m z) (g.envelope m z) ≤
      4 * g.eps m z / g.L^5 := by
  exact phi_bound h.amin g.hL
    (mul_pos (zero_lt_one.trans_le h.pos) (g.d.hb.trans_le hz.2)) g.ht (max₀_nonneg ..)
    (by rw [Regime.eps,epsilon,h.aeq])

theorem geometry_le_eps_sq (hκ : 2*decayExponent D γ β ≤ 1-γ) (hz : g.d.All z)
    (m : Physical H) : (N:ℝ)^(γ-1) ≤ (g.eps m z)^2 := by
  have ht : g.tail ≤ g.eps m z :=
    (le_add_of_nonneg_right (one_div_nonneg.mpr (mul_nonneg (Nat.cast_nonneg N)
      (g.d.hb.trans_le hz.2).le))).trans
    ((le_mul_of_one_le_left (add_nonneg g.ht (one_div_nonneg.mpr (mul_nonneg
      (Nat.cast_nonneg N) (g.d.hb.trans_le hz.2).le))) (one_le_pow₀ g.hL)).trans
      (h.eps_lower m z))
  apply le_trans _ (pow_le_pow_left₀ (Real.rpow_nonneg (Nat.cast_nonneg N) _)
    (h.lower.trans ht) 2)
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _),h.κeq]
  apply Real.rpow_le_rpow_of_exponent_le h.pos
  push_cast
  linarith only [hκ]

end Canonical

end RandomLift.Local
