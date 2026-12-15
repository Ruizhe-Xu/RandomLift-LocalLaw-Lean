import RandomLift.Typical
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp

/-! F.typical for the prescribed logarithmic radius, including the rate and
the lower bound on the conditioning denominator. -/

noncomputable section
open Finset Filter
open scoped Classical

namespace RandomLift.Exposure

def typicalRadius (D N : ℕ) (c : ℝ) : ℕ :=
  ⌊Real.logb ((D-1 : ℕ) : ℝ) N * (c/4)⌋₊

def prefactor (D : ℕ) : ℝ := ((D+1 : ℕ) : ℝ) * ((D-1 : ℕ) : ℝ)

def geometryConstant (h D n : ℕ) : ℝ :=
  h * (4 * (prefactor D)^2)^2 + (8 * h * (n * prefactor D)^2)^n

variable {D N n R h : ℕ} {c : ℝ}

theorem radius_bound (hd : 3 ≤ D) (hN : 1 ≤ (N:ℝ)) (hc : 0 ≤ c) :
    ((D-1 : ℕ) : ℝ)^typicalRadius D N c ≤ (N:ℝ)^(c/4) := by
  have hb : 1 < ((D-1 : ℕ) : ℝ) := by exact_mod_cast (show 1 < D-1 by omega)
  have hb' := zero_lt_one.trans hb
  have hl := Real.logb_nonneg hb hN
  rw [← Real.rpow_natCast]
  apply (Real.rpow_le_rpow_of_exponent_le hb.le
    (Nat.floor_le (mul_nonneg hl (div_nonneg hc (by norm_num))))).trans
  rw [Real.rpow_mul hb'.le,Real.rpow_logb hb' hb.ne' (zero_lt_one.trans_le hN)]

theorem volume_bound (hd : 3 ≤ D) (hN : 1 ≤ (N:ℝ)) (hc : 0 ≤ c) :
    (volume D (typicalRadius D N c) : ℝ) ≤ prefactor D * (N:ℝ)^(c/4) := by
  unfold volume prefactor
  rw [Nat.cast_mul,Nat.cast_pow,pow_succ, mul_comm _ (((D-1 : ℕ) : ℝ)),← mul_assoc]
  exact mul_le_mul_of_nonneg_left (radius_bound hd hN hc) (by positivity)

private theorem cost_bound {m k : ℕ} {A : ℝ} (hN : 0 < (N:ℝ)) (hk : k ≤ m)
    (hm : 2*m ≤ N) (hb : (m:ℝ) ≤ A*(N:ℝ)^(c/4)) :
    cost N m (m+k) ≤ 4*A^2*(N:ℝ)^(c/2-1) := by
  have hmr : 2*(m:ℝ) ≤ N := by exact_mod_cast hm
  have hk' : (k:ℝ) ≤ m := by exact_mod_cast hk
  have hpos : 0 < (N:ℝ) - m := by linarith
  have hsq := pow_le_pow_left₀ (Nat.cast_nonneg m) hb 2
  rw [mul_pow,← Real.rpow_mul_natCast hN.le,show c/4*((2:ℕ):ℝ) = c/2 by norm_num; ring] at hsq
  calc
    _ ≤ 4*(m:ℝ)^2/N := by
      rw [cost,Nat.cast_add,Nat.cast_sub (by omega),← mul_div_assoc]
      apply (div_le_div_iff₀ hpos hN).mpr
      calc
        _ ≤ ((m:ℝ)+m)*m*N := by gcongr
        _ = 2*(m:ℝ)^2*N := by ring
        _ ≤ 2*(m:ℝ)^2*(2*(N-m)) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = _ := by ring
    _ ≤ 4*(A^2*(N:ℝ)^(c/2))/N := by gcongr
    _ = _ := by rw [Real.rpow_sub hN,Real.rpow_one]; ring

theorem geometryError_rate (hd : 3 ≤ D) (hN : 1 ≤ (N:ℝ)) (hn : 1 ≤ n)
    (hc : 0 ≤ c) (hcN : 1-c ≤ c/2*n)
    (hs : 2*(n*volume D (typicalRadius D N c)) ≤ N) (h : ℕ) :
    geometryError h D N (typicalRadius D N c) n c ≤
      geometryConstant h D n * (N:ℝ)^(c-1) := by
  let M := volume D (typicalRadius D N c)
  let A := prefactor D
  have hN' := zero_lt_one.trans_le hN
  have hm : 2 ≤ M :=
    (show 2 ≤ D+1 by omega).trans (Nat.le_mul_of_pos_right _
      (Nat.pow_pos (by omega : 0 < D-1)))
  have hs' : 2*M ≤ N :=
    (Nat.mul_le_mul_left 2 (Nat.le_mul_of_pos_left M hn)).trans hs
  have hu : (M:ℝ) ≤ A*(N:ℝ)^(c/4) := volume_bound hd hN hc
  have hu' : ((n*M:ℕ):ℝ) ≤ (n*A)*(N:ℝ)^(c/4) := by
    rw [Nat.cast_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg _)
  have h1 := cost_bound hN' hm hs' hu
  have h2 := cost_bound hN' (Nat.le_mul_of_pos_right n (show 0 < M by omega)) hs hu'
  have hh : 0 < (N:ℝ)^c := Real.rpow_pos_of_pos hN' _
  unfold geometryError tail geometryConstant
  rw [add_mul,Nat.cast_mul]
  apply add_le_add
  · apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by unfold cost; positivity) h1 2)
      (by positivity : 0 ≤ (h:ℝ)*N)).trans
    change _ ≤ (h:ℝ)*(4*A^2)^2*(N:ℝ)^(c-1)
    rw [mul_pow, ← Real.rpow_mul_natCast hN'.le]
    have he : (N:ℝ)*(N:ℝ)^((c/2-1)*((2:ℕ):ℝ)) = (N:ℝ)^(c-1) := by
      conv_lhs => lhs; rw [← Real.rpow_one (N:ℝ)]
      rw [← Real.rpow_add hN']
      congr 1
      push_cast
      ring
    rw [← he]
    exact le_of_eq (by ring)
  · rw [← mul_pow,← div_pow]
    have hstep : (h:ℝ)*N*cost N (n*M) (n*M+n)/((N:ℝ)^c/2) ≤
        (8*h*(n*A)^2) * (N:ℝ)^(-(c/2)) := by
      apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h2
        (by positivity : 0 ≤ (h:ℝ)*N)) (by positivity : 0 ≤ (N:ℝ)^c/2)).trans
      have he : (N:ℝ)^(-(c/2)) = (N:ℝ)^(c/2) / (N:ℝ)^c := by
        rw [← Real.rpow_sub hN']
        congr 1
        ring
      rw [Real.rpow_sub hN',Real.rpow_one,he]
      exact le_of_eq (by field_simp; ring)
    apply (pow_le_pow_left₀ (by unfold cost; positivity) hstep n).trans
    rw [mul_pow,← Real.rpow_mul_natCast hN'.le]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN
      (by linarith only [hcN])) (by unfold A prefactor; positivity)

private theorem eventually_scale {a b : ℝ} (hab : a < b) (K : ℝ) :
    ∀ᶠ N : ℕ in atTop, K*(N:ℝ)^a ≤ (N:ℝ)^b := by
  have ht : Tendsto (fun N : ℕ => (N:ℝ)^(b-a)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr hab)).comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (eventually_ge_atTop K), eventually_ge_atTop 1] with N h hN
  have hN' : 0 < (N:ℝ) := by exact_mod_cast hN
  exact (le_div_iff₀ (Real.rpow_pos_of_pos hN' _)).mp (by rwa [← Real.rpow_sub hN'])

theorem eventually_capacity (hd : 3 ≤ D) (hc : 0 < c) (hc' : c < 1) (n : ℕ) :
    ∀ᶠ N : ℕ in atTop,
      let R := typicalRadius D N c
      2*(n*volume D R) ≤ N ∧
      (n:ℝ)*(((D+1)*(D-1)^(R+R):ℕ):ℝ) ≤ (N:ℝ)^c / 2 := by
  filter_upwards [eventually_scale (show c/4 < 1 by linarith) (2*(n:ℝ)*prefactor D),
    eventually_scale (show c/2 < c by linarith) (2*(n:ℝ)*((D+1:ℕ):ℝ)),
    eventually_ge_atTop 1] with N h1 h2 hn
  have hN : 1 ≤ (N:ℝ) := by exact_mod_cast hn
  have hN' := zero_lt_one.trans_le hN
  constructor
  · have h := mul_le_mul_of_nonneg_left (volume_bound hd hN hc.le)
      (by positivity : 0 ≤ 2*(n:ℝ))
    rw [Real.rpow_one, mul_assoc (2*(n:ℝ))] at h1
    have h' := h.trans h1
    rw [mul_assoc] at h'
    exact_mod_cast h'
  · have h := pow_le_pow_left₀ (by positivity) (radius_bound hd hN hc.le) 2
    rw [← Real.rpow_mul_natCast hN'.le,show c/4*((2:ℕ):ℝ) = c/2 by norm_num; ring] at h
    rw [Nat.cast_mul,Nat.cast_pow,pow_add, ← sq]
    have hh := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 2*(n:ℝ)*((D+1:ℕ):ℝ))
    linarith only [hh,h2]

/-- F.typical. For all sufficiently large sheet counts the exceptional mass
is at most a fixed multiple of N^(c-1), and the good event has mass ≥ 1/2.
The two statements concern the same prescribed radius and sample space. -/
theorem typical {V : Type*} [LinearOrder V] [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (hd : 3 ≤ H.maxDegree)
    {c : ℝ} (hc : 0 < c) (hc' : c < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      let R := typicalRadius H.maxDegree N c
      liftProb (barOmega H N R c)ᶜ ≤ C*(N:ℝ)^(c-1) ∧ 1/2 ≤ liftProb (barOmega H N R c) := by
  obtain ⟨n,hn⟩ := exists_nat_gt (2/c)
  have hn' : 1 ≤ n := by
    have hn0 : 0 < (n:ℝ) := lt_trans (by positivity) hn
    exact_mod_cast hn0
  have hcn : 1-c ≤ c/2*n := by linarith [(div_lt_iff₀ hc).mp hn]
  let C := geometryConstant (Fintype.card V) H.maxDegree n + 1
  have hC : 0 < C := by unfold C geometryConstant prefactor; positivity
  refine ⟨C,hC,?_⟩
  filter_upwards [eventually_capacity hd hc hc' n,
    eventually_scale (show c-1 < 0 by linarith) (2*C),eventually_ge_atTop 1]
    with N hcap hsmall hnN
  rw [Real.rpow_zero] at hsmall
  let R := typicalRadius H.maxDegree N c
  let M := volume H.maxDegree R
  have hN : 1 ≤ (N:ℝ) := by exact_mod_cast hnN
  have hs : 2*(n*M) ≤ N := hcap.1
  have hmn : M ≤ n*M := Nat.le_mul_of_pos_left _ hn'
  have hb := typical_estimate H N R n c hd (by change M < N; omega)
    (by change n*M < N; omega) hcap.2
  have hr : geometryError (Fintype.card V) H.maxDegree N R n c ≤ C*(N:ℝ)^(c-1) := by
    apply (geometryError_rate hd hN hn' hc.le hcn hs _).trans
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)
  have hmass : 0 < (Fintype.card (Lift H N):ℝ) := by exact_mod_cast Fintype.card_pos
  have hgood : 1-C*(N:ℝ)^(c-1) ≤ liftProb (barOmega H N R c) := by
    apply (le_div_iff₀ hmass).mpr
    exact (mul_le_mul_of_nonneg_right (sub_le_sub_left hr 1) hmass.le).trans hb
  have heq : liftProb (barOmega H N R c)ᶜ = 1 - liftProb (barOmega H N R c) := by
    rw [liftProb,liftProb,card_compl,Nat.cast_sub (card_le_univ _),sub_div,div_self hmass.ne']
  change liftProb (barOmega H N R c)ᶜ ≤ _ ∧ _ ≤ liftProb (barOmega H N R c)
  rw [heq]
  constructor <;> linarith only [hgood,hsmall]

end RandomLift.Exposure
