import RandomLift.Full.DrawParameters
import RandomLift.Full.Parameters

/-!
# Drawing budgets at the canonical scales

The three errors are estimated independently. The geometric contribution
is bounded by 3/L, the interaction by K/L² and the signed-row probability
by 4 L^a exp(-L). The last estimate uses at least L⁸ donor positions.
-/

noncomputable section
open Finset Filter RandomLift.Sampling RandomLift.Residual
open scoped Classical
namespace RandomLift.Green
open Local Scale

variable {D N a k : ℕ} {γ K : ℝ} {b : UniformBounds}

structure DrawBudget (D N : ℕ) (γ K : ℝ) (a : ℕ) (b : UniformBounds) : Prop where
  gamma : 0 < γ
  constant : 0 ≤ K
  absorb : lengthScale D N ^ (2*a+1) ≤ (N : ℝ)^(1-γ)
  large : 18 ≤ lengthScale D N
  imag : 6*K ≤ lengthScale D N
  amp : 4*b.radiusConstant^2 ≤ lengthScale D N
  signed : lengthScale D N^a * Real.exp (-(lengthScale D N)) ≤ 1/24

theorem eventually_draw_budget (hd : 3 ≤ D) (hγ : 0 < γ) (hγ' : γ < 1)
    (hK : 0 ≤ K) (a : ℕ) (b : UniformBounds) :
    ∀ᶠ N : ℕ in atTop, DrawBudget D N γ K a b := by
  have grow := lengthScale_growth hd
  have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero a).comp grow
  filter_upwards [lengthScale_absorb hd (2*a+1) (sub_pos.mpr hγ'),
    grow.eventually (eventually_ge_atTop 18),grow.eventually (eventually_ge_atTop (6*K)),
    grow.eventually (eventually_ge_atTop (4*b.radiusConstant^2)),
    h.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/24))] with n h1 h2 h3 h4 h5
  exact ⟨hγ,hK,h1,h2,h3,h4,h5⟩

private theorem geometry_term {L n M : ℝ} (hL : 1 ≤ L) (hN : 1 ≤ (N:ℝ))
    (hγ : 0 < γ) (hab : L^(2*a+1) ≤ (N:ℝ)^(1-γ))
    (hn : 0 ≤ n) (hnM : n ≤ M) (hs : M ≤ L^a) :
    n * (((N:ℝ)^γ + 2*M) / N) ≤ 3/L := by
  have h1 : 1 ≤ L^a := one_le_pow₀ hL
  have h2 : 1 ≤ (N:ℝ)^γ := Real.one_le_rpow hN hγ.le
  have hN' := zero_lt_one.trans_le hN
  have hL' := zero_lt_one.trans_le hL
  have hM : 0 ≤ M := hn.trans hnM
  have h3 : (N:ℝ)^γ + 2*M ≤ 3*L^a * (N:ℝ)^γ := by
    nlinarith only [h2,hs,mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hN'.le γ),
      mul_le_mul_of_nonneg_left h2 (zero_le_one.trans h1)]
  have h4 : L^(2*a+1) * (N:ℝ)^γ ≤ (N:ℝ) := by
    refine (mul_le_mul_of_nonneg_right hab (Real.rpow_nonneg hN'.le γ)).trans_eq ?_
    rw [← Real.rpow_add hN',sub_add_cancel,Real.rpow_one]
  rw [← mul_div_assoc,div_le_div_iff₀ hN' hL']
  calc
    _ ≤ (L^a * (3*L^a * (N:ℝ)^γ)) * L :=
      mul_le_mul_of_nonneg_right (mul_le_mul (hnM.trans hs) h3 (by positivity) (zero_le_one.trans h1)
        ) hL'.le
    _ = 3 * (L^(2*a+1) * (N:ℝ)^γ) := by rw [pow_succ,two_mul,pow_add]; ring
    _ ≤ _ := by linarith only [h4]

private theorem interaction_term {s u v m L n : ℝ} (hL : 0 < L) (hn : 0 < n)
    (hs : 0 ≤ s) (hu : 0 < u) (hv : 0 ≤ v) (hm : 0 ≤ m) (hk : 0 ≤ K) (hM : m ≤ L^a) :
    0 < phi L a s n u v ∧
    m^2 * (K * (s + v + u) / n) / (phi L a s n u v)^2 ≤ K/L^2 := by
  have hp : 0 < phi L a s n u v := by unfold phi; positivity
  refine ⟨hp,?_⟩
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  unfold phi
  rw [mul_pow,Real.sq_sqrt (by positivity),pow_succ]
  have h2 := pow_le_pow_left₀ hm hM 2
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2
    (by positivity : 0 ≤ K * (s + v + u) / n)) (sq_nonneg L)).trans_eq ?_
  ring

private theorem variance_term {L e : ℝ} (b : UniformBounds)
    (hL : 1 ≤ L) (he : 0 < e) (hk : L^8 ≤ k) (hamp : 4*b.radiusConstant^2 ≤ L) :
    0 < donorVariance (0 : Fin (k+1)) b e ∧
    donorCost (0 : Fin (k+1)) b e (e/L^3) ≤ 4 * Real.exp (-L) := by
  have hL' := zero_lt_one.trans_le hL
  have hk' : 0 < (k:ℝ) := (pow_pos hL' _).trans_le hk
  have hr : 0 < b.radiusConstant := by
    have hu := b.hu
    have hc := b.hc
    have hw := b.w0
    have ha : 0 < b.a := by unfold UniformBounds.a; positivity
    unfold UniformBounds.radiusConstant Thresholds.widthConstant
    positivity
  have hformula : donorVariance (0 : Fin (k+1)) b e =
      (k:ℝ) * (((k:ℝ)+1)⁻¹ ^ 2 * (b.radiusConstant * e)^2) := by
    simp [donorVariance]
  have hp : 0 < donorVariance (0 : Fin (k+1)) b e := by rw [hformula]; positivity
  refine ⟨hp,?_⟩
  have hvar : donorVariance (0 : Fin (k+1)) b e ≤ (b.radiusConstant*e)^2 / L^8 := by
    rw [hformula]
    calc
      _ ≤ (b.radiusConstant*e)^2 / ((k:ℝ)+1) := by
        have hh : (k:ℝ) ≤ k + 1 := by linarith
        refine (mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ ((k:ℝ)+1)⁻¹ ^ 2 * (b.radiusConstant * e)^2)).trans_eq ?_
        field_simp
        ring
      _ ≤ _ := div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
  unfold donorCost
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [Real.exp_le_exp,neg_div,neg_le_neg_iff,le_div_iff₀ (by positivity)]
  calc
    _ ≤ L * (4 * ((b.radiusConstant*e)^2 / L^8)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hvar (by norm_num)) hL'.le
    _ = (4*b.radiusConstant^2) * e^2 / L^7 := by field_simp; ring
    _ ≤ L * e^2 / L^7 := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hamp (sq_nonneg _)) (by positivity)
    _ = _ := by field_simp; ring


variable {V C : Type} [Fintype V] [LinearOrder V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {J : PosEdge H → Type}
    [∀ e, Fintype (J e)] [∀ e, DecidableEq (J e)]
    {g : Regime N} {β δ : ℝ} {b₀ R : ℕ} {S : Finset ℝ} {B : Bands} {z : ℂ}

/-- Build the real drawing data directly at the canonical scales. No
probability bound or numerical sum of errors is required from the caller. -/
def canonicalDraw (hb : DrawBudget D N γ K a b)
    (can : Canonical D γ β δ a b₀ S B g) (p : Code H N C) (r : Groups J → Bool)
    (m : Physical H) (ω : Lift H N) (F : Finset (V × Fin N)) (hF : p.region ω ⊆ ↑F)
    (hz : g.d.All z) (hω : ω ∈ barOmega H N R γ) (hk : g.L^8 ≤ (k:ℝ))
    (hsize : (F.card:ℝ) + 2 * (Fintype.card (DonorIndex J (0 : Fin (k+1))) : ℝ) ≤ g.L^a)
    (hIm : ∀ x, (green (adjacency ω) z x x).im ≤
      K * (height m z + g.envelope m z + g.eps m z))
    (hctrl : ∀ i j, H.Adj i j →
      DonorControl ω z i j (excludedLabels ω R i) b (g.eps m z) g.L) :
    DrawParameters p (0 : Fin (k+1)) r ω z := by
  have hN := zero_lt_one.trans_le can.pos
  have hn : N ≠ 0 := by exact_mod_cast hN.ne'
  letI : NeZero N := ⟨hn⟩
  have he := g.eps_pos m hz
  have hv := g.env_pos m hz
  have hh : 0 ≤ height m z := max₀_nonneg ..
  have hz' := g.d.hb.trans_le hz.2
  have hl := g.log_pos
  have h1 := hb.absorb
  have h2 := hb.large
  have h3 := hb.imag
  have h4 := hb.amp
  have h5 := hb.signed
  rw [← can.log] at h1 h2 h3 h4 h5
  let n := (Fintype.card (DonorIndex J (0 : Fin (k+1))) : ℝ)
  let M := (F.card:ℝ) + 2*n
  have hn0 : 0 ≤ n := Nat.cast_nonneg _
  have hnM : n ≤ M := by unfold M; linarith [Nat.cast_nonneg (α := ℝ) F.card]
  have hm : (Fintype.card (Groups J) : ℝ) ≤ n := by
    have hk' : 1 ≤ k := by exact_mod_cast (one_le_pow₀ g.hL (n := 8)).trans hk
    have hc : Fintype.card (DonorIndex J (0 : Fin (k+1))) = Fintype.card (Groups J) * k := by
      unfold DonorIndex
      rw [Fintype.card_prod]
      simp
    unfold n
    rw [hc]
    exact_mod_cast Nat.le_mul_of_pos_right _ hk'
  have hg := geometry_term g.hL can.pos hb.gamma h1 hn0 hnM hsize
  have hi := interaction_term hl (mul_pos hN hz') hh he hv.le (hn0.trans hnM) hb.constant hsize
  have hs := variance_term b g.hL he hk h4
  refine {
    F := F
    R := R
    c := γ
    I := K * (height m z + g.envelope m z + g.eps m z)
    φ := phi g.L a (height m z) ((N:ℝ)*z.im) (g.eps m z) (g.envelope m z)
    b := b
    e := g.eps m z
    L := g.L
    t := g.eps m z / g.L^3
    npos := hn
    upper := hz'
    region := hF
    geom := hω
    im_nonneg := mul_nonneg hb.constant (by positivity)
    im := hIm
    cutoff := hi.1
    threshold := by positivity
    width := hs.1
    donors := hctrl
    budget := ?_
  }
  have hs' := mul_le_mul_of_nonneg_left hs.2
    (Nat.cast_nonneg (Fintype.card (Groups J)) : 0 ≤ (Fintype.card (Groups J) : ℝ))
  have hcost := hs'.trans (mul_le_mul_of_nonneg_right ((hm.trans hnM).trans hsize)
    (by positivity))
  refine (add_le_add (add_le_add hg hi.2) hcost).trans ?_
  have hg' : 3/g.L ≤ 1/6 := (div_le_iff₀ hl).mpr (by linarith only [h2])
  have hi' : K/g.L^2 ≤ 1/6 := (div_le_iff₀ (by positivity)).mpr
    (by nlinarith only [h2,h3])
  linarith only [h5,hg',hi']

end RandomLift.Green

