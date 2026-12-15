import RandomLift.Full.ResidualScales

/-!
# Explicit residual scales

The numerical constants below depend only on uniform bounds. We take the
sample size to be ⌈L⁶⌉ and the fixed-point cutoff ⌈L²⌉. This smaller cutoff
already gives all prescribed power savings. The cancellation estimate uses
the target t = c³ ε / (16 L³), leaving room for division by the empirical
denominator and the two quadratic errors.
-/

noncomputable section
open Filter
namespace RandomLift.Residual

structure UniformBounds where
  U : ℝ
  c : ℝ
  hu : 0 ≤ U
  hc : 0 < c

namespace UniformBounds

variable (b : UniformBounds)

def a := 2 + 2*b.U
def w := (4*b.U+1)*b.a + b.U*b.U
def τ := b.c^3/16
def d := b.c^2/2
def μ := b.d / (2*(b.U+1)^2)
def s := b.w / b.d
def B := b.U/b.d + (1+b.s)
def C := (b.U/b.d)/b.μ + 1/b.μ
def P := 8 * b.B^2
def F := (4*(2*b.C)+1)*(b.C^2*b.s)
def J := (4*(2*b.C)+1)*(2*b.C^3*(b.s+b.P)^2 + b.C^2*b.P)
def mix := b.U*(b.a+b.a) + b.U*(b.a+b.a+b.w) + b.w*(b.U+1)

theorem a0 : 0 ≤ b.a := by have h := b.hu; unfold a; positivity
theorem w0 : 0 ≤ b.w := by have h := b.hu; have ha := b.a0; unfold w; positivity
theorem τ0 : 0 < b.τ := by have h := b.hc; unfold τ; positivity
theorem d0 : 0 < b.d := by have h := b.hc; unfold d; positivity
theorem μ0 : 0 < b.μ := by have h := b.d0; have hu := b.hu; unfold μ; positivity
theorem s0 : 0 ≤ b.s := div_nonneg b.w0 b.d0.le
theorem B0 : 0 ≤ b.B :=
  add_nonneg (div_nonneg b.hu b.d0.le) (add_nonneg zero_le_one b.s0)
theorem C0 : 0 ≤ b.C := add_nonneg (div_nonneg (div_nonneg b.hu b.d0.le) b.μ0.le)
  (div_nonneg zero_le_one b.μ0.le)
theorem P0 : 0 ≤ b.P := by unfold P; positivity
theorem F0 : 0 ≤ b.F := by have h := b.C0; have hs := b.s0; unfold F; positivity
theorem J0 : 0 ≤ b.J := by
  have h := b.C0
  have hs := b.s0
  have hp := b.P0
  unfold J
  positivity
theorem mix0 : 0 ≤ b.mix := by
  have h := b.hu
  have ha := b.a0
  have hw := b.w0
  unfold mix
  positivity

/-- Each smallness condition is a fixed constant times 1/L. -/
structure Small (D x : ℝ) : Prop where
  pos : 0 < x
  half : x ≤ 1/2
  width : b.w*x ≤ 1
  old : 4*b.B*x ≤ 1/2
  new : b.C*(b.s+b.P)*x ≤ 1/2
  fixed : 2*b.F*x ≤ b.τ
  moved : b.J*x ≤ b.τ
  det : (b.a+b.w)*x ≤ b.d
  mixed : b.mix*x ≤ b.d/2
  trunc : (b.U^2+b.U+b.U^2)*x ≤ b.τ
  sample : (2+8*D+3*b.w/b.τ)*x ≤ 1/2
  div : 2*(b.a^2+(2*b.U)^2)*x ≤ 4*b.τ

theorem eventually_small (D : ℝ) : ∀ᶠ L : ℝ in atTop, b.Small D (1/L) := by
  have h (a d : ℝ) (hd : 0 < d) : ∀ᶠ L : ℝ in atTop, a * (1/L) ≤ d := by
    have ht : Tendsto (fun L : ℝ => a * (1/L)) atTop (nhds 0) := by
      simpa only [one_div, mul_zero] using
        ((tendsto_const_nhds (x := a)).mul tendsto_inv_atTop_zero)
    exact ht.eventually (ge_mem_nhds hd)
  have hd := b.d0
  have ht := b.τ0
  filter_upwards [eventually_gt_atTop (0:ℝ), h 1 (1/2) (by norm_num),
    h b.w 1 zero_lt_one, h (4*b.B) (1/2) (by norm_num),
    h (b.C*(b.s+b.P)) (1/2) (by norm_num), h (2*b.F) b.τ ht, h b.J b.τ ht,
    h (b.a+b.w) b.d hd, h b.mix (b.d/2) (by positivity),
    h (b.U^2+b.U+b.U^2) b.τ ht, h (2+8*D+3*b.w/b.τ) (1/2) (by norm_num),
    h (2*(b.a^2+(2*b.U)^2)) (4*b.τ) (by positivity)]
    with L hL h₀ h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀
  exact ⟨by positivity, by simpa using h₀, h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀⟩

/-- x represents the reciprocal logarithm, e the local error scale.
The sample size and cutoff are supplied separately for exact rounding. -/
def make {x e : ℝ} {n : ℕ} (hx : 0 < x) (he : 0 < e) (hn : 0 < n) (k : ℕ) :
    Thresholds where
  m := n
  k := k
  t := b.τ*e*x^3
  R := x^3*e/2
  U := b.U
  r := b.a*e
  M := 2*b.U
  b := b.w*e
  d := b.d
  μ := b.μ
  ν := 4*e*x^5
  ht := by have ht := b.τ0; positivity
  hU := b.hu
  hb := mul_nonneg b.w0 he.le
  hd := b.d0
  hμ := b.μ0
  hν := by positivity
  hm := hn

variable {b} {x e D : ℝ} {n k N : ℕ}

theorem Small.pow (h : b.Small D x) {a b' : ℕ} (hab : a ≤ b') : x^b' ≤ x^a :=
  pow_le_pow_of_le_one h.pos.le (h.half.trans (by norm_num)) hab

theorem Small.e_small (h : b.Small D x) (he : e ≤ x^5) : e ≤ x :=
  he.trans (by simpa using h.pow (show 1 ≤ 5 by decide))

theorem sq_small (he : 0 < e) (he' : e ≤ x^5) :
    e^2 ≤ e*x^5 := by
  rw [sq]
  exact mul_le_mul_of_nonneg_left he' he.le


theorem make_epsilon (b : UniformBounds) (hx : 0 < x) (he : 0 < e) (hn : 0 < n) (k : ℕ) :
    (b.make hx he hn k).ε = b.s*e := by
  change b.w*e/b.d = b.w/b.d*e
  ring

theorem make_admissible (h : b.Small D x) (he : 0 < e) (he' : e ≤ x^5)
    (hn : 0 < n) (hsize : n ≤ N) (hN : 2 ≤ N)
    (hm : 1 ≤ (n : ℝ)*x^6) (hk : (k : ℝ)*x^2 ≤ 2) :
    (b.make h.pos he hn k).Admissible N := by
  let p := b.make h.pos he hn k
  have hx := h.pos
  have he₁ : e ≤ 1 := (h.e_small he').trans (h.half.trans (by norm_num))
  have hB := b.B0
  have hC := b.C0
  have hP := b.P0
  have hs := b.s0
  have hτ := b.τ0
  have hε : p.ε = b.s*e := make_epsilon ..
  have h₁ : p.B ≤ b.B := by
    unfold Thresholds.B
    rw [hε]
    exact add_le_add le_rfl (add_le_add le_rfl (mul_le_of_le_one_right hs he₁))
  have h₂ : p.C = b.C := rfl
  have hφ : p.φ ≤ b.P * (e*x^5) := by
    change 2*p.B^2*(4*e*x^5) ≤ 8*b.B^2*(e*x^5)
    apply le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ p.B_nonneg h₁ 2)
        (show (0:ℝ) ≤ 2 by norm_num)) (by positivity))
    exact le_of_eq (by ring)
  have hxe : e*x^5 ≤ e := mul_le_of_le_one_right he.le
    (by simpa using h.pow (show 0 ≤ 5 by decide))
  have hsum : p.ε + p.φ ≤ (b.s+b.P)*e := by
    rw [add_mul, hε]
    exact add_le_add le_rfl (hφ.trans (mul_le_mul_of_nonneg_left hxe hP))
  have hsum0 : 0 ≤ p.ε + p.φ :=
    add_nonneg p.ε_nonneg (mul_nonneg (by positivity) p.hν.le)
  have hfixed : p.fixedCost = b.F*e := by
    rw [Thresholds.fixedCost, h₂, hε, F]
    ring
  have hmove : p.movedCost ≤ b.J*(e*x^5) := by
    rw [Thresholds.movedCost,h₂]
    have hsq : (p.ε+p.φ)^2 ≤ (b.s+b.P)^2*(e*x^5) := by
      apply (pow_le_pow_left₀ hsum0 hsum 2).trans
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left (sq_small he he') (sq_nonneg _)
    apply le_trans (mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_left hsq (show 0 ≤ 2*b.C^3 by positivity))
      (mul_le_mul_of_nonneg_left hφ (sq_nonneg b.C)))
      (show 0 ≤ 4*(2*b.C)+1 by positivity))
    unfold J
    exact le_of_eq (by ring)
  refine ⟨hsize,hN,?_,?_,?_⟩
  · change p.B * (4*e*x^5) ≤ 1/2
    apply le_trans _ h.old
    exact (mul_le_mul h₁
      (show 4*e*x^5 ≤ 4*x from by nlinarith only [hxe,h.e_small he'])
      (by positivity) hB).trans_eq (by ring)
  · change p.C*(p.ε+p.φ) ≤ 1/2
    rw [h₂]
    exact (mul_le_mul_of_nonneg_left (hsum.trans
      (mul_le_mul_of_nonneg_left (h.e_small he') (by positivity))) hC).trans
      (by rw [← mul_assoc]; exact h.new)
  · have hmoved : p.movedCost ≤ p.t := by
      apply hmove.trans
      calc
        _ = (b.J*x^2)*(e*x^3) := by ring
        _ ≤ b.τ*(e*x^3) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact (mul_le_mul_of_nonneg_left
            (by simpa using h.pow (show 1 ≤ 2 by decide)) b.J0).trans h.moved
        _ = _ := by change _ = b.τ*e*x^3; ring
    have hkept : (k : ℝ)*p.fixedCost ≤ (n : ℝ)*p.t := by
      rw [hfixed]
      apply le_of_mul_le_mul_right _ (pow_pos hx 3)
      calc
        _ = ((k : ℝ)*x^2)*(b.F*x)*e := by ring
        _ ≤ 2*(b.F*x)*e := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hk (mul_nonneg b.F0 hx.le)) he.le
        _ ≤ b.τ*e := mul_le_mul_of_nonneg_right (by rw [← mul_assoc]; exact h.fixed) he.le
        _ ≤ ((n : ℝ)*x^6)*(b.τ*e) := le_mul_of_one_le_left (by positivity) hm
        _ = _ := by change _ = n*(b.τ*e*x^3)*x^3; ring
    change (k : ℝ)*p.fixedCost + n*p.movedCost ≤ 2*p.t*n
    exact (add_le_add hkept (mul_le_mul_of_nonneg_left hmoved (Nat.cast_nonneg n))).trans_eq
      (by ring)


theorem make_mixed (h : b.Small D x) (he : 0 < e) (he' : e ≤ x^5)
    (hn : 0 < n) (k : ℕ) :
    let p := b.make h.pos he hn k
    p.μ*(p.U+p.b)^2 + mixingCost p ≤ p.d := by
  intro p
  have hw : b.w*e ≤ 1 :=
    (mul_le_mul_of_nonneg_left (h.e_small he') b.w0).trans h.width
  have hu := b.hu
  have ha := b.a0
  have hw' := b.w0
  have h₁ : b.μ*(b.U+b.w*e)^2 ≤ b.d/2 := by
    apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (by positivity : 0 ≤ b.U+b.w*e) (add_le_add le_rfl hw) 2) b.μ0.le).trans_eq
    unfold μ
    field_simp
    ring
  have h₂ : mixingCost p ≤ b.d/2 := by
    apply le_trans _ h.mixed
    apply le_trans _ (mul_le_mul_of_nonneg_left (h.e_small he') b.mix0)
    change b.U*(b.a*e+b.a*e) + b.U*(b.a*e+b.a*e+b.w*e) +
      b.w*e*(b.U+b.w*e) ≤ _
    apply le_trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (add_le_add (le_refl b.U) hw) (by positivity)))
    unfold mix
    exact le_of_eq (by ring)
  exact (add_le_add h₁ h₂).trans_eq (by change _ = b.d; ring)

theorem make_sampling (h : b.Small D x) (he : 0 < e) (he' : e ≤ x^5)
    (hD : 0 ≤ D) {f : ℝ} (hf : f ≤ e^2) (hn : 0 < n) (k : ℕ)
    (hm : 1 ≤ (n : ℝ)*x^6) (hm' : (n : ℝ)*x^6 ≤ 2) :
    let p := b.make h.pos he hn k
    (p.m : ℝ)*f + 8*D*x^2 + 3*p.b/(p.m*p.t) ≤ 1/2 := by
  intro p
  have hx := h.pos
  have hτ := b.τ0
  have hw := b.w0
  have h₁ : (n : ℝ)*f ≤ 2*x := by
    have h₀ : f ≤ x^7 := by
      apply hf.trans
      apply (pow_le_pow_left₀ he.le he' 2).trans
      rw [← pow_mul]
      exact h.pow (by decide)
    exact (mul_le_mul_of_nonneg_left h₀ (Nat.cast_nonneg _)).trans
      (by rw [show 7 = 6+1 from rfl, pow_succ, ← mul_assoc]
          exact mul_le_mul_of_nonneg_right hm' hx.le)
  have h₂ : 8*D*x^2 ≤ 8*D*x := mul_le_mul_of_nonneg_left
    (by simpa using h.pow (show 1 ≤ 2 by decide)) (by positivity)
  have h₃ : 3*p.b/(p.m*p.t) ≤ 3*b.w/b.τ*x := by
    change 3*(b.w*e)/(n*(b.τ*e*x^3)) ≤ _
    apply (div_le_iff₀ (by positivity)).mpr
    have h₄ := hm.trans (mul_le_mul_of_nonneg_left
      (h.pow (show 4 ≤ 6 by decide)) (Nat.cast_nonneg _))
    apply le_trans (le_mul_of_one_le_right (by positivity) h₄)
    exact le_of_eq (by field_simp; ring)
  exact (add_le_add (add_le_add h₁ h₂) h₃).trans
    (by rw [← add_mul, ← add_mul]; exact h.sample)

theorem make_division (h : b.Small D x) (he : 0 < e) (he' : e ≤ x^5)
    {f : ℝ} (hf : f ≤ e^2) (hn : 0 < n) (k : ℕ) :
    let p := b.make h.pos he hn k
    (4*p.t + 2*(p.r^2+f*p.M^2))/(b.c*b.c*b.c) ≤ p.R := by
  intro p
  have hc := b.hc
  have hx := h.pos
  have h₁ : 2*((b.a*e)^2 + f*(2*b.U)^2) ≤ 4*b.τ*(e*x^3) := by
    calc
      _ ≤ 2*((b.a*e)^2 + e^2*(2*b.U)^2) := by gcongr
      _ = 2*(b.a^2+(2*b.U)^2)*e^2 := by ring
      _ ≤ 2*(b.a^2+(2*b.U)^2)*(e*x^4) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact (sq_small he he').trans (mul_le_mul_of_nonneg_left (h.pow (by decide)) he.le)
      _ = 2*(b.a^2+(2*b.U)^2)*x*(e*x^3) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h.div (by positivity)
  apply (div_le_iff₀ (by positivity)).mpr
  change 4*(b.τ*e*x^3) + 2*((b.a*e)^2 + f*(2*b.U)^2) ≤ x^3*e/2 * _
  exact (add_le_add le_rfl h₁).trans_eq (by unfold τ; ring)

theorem make_truncation (h : b.Small D x) (he : 0 < e) (he' : e ≤ x^5)
    {f : ℝ} (hf : f ≤ e^2) : (b.U^2+b.U+b.U^2)*f ≤ b.τ*e*x^3 := by
  have hu := b.hu
  have hx := h.pos
  calc
    _ ≤ (b.U^2+b.U+b.U^2)*(e*x^4) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (hf.trans (sq_small he he')).trans
        (mul_le_mul_of_nonneg_left (h.pow (by decide)) he.le)
    _ = (b.U^2+b.U+b.U^2)*x*(e*x^3) := by ring
    _ ≤ b.τ*(e*x^3) := mul_le_mul_of_nonneg_right h.trunc (by positivity)
    _ = _ := by ring


theorem ceil_powers {L : ℝ} (hL : 1 ≤ L) (a : ℕ) :
    1 ≤ (⌈L^a⌉₊ : ℝ)*(1/L)^a ∧ (⌈L^a⌉₊ : ℝ)*(1/L)^a ≤ 2 := by
  have hpos := zero_lt_one.trans_le hL
  have hh : 1 ≤ L^a := one_le_pow₀ hL
  rw [div_pow, one_pow, ← mul_div_assoc, mul_one]
  refine ⟨(le_div_iff₀ (by positivity)).mpr ?_, (div_le_iff₀ (by positivity)).mpr ?_⟩
  · rw [one_mul]
    exact Nat.le_ceil _
  · linarith only [hh, Nat.ceil_lt_add_one (pow_nonneg hpos.le a)]

section Construction

open Local

variable {V : Type*} [LinearOrder V] [Fintype V] {H : SimpleGraph V}
    [NeZero N] {g : Regime N} {m : Physical H} {z : ℂ} {M f : ℝ}

/-- Explicit numerical witnesses for the residual step. All tests are
uniform over the lifts. In particular the permitted residual target is
exactly the one used by continuation, with no unspecified multiplicative
loss on the right-hand side. -/
theorem witnesses_with_widths (h : b.Small (lossFactor V M) (1/g.L))
    (hz : g.d.All z) (ha : 12 ≤ g.a) (hN : g.L^7 ≤ (N : ℝ))
    (he : g.eps m z ≤ (1/g.L)^5) (hf₀ : 0 ≤ f) (hf : f ≤ (g.eps m z)^2) :
    ∃ p : Thresholds, p.Admissible N ∧ ScalarTests p g m z M b.c f ∧
      p.U = b.U ∧ p.m = ⌈g.L^6⌉₊ ∧ p.k = ⌈g.L^2⌉₊ ∧ 0 ≤ p.R ∧
      p.R = (1/g.L)^3 * g.eps m z / 2 ∧
      p.r = b.a*g.eps m z ∧ p.b = b.w*g.eps m z ∧ p.M = 2*b.U := by
  have he₀ := g.eps_pos m hz
  have hL := g.log_pos
  have hL₂ : 2 ≤ g.L := by
    have hh := (div_le_div_iff₀ hL (by norm_num : (0:ℝ)<2)).mp h.half
    linarith
  have hsize : (⌈g.L^6⌉₊ : ℝ) ≤ g.L^7 := by
    rw [pow_succ]
    have h₁ := Nat.ceil_lt_add_one (pow_nonneg hL.le 6)
    have h₂ := one_le_pow₀ g.hL (n := 6)
    exact (show (⌈g.L^6⌉₊ : ℝ) ≤ g.L^6*2 by linarith).trans
      (mul_le_mul_of_nonneg_left hL₂ (by positivity))
  have hn : 0 < ⌈g.L^6⌉₊ := Nat.ceil_pos.mpr (by positivity)
  have hN₂ : 2 ≤ N := by
    have hh : 2 ≤ (N : ℝ) := hL₂.trans
      ((by simpa using pow_le_pow_right₀ g.hL (show 1 ≤ 7 by decide) : g.L ≤ g.L^7).trans hN)
    exact_mod_cast hh
  have hN₁ : ⌈g.L^6⌉₊ ≤ N := by exact_mod_cast hsize.trans hN
  let p := b.make h.pos he₀ hn ⌈g.L^2⌉₊
  obtain ⟨hm,hm'⟩ := ceil_powers g.hL 6
  have hk := (ceil_powers g.hL 2).2
  have hp : p.Admissible N := make_admissible h he₀ he hn hN₁ hN₂ hm hk
  refine ⟨p, hp, ?_, rfl, rfl, rfl, ?_, rfl, rfl, rfl, rfl⟩
  · have hU := b.hu
    have hε₁ : g.eps m z ≤ 1 :=
      (h.e_small he).trans (h.half.trans (by norm_num))
    have hfe : f ≤ g.eps m z := hf.trans (by rw [sq]; exact mul_le_of_le_one_right he₀.le hε₁)
    refine ⟨hf₀, hsize.trans (pow_le_pow_right₀ g.hL (by omega)), ?_, ?_, le_rfl, ?_, ?_,
      make_mixed h he₀ he hn _, make_truncation h he₀ he hf, ?_,
      make_division h he₀ he hf hn _⟩
    · have hη := g.d.hb.trans_le hz.2
      have hφ := Scale.phi_bound (B := g.B) (z := z) (n := N*z.im) (u := g.eps m z)
        ha g.hL (by positivity) g.ht (show 0 ≤ height m z from max₀_nonneg ..) rfl
      apply hφ.trans_eq
      change 4*g.eps m z/g.L^5 = 4*g.eps m z*(1/g.L)^5
      rw [div_pow, one_pow, ← mul_div_assoc, mul_one]
    · change 2*g.eps m z + f*(2*b.U) ≤ (2+2*b.U)*g.eps m z
      linarith only [mul_le_mul_of_nonneg_right hfe hU]
    · change (4*b.U+1)*(b.a*g.eps m z) + b.U*b.U*g.eps m z ≤ b.w*g.eps m z
      unfold w
      exact le_of_eq (by ring)
    · change b.d + b.a*g.eps m z + b.w*g.eps m z ≤ b.c*b.c
      have hh := (mul_le_mul_of_nonneg_left (h.e_small he)
        (add_nonneg b.a0 b.w0)).trans h.det
      unfold d at hh ⊢
      linarith only [hh]
    · have hd : 0 ≤ lossFactor V M := by unfold lossFactor; positivity
      have hh := make_sampling h he₀ he hd hf hn ⌈g.L^2⌉₊ hm hm'
      simpa only [p, div_pow, one_pow, ← mul_div_assoc, mul_one] using hh
  · change 0 ≤ (1/g.L)^3 * g.eps m z / 2
    positivity

theorem witnesses (h : b.Small (lossFactor V M) (1/g.L))
    (hz : g.d.All z) (ha : 12 ≤ g.a) (hN : g.L^7 ≤ (N : ℝ))
    (he : g.eps m z ≤ (1/g.L)^5) (hf₀ : 0 ≤ f) (hf : f ≤ (g.eps m z)^2) :
    ∃ p : Thresholds, p.Admissible N ∧ ScalarTests p g m z M b.c f ∧
      p.U = b.U ∧ p.m = ⌈g.L^6⌉₊ ∧ p.k = ⌈g.L^2⌉₊ ∧ 0 ≤ p.R ∧
      p.R = (1/g.L)^3 * g.eps m z / 2 := by
  obtain ⟨p,hp,ht,hu,hm,hk,hr,hR,_⟩ := b.witnesses_with_widths h hz ha hN he hf₀ hf
  exact ⟨p,hp,ht,hu,hm,hk,hr,hR⟩

end Construction
end UniformBounds
end RandomLift.Residual
