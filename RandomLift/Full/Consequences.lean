import RandomLift.Local
import RandomLift.Power

/-! The physical comparison and its spectral consequences. Finite-size version.
The power law and the entire eigenspace statement hold on the very same event. -/
noncomputable section
open Finset Matrix
namespace RandomLift.Local
open Continuation Scale
variable {V : Type*} [LinearOrder V] [Fintype V] {H : SimpleGraph V} [DecidableRel H.Adj]
  {N : ℕ} [NeZero N] {ω : Lift H N} {m : Physical H} {r : ℕ} {M : ℝ}

def height (m : Physical H) (z : ℂ) := max₀ univ (fun i => |(m.vertex z i).im|)

structure Regime (N : ℕ) where
  d : Domain
  B : Bands
  L : ℝ
  a : ℕ
  b : ℕ
  tail : ℝ
  κ : ℝ
  T : ℝ
  hL : 1 ≤ L
  bottom : d.bottom = L^b / N
  bmin : 10*a ≤ b
  hκ : 0 < κ
  absorb : L^(3*a) ≤ (N:ℝ)^(κ/2)
  ht : 0 ≤ tail
  hT : 0 ≤ T
  tail_bound : tail ≤ T * (N:ℝ)^(-κ)

namespace Regime
variable (g : Regime N) (m : Physical H)

def eps (z : ℂ) := epsilon g.B z N g.L g.a (height m z) g.tail
def envelope (z : ℂ) := star g.B z (g.eps m z)
def profile (r : ℕ) (ω : Lift H N) := tests ω r m g.B (g.eps m)
def exponent := min (g.κ/6) (1/15)

omit [NeZero N] in
theorem log_pos : 0 < g.L := lt_of_lt_of_le zero_lt_one g.hL

theorem n_lower {z : ℂ} (hz : g.d.All z) : g.L^g.b ≤ N*z.im := by
  rw [mul_comm]
  exact (div_le_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N) : 0 < (N:ℝ))).mp (g.bottom ▸ hz.2)

omit [DecidableRel H.Adj] in
theorem eps_pos {z : ℂ} (hz : g.d.All z) : 0 < g.eps m z := by
  have hi := g.d.hb.trans_le hz.2
  exact mul_pos (pow_pos g.log_pos _) (raw_pos _ _ (mul_pos (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)) hi) g.ht _)

omit [DecidableRel H.Adj] in
theorem env_pos {z : ℂ} (hz : g.d.All z) : 0 < g.envelope m z :=
  (g.eps_pos m hz).trans_le (star_lower ..)

theorem log_absorb {z : ℂ} (hz : g.d.All z) :
    g.L^(3*g.a) ≤ (N*z.im)^(3/10:ℝ) := by
  have hu : g.L^(10*g.a) ≤ N*z.im :=
    (pow_le_pow_right₀ g.hL g.bmin).trans (g.n_lower hz)
  have hv := Real.rpow_le_rpow (pow_nonneg g.log_pos.le _) hu (by norm_num : (0:ℝ) ≤ 3/10)
  rw [← Real.rpow_natCast_mul g.log_pos.le] at hv
  rw [← Real.rpow_natCast]
  convert hv using 2
  push_cast
  ring

omit [DecidableRel H.Adj] in
theorem envelope_power {z : ℂ} (hz : g.d.All z) (hu : z.im ≤ 1) (hM : 0 ≤ M)
    (hm : ∀ i, ‖m.vertex z i‖ ≤ M) :
    g.envelope m z ≤ 3 * (g.T + Real.sqrt M + 3) * (N*z.im)^(-g.exponent) := by
  have hn : 1 ≤ (N:ℝ)*z.im := (one_le_pow₀ g.hL).trans (g.n_lower hz)
  have hs : height m z ≤ M := max₀_le hM fun i _ => (Complex.abs_im_le_norm _).trans (hm i)
  exact power g.B z hn (mul_le_of_le_one_right (Nat.cast_nonneg N) hu)
    g.hκ g.log_pos g.absorb (g.log_absorb hz) hs g.ht g.hT g.tail_bound

end Regime

variable (g : Regime N) (m : Physical H) (r : ℕ) (ω : Lift H N) (M : ℝ)

def Quantitative : Prop := ∀ z, g.d.All z →
  (∀ x y, ‖green (adjacency ω) z x y - localGreen ω r x y m z‖ ≤
    (1+M)*g.envelope m z) ∧
  (∀ i, ‖Qvertex ω z i - m.vertex z i‖ ≤ 2*M^2*Fintype.card V*g.envelope m z)

def PowerLaw : Prop := ∀ z, g.d.All z → z.im ≤ 1 → ∀ x y,
  ‖green (adjacency ω) z x y - localGreen ω r x y m z‖ ≤
    (1+M)*(3*(g.T+Real.sqrt M+3)) * (N*z.im)^(-g.exponent)

def Delocalized : Prop := ∀ E : ℝ, E ∈ g.d.I → ∀ u : Site V N → ℂ,
  adjacency ω *ᵥ u = (E:ℂ) • u → ∑ x, ‖u x‖^2 = 1 →
  ∀ x, ‖u x‖ ≤ Real.sqrt (M+1) * Real.sqrt (g.L^g.b) / Real.sqrt N

def Conclusions : Prop := Quantitative g m r ω M ∧ PowerLaw g m r ω M ∧ Delocalized g ω M

/-- Assumptions on physical quantities and the deterministic comparison kernels.
Only the final field refers to the lift. -/
structure Bounds : Prop where
  nonneg : 0 ≤ M
  vertex : ∀ z, g.d.All z → ∀ i, ‖m.vertex z i‖ ≤ M
  small : ∀ z, g.d.All z → M*(Fintype.card V * g.envelope m z) ≤ 1/2
  smallest : ∀ E : ℝ, E ∈ g.d.I → (1+M)*g.envelope m (point E g.d.bottom) ≤ 1
  comparison : ∀ z, g.d.All z → (g.profile m r ω).Omega (1/2) z → ∀ x y,
    ‖localEntry ω r x y z (Qedge ω z) - localGreen ω r x y m z‖ ≤ g.envelope m z * M
  diagonal : ∀ z, g.d.All z → (g.profile m r ω).Omega (1/2) z → ∀ x,
    ‖localGreen ω r x x m z‖ ≤ M

variable {g m r ω M}

/-- M.replace. Both estimates have explicit constants. -/
theorem replace (h : Bounds g m r ω M) (ok : uniform g.d (g.profile m r ω)) :
    Quantitative g m r ω M := by
  intro z hz
  have ho := ok z hz
  have hz' := g.d.hb.trans_le hz.2
  have hb := g.env_pos m hz
  have hu : directed ω m z ≤ (1/2) * g.envelope m z := ho.2.1
  have hd : directed ω m z ≤ g.envelope m z := by linarith
  refine ⟨fun x y => ?_, vertex_error ω m z hz' hb.le h.nonneg
    (h.vertex z hz) hd (h.small z hz)⟩
  have hr : 0 ≤ residue ω z := max₀_nonneg _ _
  have he : residue ω z + discrepancy ω r z ≤ 1/2 * g.eps m z := ho.2.2
  have hlo : g.eps m z ≤ g.envelope m z := star_lower ..
  have h₁ := discrepancy_bound ω r x y z
  have h₂ := h.comparison z hz ho x y
  refine (norm_sub_le_norm_sub_add_norm_sub _ (localEntry ω r x y z (Qedge ω z)) _).trans ?_
  linarith only [h₁,h₂,he,hr,hlo,hb]

theorem power_law (h : Bounds g m r ω M) (hq : Quantitative g m r ω M) :
    PowerLaw g m r ω M := by
  intro z hz hu x y
  rw [mul_assoc]
  exact ((hq z hz).1 x y).trans (mul_le_mul_of_nonneg_left
    (g.envelope_power m hz hu h.nonneg (h.vertex z hz)) (by linarith [h.nonneg]))

omit [NeZero N] in
/-- This implication holds simultaneously for arbitrary unit vectors in
every eigenspace with admissible eigenvalue. -/
theorem delocalization (h : Bounds g m r ω M) (ok : uniform g.d (g.profile m r ω))
    (hq : Quantitative g m r ω M) : Delocalized g ω M := by
  intro E hE u he hu x
  let z := point E g.d.bottom
  have hz : g.d.All z := by simp [Domain.All,z,hE]
  have hloc := h.diagonal z hz (ok z hz) x
  have h₁ := ((hq z hz).1 x x).trans (h.smallest E hE)
  have him : (green (adjacency ω) z x x).im ≤ M+1 := by
    refine (Complex.im_le_norm _).trans ?_
    have ht := norm_sub_le_norm_sub_add_norm_sub (green (adjacency ω) z x x)
      (localGreen ω r x x m z) 0
    simp only [sub_zero] at ht
    exact ht.trans (by linarith)
  have h₂ : ‖u x‖^2 ≤ g.d.bottom * (M+1) :=
    (eigentest (adjacency_hermitian ω) g.d.hb he hu x).trans
      (mul_le_mul_of_nonneg_left him g.d.hb.le)
  have h₃ := Real.sqrt_le_sqrt h₂
  rw [Real.sqrt_sq (norm_nonneg _),g.bottom,mul_comm,Real.sqrt_mul (by linarith [h.nonneg]),
    Real.sqrt_div (pow_nonneg g.log_pos.le _),← mul_div_assoc] at h₃
  exact h₃

theorem consequences (h : Bounds g m r ω M) (ok : uniform g.d (g.profile m r ω)) :
    Conclusions g m r ω M := by
  have hq := replace h ok
  exact ⟨hq,power_law h hq,delocalization h ok hq⟩

end RandomLift.Local
