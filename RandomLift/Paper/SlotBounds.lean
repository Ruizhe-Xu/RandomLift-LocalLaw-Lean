import RandomLift.Paper.SlotCost
import RandomLift.Paper.Accepted
import RandomLift.Full.PlacedInterior
import RandomLift.Paper.FreezeReady

/-! The finite-dimensional norm and permutation estimates for the actual
collar. The parameter K is a constant, independent of N and of z. -/
noncomputable section
open Matrix Finset RandomLift.Blocks RandomLift.Boundary RandomLift.Sampling
open scoped Matrix.L2OpNorm Classical
namespace RandomLift.Green
open Local
set_option maxHeartbeats 750000
variable {V α κ ν : Type} [Fintype V] [LinearOrder V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {N : ℕ}
    {J : PosEdge H → Type} [∀ e, Fintype (J e)] [∀ e, DecidableEq (J e)]
    [Fintype α] [DecidableEq α] [Fintype κ] [DecidableEq κ] [Fintype ν] [DecidableEq ν]
    {ω : Lift H N} {s : Slots J α N} {r : Groups J → Bool} {x y : Site V N}
    {P : Sites κ ν ω s r x y} {z : ℂ} {K e L u : ℝ}

/-- The estimates on the shell and the old donor pairs that enter the
two perturbations. These quantities are all measurable before rematching. -/
structure Old (P : Sites κ ν ω s r x y) (z : ℂ) (K e L : ℝ) where
  sep : Separation P z
  B0 : 0 ≤ sep.B
  B : sep.B ≤ K
  ε : sep.ε ≤ K * Fintype.card (Groups J) * e
  φ : sep.φ ≤ K * e / L^2
  off : ∀ i j, i ≠ j → ‖P.oldH z i j‖ ≤ K*e
  centered : ∀ j i, ‖P.h z j i - frozenQ ω z r j‖ ≤ K*e
  signed : ∀ i, ‖avg univ (P.h z i) - frozenQ ω z r i‖ ≤ K*e/L^3

structure Traces (P : Sites κ ν ω s r x y) (z : ℂ) (K L : ℝ) : Prop where
  unit : IsUnit (P.A z)
  row : ∀ i, ‖P.left z () i‖ ≤ rowSize K L
  col : ∀ i, ‖P.right z i ()‖ ≤ rowSize K L
  all : ∀ i, ∑ j, ‖(P.A z)⁻¹ i (P.tail j)‖^2 ≤ K
  rowMass : ∑ i, ‖P.left z () i‖^2 ≤ K
  colMass : ∑ i, ‖P.right z i ()‖^2 ≤ K

omit [DecidableEq α] in
theorem Traces.matrices (h : Traces P z K L) (hk : 1 ≤ K)
    (hm : 1 ≤ (Fintype.card (Groups J):ℝ)) :
    ‖(inc P.tail)ᵀ * (P.A z)⁻¹ * inc P.tail‖ ≤ K * Fintype.card (Groups J) ∧
    ‖P.left z‖ ≤ K ∧ ‖P.right z‖ ≤ K := by
  have hp := zero_le_one.trans hk
  have h2 := le_self_pow₀ hk (by decide : 2 ≠ 0)
  refine ⟨?_,le_of_sq_le_sq ((Residual.op_sq_le_hs _).trans ?_) hp,
    le_of_sq_le_sq ((Residual.op_sq_le_hs _).trans ?_) hp⟩
  · rw [restriction]
    apply le_of_sq_le_sq _ (by positivity)
    refine (Residual.op_sq_le_hs _).trans ?_
    calc
      _ ≤ ∑ _i : Groups J, K := sum_le_sum fun i _ => h.all (P.tail i)
      _ = K * Fintype.card (Groups J) := by simp [mul_comm]
      _ ≤ _ := le_self_pow₀ (one_le_mul_of_one_le_of_one_le hk hm) (by decide)
  · simpa using h.rowMass.trans h2
  · simpa using h.colMass.trans h2

theorem slot_bounds (o : Old P z K e L) (h : Traces P z K L) (hk : 1 ≤ K)
    (hl : 16384*K^10 ≤ L) (he : 0 < e) (hm : 1 ≤ (Fintype.card (Groups J):ℝ))
    (hg : (Fintype.card (Groups J):ℝ)^3 * e ≤ K/L^2)
    (hc : Fintype.card (Groups J) ≤ Fintype.card α)
    (ht : 4*Real.exp (-(e/L/16)^2/(4*rowVariance K L e)) + 1/((fixedCut L).factorial:ℝ) ≤ u) :
    ∃ b : Bounds P o.sep (e/L/2) u, b.residual = e/L/16 := by
  have hp := zero_lt_one.trans_le hk
  have hL : 0 < L := by linarith [one_le_pow₀ hk (n:=10)]
  have hL' : 128*K^3 ≤ L := by
    linarith only [hl,pow_le_pow_right₀ hk (by decide : 3 ≤ 10), one_le_pow₀ hk (n:=3)]
  obtain ⟨hu,hv,hw⟩ := h.matrices hk hm
  obtain ⟨hs,hret⟩ := remainder hk hl hm he hg o.B0 o.B
    ((norm_nonneg _).trans o.sep.err) o.ε
    ((show 0 ≤ 2*o.sep.C^2*‖P.K z-o.sep.D‖ by positivity).trans o.sep.interaction) o.φ
    (norm_nonneg _) hu (norm_nonneg _) hv (norm_nonneg _) hw
  refine ⟨{
    unit := h.unit
    small := hs
    n := fixedCut L
    count := hc
    b := rowSize K L
    rb := K*e
    M := K
    b0 := by unfold rowSize; positivity
    rb0 := by positivity
    M0 := hp.le
    row := h.row
    col := h.col
    rowMass := h.rowMass
    colMass := h.colMass
    off := o.off
    d := K*e/L^3
    d0 := by positivity
    t := e/L/16
    W := rowVariance K L e
    t0 := by positivity
    W0 := by unfold rowVariance rowSize; positivity
    centered := o.centered
    varBudget := le_rfl
    signed := o.signed
    residual := e/L/16
    errorBudget := iteration_cost hk hL' he le_rfl le_rfl hret
    probabilityBudget := ht }, rfl⟩

end RandomLift.Green
