import RandomLift.Full.Improvement
import RandomLift.Full.Endpoints
import RandomLift.Full.Donors

/-!
# Ward control of off-block interactions with a fixed collar

The matrix is defined on positions, so its Hilbert–Schmidt energy remains
well defined even for colliding samples. The proof integrates a single
independent sheet after fixing the other position, then sums the estimates.
-/
noncomputable section
open Finset RandomLift.Sampling
open scoped Matrix.L2OpNorm
namespace RandomLift.Green

variable {V α : Type} [Fintype V] [LinearOrder V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {N : ℕ}
    {J : PosEdge H → Type} [∀ e, Fintype (J e)] [∀ e, DecidableEq (J e)]
    [Fintype α] [DecidableEq α]

def donorTag {T D : Type} : T ⊕ D × Bool → Option D
  | .inl _ => none
  | .inr d => some d.1

variable (ω : Lift H N) (z : ℂ) (F : Finset (V × Fin N)) (r : Groups J → Bool) (a : α)

abbrev Position (F : Finset (V × Fin N)) (J : PosEdge H → Type) (a : α) :=
  ↥F ⊕ DonorIndex J a × Bool

def position (u : DonorIndex J a → Fin N) : Position F J a → V × Fin N :=
  Sum.elim Subtype.val (endpoint ω r a u)

def offBlock (u : DonorIndex J a → Fin N) : Matrix (Position F J a) (Position F J a) ℂ :=
  Matrix.of fun i j => if donorTag i = donorTag j then 0
    else green (adjacency ω) z (position ω F r a u i) (position ω F r a u j)

def energy (φ : ℝ) (u : DonorIndex J a → Fin N) : ℝ :=
  (∑ i, ∑ j, ‖offBlock ω z F r a u i j‖^2) / φ^2

theorem energy_nonneg (φ : ℝ) (u : DonorIndex J a → Fin N) : 0 ≤ energy ω z F r a φ u := by
  unfold energy
  positivity

variable [NeZero N] {I : ℝ}
private theorem column_avg (hz : 0 < z.im)
    (hIm : ∀ x, (green (adjacency ω) z x x).im ≤ I)
    (i : DonorIndex J a) (b : Bool) (v : (DonorIndex J a → Fin N) → V × Fin N)
    (hv : ∀ u x, v (Function.update u i x) = v u) :
    avg univ (fun u => ‖green (adjacency ω) z (v u) (endpoint ω r a u (i,b))‖^2) ≤
      I / ((N:ℝ)*z.im) := by
  rw [mul_comm (N:ℝ), ← div_div, show (N:ℝ) = (Fintype.card (Fin N) : ℝ) by simp]
  apply coordinate_avg i
  intro u
  simp only [endpoint,hv,Function.update_self]
  refine le_trans (Residual.sum_injective (endpoint_injective ω r i.1 b)
    (fun x => ‖green (adjacency ω) z (v u) x‖^2) (fun _ => sq_nonneg _)) ?_
  rw [ward (adjacency_hermitian ω) hz]
  exact div_le_div_of_nonneg_right (hIm _) hz.le

private theorem row_avg (hz : 0 < z.im)
    (hIm : ∀ x, (green (adjacency ω) z x x).im ≤ I)
    (i : DonorIndex J a) (b : Bool) (v : V × Fin N) :
    avg univ (fun u => ‖green (adjacency ω) z (endpoint ω r a u (i,b)) v‖^2) ≤
      I / ((N:ℝ)*z.im) := by
  rw [mul_comm (N:ℝ), ← div_div, show (N:ℝ) = (Fintype.card (Fin N) : ℝ) by simp]
  apply coordinate_avg i
  intro u
  simp only [endpoint,Function.update_self]
  refine le_trans (Residual.sum_injective (endpoint_injective ω r i.1 b)
    (fun x => ‖green (adjacency ω) z x v‖^2) (fun _ => sq_nonneg _)) ?_
  rw [ward_col (adjacency_hermitian ω) hz]
  exact div_le_div_of_nonneg_right (hIm _) hz.le


theorem offBlock_avg (hz : 0 < z.im) (hI : 0 ≤ I)
    (hIm : ∀ x, (green (adjacency ω) z x x).im ≤ I)
    (i j : Position F J a) :
    avg univ (fun u => ‖offBlock ω z F r a u i j‖^2) ≤ I / ((N:ℝ)*z.im) := by
  by_cases h : donorTag i = donorTag j
  · simp [offBlock,h,avg]
    positivity
  simp only [offBlock,Matrix.of_apply,if_neg h]
  rcases i with p|⟨i,b⟩ <;> rcases j with q|⟨j,c⟩
  · exact False.elim (h rfl)
  · exact column_avg ω z r a hz hIm j c (fun _ => p.val) (fun _ _ => rfl)
  · exact row_avg ω z r a hz hIm i b q.val
  · have hij : i ≠ j := fun h' => h (congrArg some h')
    exact column_avg ω z r a hz hIm j c (fun u => endpoint ω r a u (i,b)) (by
      intro u x
      simp only [endpoint,Function.update_of_ne hij])

private theorem avg_swap {T U : Type} [Fintype T] [Fintype U] (f : T → U → ℝ) :
    avg univ (fun x => ∑ i, f x i) = ∑ i, avg univ (fun x => f x i) := by
  rw [avg,sum_comm, Finset.sum_div]
  rfl

/-- G.cross with the squared interaction divided by the acceptance threshold. -/
theorem energy_avg (φ : ℝ) (hz : 0 < z.im) (_hφ : 0 < φ) (hI : 0 ≤ I)
    (hIm : ∀ x, (green (adjacency ω) z x x).im ≤ I) :
    avg univ (energy ω z F r a φ) ≤
      ((F.card:ℝ)+2*Fintype.card (DonorIndex J a))^2 * (I/((N:ℝ)*z.im)) / φ^2 := by
  have hsum : avg univ (fun u => ∑ i, ∑ j, ‖offBlock ω z F r a u i j‖^2) ≤
      ((F.card:ℝ)+2*Fintype.card (DonorIndex J a))^2 * (I/((N:ℝ)*z.im)) := by
    rw [avg_swap]
    simp_rw [avg_swap]
    refine (sum_le_sum (s := univ) (fun i _ => sum_le_sum (s := univ) fun j _ =>
      offBlock_avg ω z F r a hz hI hIm i j)).trans ?_
    simp only [Position, sum_const, card_univ, nsmul_eq_mul, Fintype.card_sum,
      Fintype.card_coe, Fintype.card_prod, Fintype.card_bool, Nat.cast_add, Nat.cast_mul,
      Nat.cast_ofNat]
    exact le_of_eq (by ring)
  have ha := div_le_div_of_nonneg_right hsum (sq_nonneg φ)
  unfold energy avg
  rw [← sum_div, div_right_comm]
  exact ha

omit [NeZero N] in
/-- The accepted energy controls the interaction on every indexing of the
same compressed matrix. This requires no probabilistic hypotheses. -/
theorem accepted_op {X : Type} [Fintype X] [DecidableEq X]
    {φ : ℝ} {u : DonorIndex J a → Fin N}
    (hφ : 0 ≤ φ) (hu : energy ω z F r a φ u ≤ 1) (hne : φ ≠ 0)
    {M : Matrix X X ℂ} (e : Position F J a ≃ X)
    (he : ∀ i j, M (e i) (e j) = offBlock ω z F r a u i j) :
    ‖M‖ ≤ φ := by
  have hs := (div_le_iff₀ (sq_pos_of_ne_zero hne)).mp hu
  rw [one_mul] at hs
  apply le_of_sq_le_sq _ hφ
  refine (Residual.op_sq_le_hs M).trans ?_
  rw [← e.sum_comp (fun i => ∑ j, ‖M i j‖^2)]
  refine le_trans (le_of_eq (sum_congr rfl ?_)) hs
  intro i _
  rw [← e.sum_comp (fun j => ‖M (e i) j‖^2)]
  simp only [he]

end RandomLift.Green
end

