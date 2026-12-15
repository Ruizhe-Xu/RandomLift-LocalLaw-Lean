import RandomLift.Local
import RandomLift.Full.Rematch
import RandomLift.Population

/-!
# Residual improvement at a fixed spectral parameter

All averages below use the uniform law on actual labelled lifts, actual
subsets of a fibre and actual permutations of those subsets. The bounds
are stated with finite thresholds so no implicit asymptotic constants
are needed.
-/

noncomputable section

namespace RandomLift.Residual
open Finset RandomLift.Sampling RandomLift.Algebra RandomLift.Blocks
open scoped Matrix.L2OpNorm

section Interaction

/-- Injectivity allows the two sheets to be summed independently without
any multiplicity penalty. -/
theorem sum_injective {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    {f : α → β} (hf : Function.Injective f) (X : β → ℝ) (hx : ∀ x, 0 ≤ X x) :
    ∑ a, X (f a) ≤ ∑ b, X b := by
  rw [← sum_image hf.injOn]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ _ => hx x

theorem sum_sq_injective {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    {f l : α → β} (hf : Function.Injective f) (hl : Function.Injective l)
    (G : Matrix β β ℂ) :
    ∑ x, ∑ y, ‖G (f x) (l y)‖^2 ≤ ∑ u, ∑ v, ‖G u v‖^2 := by
  calc
    _ ≤ ∑ x, ∑ v, ‖G (f x) v‖^2 := sum_le_sum fun x _ =>
      sum_injective hl (fun v => ‖G (f x) v‖^2) (fun _ => sq_nonneg _)
    _ ≤ _ := sum_injective hf (fun u => ∑ v, ‖G u v‖^2)
      (fun _ => sum_nonneg fun _ _ => sq_nonneg _)

variable {V : Type*} [LinearOrder V] [Fintype V] {H : SimpleGraph V} [DecidableRel H.Adj]
  {N : ℕ} [NeZero N] (ω : Lift H N) {z : ℂ} (i j : V)

def wardMass (ω : Lift H N) (z : ℂ) : ℝ :=
  (N : ℝ) / z.im * ∑ l, (Qvertex ω z l).im

/-- R.ward. The unnormalized total Hilbert–Schmidt mass. -/
theorem fullWard (hz : 0 < z.im) :
    ∑ x, ∑ y, ‖green (adjacency ω) z x y‖^2 = wardMass ω z := by
  have hn : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  simp only [ward (adjacency_hermitian ω) hz, Fintype.sum_prod_type, wardMass,
    Qvertex, Complex.div_natCast_im, Complex.im_sum, ← sum_div]
  field_simp
  ring

/-- R.ward in the normalization of the empirical vertex array. -/
theorem normalizedWard (hz : 0 < z.im) :
    (∑ x, ∑ y, ‖green (adjacency ω) z x y‖^2) / (N : ℝ)^2 =
      (∑ l, (Qvertex ω z l).im) / (N * z.im) := by
  have hn : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [fullWard ω hz, wardMass]
  field_simp
  ring


omit [NeZero N] in
theorem pairCross_nonneg (x y : Fin N) : 0 ≤ pairCross ω z i j x y := by
  simp only [pairCross]
  split <;> positivity

theorem totalCross (hz : 0 < z.im) :
    ∑ x, ∑ y, pairCross ω z i j x y ≤ 4 * wardMass ω z := by
  let f : Fin N → V × Fin N := fun x => (i,x)
  let l : Fin N → V × Fin N := fun x => (j,edgePerm ω i j x)
  let g := green (adjacency ω) z
  have hf : Function.Injective f := fun _ _ he => congrArg Prod.snd he
  have hl : Function.Injective l := fun _ _ he =>
    (edgePerm ω i j).injective (congrArg Prod.snd he)
  rw [← fullWard ω hz]
  calc
    _ ≤ ∑ x, ∑ y, (‖g (f x) (f y)‖^2 + ‖g (f x) (l y)‖^2
        + ‖g (l x) (f y)‖^2 + ‖g (l x) (l y)‖^2) := by
      apply sum_le_sum
      intro x _
      apply sum_le_sum
      intro y _
      simp only [pairCross]
      split
      · positivity
      · exact le_rfl
    _ ≤ _ := by
      simp only [sum_add_distrib]
      unfold g
      linarith only [sum_sq_injective hf hf (green (adjacency ω) z),
        sum_sq_injective hf hl (green (adjacency ω) z),
        sum_sq_injective hl hf (green (adjacency ω) z),
        sum_sq_injective hl hl (green (adjacency ω) z)]

def interaction (ω : Lift H N) (z : ℂ) (i j : V) (ν : ℝ) (s : Finset (Fin N)) : ℝ :=
  (ν^2)⁻¹ * ∑ x ∈ s, ∑ y ∈ s, pairCross ω z i j x y

def crossCost (ω : Lift H N) (z : ℂ) (m : ℕ) (ν : ℝ) : ℝ :=
  (ν^2)⁻¹ * ((m : ℝ)*(m-1 : ℝ) / ((N : ℝ)*((N : ℝ)-1)) * (4 * wardMass ω z))

omit [NeZero N] in
theorem interaction_nonneg (ν : ℝ) (s : Finset (Fin N)) :
    0 ≤ interaction ω z i j ν s :=
  mul_nonneg (by positivity) (sum_nonneg fun x _ => sum_nonneg fun y _ =>
    pairCross_nonneg ω i j x y)

/-- R.cross. The exact two-point inclusion probability occurs here.
The only cost for choosing either endpoint of each edge is a factor four. -/
theorem expectedInteraction (hz : 0 < z.im) {m : ℕ}
    (hm : 0 < m) (hmN : m ≤ N) (hN : 2 ≤ N) (ν : ℝ) :
    avg (samples (Fin N) m) (interaction ω z i j ν) ≤ crossCost ω z m ν := by
  have hc := cross (m := m) (pairCross ω z i j) (fun x => by simp [pairCross])
    (by simpa using hmN) (by simpa using hN)
  rw [Fintype.card_fin] at hc
  unfold interaction crossCost
  rw [avg_mul, hc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply mul_le_mul_of_nonneg_left (totalCross ω i j hz)
  have h₁ : (0 : ℝ) ≤ m - 1 := sub_nonneg.mpr (by exact_mod_cast hm)
  have h₂ : (0 : ℝ) ≤ N - 1 := sub_nonneg.mpr (by exact_mod_cast (show 1 ≤ N by omega))
  positivity

end Interaction

section PairInverse

variable {V : Type*} [LinearOrder V] [Fintype V] {H : SimpleGraph V} [DecidableRel H.Adj]
  {N : ℕ} (ω : Lift H N) (z : ℂ) (i j : V) (s : Finset (Fin N))

def localDet (x : Fin N) : ℂ :=
  pairDet (diag ω z i x) (middle ω z i j x) (headDiag ω z i j x)

def leftCoeff (x : ↥s) : ℂ := headDiag ω z i j x / localDet ω z i j x
def rightCoeff (x : ↥s) : ℂ := diag ω z i x / localDet ω z i j x
def excess (x : ↥s) : ℂ := zeta ω z i j x / localDet ω z i j x

/-- R.pair. Assemble the two-site inverse on the original pairs.
The formula uses one common labelling for all subsequent permutations. -/
theorem originalInverse (hd : ∀ x : ↥s, localDet ω z i j x ≠ 0) :
    IsUnit (pairD ω z i j s) ∧
    (pairD ω z i j s)⁻¹ =
      pairs (leftCoeff ω z i j s) (rightCoeff ω z i j s) 1 + oldError (excess ω z i j s) := by
  have hs (x : ↥s) :
      green (adjacency ω) z (j,edgePerm ω i j x) (i,x) = middle ω z i j x :=
    (green_symm (adjacency_symm ω) z).apply _ _
  suffices hm : pairD ω z i j s *
      (pairs (leftCoeff ω z i j s) (rightCoeff ω z i j s) 1 + oldError (excess ω z i j s))
      = 1 from
    ⟨(Matrix.isUnit_iff_isUnit_det _).mpr (Matrix.isUnit_det_of_right_inverse hm),
      Matrix.inv_eq_right_inv hm⟩
  ext (x|x) (y|y) <;>
    simp [Matrix.mul_apply, Matrix.one_apply, Fintype.sum_sum_type, pairD, slot, pairs,
      oldError, Matrix.diagonal_apply, ite_mul] <;>
    by_cases hxy : x = y
  all_goals try simp [hxy, Ne.symm hxy]
  all_goals
    subst y
    simp only [if_true, ↓reduceIte, leftCoeff, rightCoeff, excess, hs]
    have hdet := hd x
    field_simp
    simp only [localDet, pairDet, zeta, defect, headDiag, middle, diag]
    ring

end PairInverse

section Bounds

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- A two-site block operator is the sum of a diagonal matrix and a
weighted permutation. Neither term loses a factor equal to sample size. -/
def twoSite (a b c : α → ℂ) (σ : Equiv.Perm α) : Matrix (α ⊕ α) (α ⊕ α) ℂ :=
  let P := Matrix.of fun x y => if σ x = y then c x else 0
  Matrix.fromBlocks (Matrix.diagonal a) P P.transpose (Matrix.diagonal b)

def exchange (σ : Equiv.Perm α) : Equiv.Perm (α ⊕ α) :=
  (Equiv.sumCongr σ σ.symm).trans (Equiv.sumComm α α)

theorem twoSite_bound {a b c : α → ℂ} {A B : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (ha : ∀ x, ‖a x‖ ≤ A)
    (hb : ∀ x, ‖b x‖ ≤ A) (hc : ∀ x, ‖c x‖ ≤ B) (σ : Equiv.Perm α) :
    ‖twoSite a b c σ‖ ≤ A+B := by
  let D := Matrix.diagonal (Sum.elim a b)
  have hd : ‖D‖ ≤ A := by
    apply weighted_permutation_bound (e := 1) (c := Sum.elim a b) hA
    · rintro (x|x)
      · exact ha x
      · exact hb x
    · exact fun _ _ => rfl
  have hp : ‖twoSite a b c σ - D‖ ≤ B := by
    apply weighted_permutation_bound (e := exchange σ)
      (c := Sum.elim c (fun y => c (σ.symm y))) hB
    · rintro (x|x)
      · exact hc x
      · exact hc _
    · rintro (x|x) (y|y) <;>
        simp [D, exchange, twoSite, Matrix.diagonal_apply, Equiv.symm_apply_eq, eq_comm]
      all_goals split_ifs with he <;> simp_all
  simpa only [sub_add_cancel, add_comm B A] using
    (norm_add_le _ _).trans (add_le_add hp hd)

theorem original_bound {a b δ : α → ℂ} {A ε : ℝ}
    (hA : 0 ≤ A) (hε : 0 ≤ ε) (ha : ∀ x, ‖a x‖ ≤ A) (hb : ∀ x, ‖b x‖ ≤ A)
    (hd : ∀ x, ‖δ x‖ ≤ ε) :
    ‖pairs a b 1 + oldError δ‖ ≤ A + (1+ε) := by
  have he : pairs a b 1 + oldError δ =
      twoSite a b (fun x => 1 + δ x) 1 := by
    ext (x|x) (y|y) <;> simp [pairs, oldError, twoSite, Matrix.diagonal_apply, eq_comm] <;>
      split_ifs with h <;> simp_all
  rw [he]
  apply twoSite_bound hA (by positivity) ha hb
  intro x
  exact (norm_add_le _ _).trans (add_le_add norm_one.le (hd x))

def mixedDet (a b : α → ℂ) (σ : Equiv.Perm α) (x : α) : ℂ := a x*b (σ x)-1

def mixedInv (a b : α → ℂ) (σ : Equiv.Perm α) :=
  let d := mixedDet a b σ
  twoSite (fun x => b (σ x)/d x) (fun y => a (σ.symm y)/d (σ.symm y))
    (fun x => -1/d x) σ

theorem right_action (a b : α → ℂ) (σ : Equiv.Perm α)
    (X : Matrix (α ⊕ α) (α ⊕ α) ℂ) (x : α) (y : α ⊕ α) :
    (pairs a b σ * X) (.inr (σ x)) y =
      X (.inl x) y + b (σ x) * X (.inr (σ x)) y := by
  rw [Matrix.mul_apply, Fintype.sum_sum_type]
  simp [pairs, Matrix.diagonal_apply, ite_mul]

theorem mixed_inverse (a b : α → ℂ) (σ : Equiv.Perm α)
    (hd : ∀ x, mixedDet a b σ x ≠ 0) :
    pairs a b σ * mixedInv a b σ = 1 := by
  ext (x|x) (y|y)
  · rw [left_action]
    simp [mixedInv, twoSite, Matrix.one_apply, Matrix.diagonal_apply]
    by_cases he : x = y
    · subst y
      simp
      have h := hd x
      field_simp
      unfold mixedDet
      ring
    · simp [he, Ne.symm he]
  · rw [left_action]
    simp [mixedInv, twoSite, Matrix.one_apply, Matrix.diagonal_apply]
    split <;> ring
  · obtain ⟨x, rfl⟩ := σ.surjective x
    rw [right_action]
    simp [mixedInv, twoSite, Matrix.one_apply, Matrix.diagonal_apply]
    by_cases he : x = y
    · subst y; simp; ring
    · simp [he, Ne.symm he]
  · obtain ⟨x, rfl⟩ := σ.surjective x
    rw [right_action]
    simp [mixedInv, twoSite, Matrix.one_apply, Matrix.diagonal_apply]
    by_cases he : σ x = y
    · subst y
      simp
      have h := hd x
      field_simp
      unfold mixedDet
      ring
    · simp [he]

theorem mixed_bound {a b : α → ℂ} {A μ : ℝ} (σ : Equiv.Perm α)
    (hA : 0 ≤ A) (hμ : 0 < μ) (ha : ∀ x, ‖a x‖ ≤ A) (hb : ∀ x, ‖b x‖ ≤ A)
    (hd : ∀ x, μ ≤ ‖mixedDet a b σ x‖) :
    IsUnit (pairs a b σ) ∧ ‖(pairs a b σ)⁻¹‖ ≤ A/μ + 1/μ := by
  have hm := mixed_inverse a b σ fun x => norm_pos_iff.mp (hμ.trans_le (hd x))
  refine ⟨(Matrix.isUnit_iff_isUnit_det _).mpr (Matrix.isUnit_det_of_right_inverse hm), ?_⟩
  rw [Matrix.inv_eq_right_inv hm]
  apply twoSite_bound (by positivity) (by positivity)
  · intro x
    rw [norm_div]
    exact div_le_div₀ hA (hb _) hμ (hd _)
  · intro y
    rw [norm_div]
    exact div_le_div₀ hA (ha _) hμ (hd _)
  · intro x
    rw [norm_div, norm_neg, norm_one]
    exact div_le_div₀ zero_le_one le_rfl hμ (hd _)

end Bounds

/-- Scalar input for the fixed-size estimate. Here m is the sample size,
k is the fixed-point cutoff, t is the target defect scale and R is the
target residual. The two determinant margins d, μ protect original and
new pairs respectively. The interaction threshold is ν. -/
structure Thresholds where
  m : ℕ
  k : ℕ
  t : ℝ
  R : ℝ
  U : ℝ
  r : ℝ
  M : ℝ
  b : ℝ
  d : ℝ
  μ : ℝ
  ν : ℝ
  ht : 0 < t
  hU : 0 ≤ U
  hb : 0 ≤ b
  hd : 0 < d
  hμ : 0 < μ
  hν : 0 < ν
  hm : 0 < m

namespace Thresholds

variable (p : Thresholds)

def A : ℝ := p.U / p.d
def ε : ℝ := p.b / p.d
def B : ℝ := p.A + (1+p.ε)
def C : ℝ := p.A/p.μ + 1/p.μ
def φ : ℝ := 2*p.B^2*p.ν
def fixedCost : ℝ := (4*(2*p.C)+1)*(p.C^2*p.ε)
def movedCost : ℝ := (4*(2*p.C)+1)*(2*p.C^3*(p.ε+p.φ)^2 + p.C^2*p.φ)

theorem A_nonneg : 0 ≤ p.A := div_nonneg p.hU p.hd.le
theorem ε_nonneg : 0 ≤ p.ε := div_nonneg p.hb p.hd.le
theorem B_nonneg : 0 ≤ p.B := add_nonneg p.A_nonneg (add_nonneg zero_le_one p.ε_nonneg)
theorem C_nonneg : 0 ≤ p.C :=
  add_nonneg (div_nonneg p.A_nonneg p.hμ.le) (div_nonneg zero_le_one p.hμ.le)
theorem fixedCost_nonneg : 0 ≤ p.fixedCost := by
  have hC := p.C_nonneg
  have he := p.ε_nonneg
  unfold fixedCost
  positivity

/-- These are finite inequalities on scales only. -/
structure Admissible (N : ℕ) : Prop where
  size : p.m ≤ N
  sheets : 2 ≤ N
  oldSmall : p.B*p.ν ≤ 1/2
  newSmall : p.C*(p.ε+p.φ) ≤ 1/2
  cutoff : (p.k : ℝ)*p.fixedCost + p.m*p.movedCost ≤ 2*p.t*p.m

end Thresholds

section Detection

variable {V : Type*} [LinearOrder V] [Fintype V] {H : SimpleGraph V} [DecidableRel H.Adj]
  {N : ℕ} [NeZero N] {ω : Lift H N} {z : ℂ} {i j : V}
  {p : Thresholds} {bad : Finset (Fin N)}

/-- Uniform deterministic inputs on a single graph. All hypotheses refer
to the initial graph. No assumption involves the resampled graph, sampled
matrices, erasure fibres, event probabilities, or their cardinalities. -/
structure Regular (ω : Lift H N) (z : ℂ) (i j : V) (bad : Finset (Fin N))
    (p : Thresholds) : Prop where
  entry : EntryBound ω z p.U
  fluct : Fluct ω z i j bad p.r p.M
  numerator : pairAvg ω z i j ≠ 0
  prior : (4*p.U+1)*p.r + ‖pairAvg ω z i j‖*‖Qvertex ω z j‖*‖edgeR ω z i j‖ ≤ p.b
  det : ∀ x, x ∉ bad → p.d ≤ ‖localDet ω z i j x‖
  mixed : ∀ x, x ∉ bad → ∀ y, y ∉ bad →
    p.μ ≤ ‖(headDiag ω z i j x / localDet ω z i j x) *
      (diag ω z i y / localDet ω z i j y) - 1‖
  truncation : (p.U^2 + p.U + p.U^2) * ((bad.card : ℝ)/N) ≤ p.t
  sampling : (p.m : ℝ)*bad.card / N + crossCost ω z p.m p.ν +
    3*p.b/(p.m*p.t) ≤ 1/2
  division : (4*p.t + 2*(p.r^2 + fraction bad * p.M^2)) /
    (‖pairAvg ω z i j‖ * ‖Qvertex ω z j‖) ≤ p.R

def tests (ω : Lift H N) (z : ℂ) (i j : V) (bad : Finset (Fin N))
    (p : Thresholds) : Finset (Finset (Fin N)) :=
  (samples (Fin N) p.m).filter fun s => Disjoint s bad ∧
    interaction ω z i j p.ν s ≤ 1 ∧ 2*p.t < avg s (fun x => ‖zeta ω z i j x‖)

theorem regular_good (hz : 0 < z.im) (h : H.Adj i j)
    (hr : Regular ω z i j bad p) {x : Fin N} (hx : x ∉ bad) :
    ‖zeta ω z i j x‖ ≤ p.b :=
  (goodDefect hz h hr.numerator hr.fluct hr.entry x hx).trans hr.prior

/-- R.detect. With an excess above 4t on the whole fibre, a uniform
m-subset passes the separation and 2t tests with probability at least 1/2. -/
theorem detect_lift (hz : 0 < z.im) (h : H.Adj i j) (hp : p.Admissible N)
    (hr : Regular ω z i j bad p) (hviol : 4*p.t < meanNorm (zeta ω z i j)) :
    1/2 ≤ ((tests ω z i j bad p).card : ℝ) / (samples (Fin N) p.m).card := by
  let Y := fun x => ‖zeta ω z i j x‖
  let X := fun x => if x ∈ bad then (0 : ℝ) else Y x
  have hY : 4*p.t < avg univ Y := by
    simpa only [avg, meanNorm, card_univ, div_eq_mul_inv, mul_comm, Y] using hviol
  have hX : 3*p.t < avg univ X :=
    truncation bad Y hY (fun x _ => globalDefect hr.entry x)
      (by simpa only [Fintype.card_fin] using hr.truncation)
  refine detect bad X Y (interaction ω z i j p.ν) p.ht p.hb ?_ ?_ hX p.hm
    (by simpa using hp.size) (by simpa using hp.sheets)
    (fun s _ => interaction_nonneg ω i j p.ν s)
    (expectedInteraction ω i j hz p.hm hp.size hp.sheets p.ν) ?_
  · intro x
    by_cases hx : x ∈ bad
    · rw [show X x = 0 from if_pos hx]
      exact ⟨le_rfl, p.hb⟩
    · rw [show X x = Y x from if_neg hx]
      exact ⟨norm_nonneg _, regular_good hz h hr hx⟩
  · intro x
    unfold X
    split
    · exact norm_nonneg _
    · exact le_rfl
  · simpa only [Fintype.card_fin] using hr.sampling

omit [NeZero N] in
theorem interaction_bound {s : Finset (Fin N)} (hν : 0 < p.ν)
    (h : interaction ω z i j p.ν s ≤ 1) : ‖pairW ω z i j s‖ ≤ p.ν := by
  have hh := (inv_mul_le_iff₀ (sq_pos_of_pos hν)).mp h
  rw [mul_one] at hh
  exact le_of_sq_le_sq ((pairW_sq ω z i j s).trans hh) hν.le

/-- R.cancel on actual switched lifts, from scalar data and the
Hilbert–Schmidt separation test alone. -/
theorem cancellation (hz : 0 < z.im) (h : H.Adj i j) (hp : p.Admissible N)
    (hr : Regular ω z i j bad p) {s : Finset (Fin N)} (hbad : Disjoint s bad)
    (hint : interaction ω z i j p.ν s ≤ 1) (σ : Equiv.Perm ↥s) (x : ↥s) :
    ‖zeta (rematch ω h σ) z i j x‖ ≤
      (if σ x = x then p.fixedCost else 0) + p.movedCost := by
  have hg (y : ↥s) : y.val ∉ bad := disjoint_left.mp hbad y.property
  have hd (y : ↥s) : p.d ≤ ‖localDet ω z i j y‖ := hr.det y (hg y)
  have ha (y : ↥s) : ‖leftCoeff ω z i j s y‖ ≤ p.A := by
    rw [leftCoeff, norm_div]
    exact div_le_div₀ p.hU (hr.entry _ _) p.hd (hd y)
  have hb (y : ↥s) : ‖rightCoeff ω z i j s y‖ ≤ p.A := by
    rw [rightCoeff, norm_div]
    exact div_le_div₀ p.hU (hr.entry _ _) p.hd (hd y)
  have hδ (y : ↥s) : ‖excess ω z i j s y‖ ≤ p.ε := by
    rw [excess, norm_div]
    exact div_le_div₀ p.hb (regular_good hz h hr (hg y)) p.hd (hd y)
  obtain ⟨hD,hi⟩ := originalInverse ω z i j s fun y => norm_pos_iff.mp (p.hd.trans_le (hd y))
  have hB : ‖(pairD ω z i j s)⁻¹‖ ≤ p.B := by
    rw [hi]
    exact original_bound p.A_nonneg p.ε_nonneg ha hb hδ
  have hW := interaction_bound (p := p) p.hν hint
  obtain ⟨hM,hC⟩ := mixed_bound σ p.A_nonneg p.hμ ha hb
    (fun y => hr.mixed y (hg y) (σ y) (hg (σ y)))
  have hΦ : 2*p.B^2*‖pairW ω z i j s‖ ≤ p.φ :=
    mul_le_mul_of_nonneg_left hW (by positivity)
  have hcancel := zeta_rematch_bound ω h hz hD (pairDW ω z i j s) hi hB
    ((mul_le_mul_of_nonneg_left hW p.B_nonneg).trans hp.oldSmall)
    hδ hΦ hp.newSmall σ hM hC x
  apply hcancel.trans_eq
  simp only [Thresholds.fixedCost, Thresholds.movedCost]
  split <;> ring

/-- R.rare, allowing the exceptional set to change after the switch.
Only the existence of the test in the initial state is required. -/
theorem rare_lift (hz : 0 < z.im) (h : H.Adj i j) (hp : p.Admissible N)
    (hr : Regular ω z i j bad p) {s : Finset (Fin N)}
    (hs : s ∈ tests ω z i j bad p)
    (E : Finset (Equiv.Perm ↥s))
    (hE : ∀ σ ∈ E, 2*p.t < avg s (fun x => ‖zeta (rematch ω h σ) z i j x‖)) :
    prob E ≤ 1 / (p.k.factorial : ℝ) := by
  obtain ⟨hm,hbad,hint,_⟩ := mem_filter.mp hs
  have hcard := mem_samples.mp hm
  apply rarePermutation E (fun σ x => ‖zeta (rematch ω h σ) z i j x‖) p.k p.fixedCost_nonneg
    (δ := p.movedCost) (t := p.t) _ (cancellation hz h hp hr hbad hint)
  · intro σ hσ
    have hc : 0 < (s.card : ℝ) := Nat.cast_pos.mpr (hcard.symm ▸ p.hm)
    rw [Fintype.card_coe, sum_coe_sort s (fun x => ‖zeta (rematch ω h σ) z i j x‖)]
    exact (lt_div_iff₀ hc).mp (hE σ hσ)
  · rw [Fintype.card_coe, hcard]
    exact hp.cutoff

/-- R.improve for one directed edge. The numerical constant is exactly
the reciprocal of the uniform detection lower bound, namely two. -/
theorem improve (hz : 0 < z.im) (h : H.Adj i j) (hp : p.Admissible N)
    (good : Finset (Lift H N)) (excluded : Lift H N → Finset (Fin N))
    (hr : ∀ η ∈ good, Regular η z i j (excluded η) p) :
    prob (good.filter fun η => p.R < ‖edgeR η z i j‖) ≤ 2*(1 / (p.k.factorial : ℝ)) := by
  let J := good.filter fun η => 4*p.t < meanNorm (zeta η z i j)
  have hsub : (good.filter fun η => p.R < ‖edgeR η z i j‖) ⊆ J := by
    intro η hη
    obtain ⟨hg, hv⟩ := mem_filter.mp hη
    have hd := hr η hg
    refine mem_filter.mpr ⟨hg, ?_⟩
    by_contra! hn
    apply (not_le_of_gt hv)
    refine (reduce hz h hd.numerator hd.fluct).trans (le_trans ?_ hd.division)
    exact div_le_div_of_nonneg_right (add_le_add hn le_rfl) (by positivity)
  have hle : prob (good.filter fun η => p.R < ‖edgeR η z i j‖) ≤ prob J :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card hsub)) (by positivity)
  apply hle.trans
  refine transfer_single h J (samples (Fin N) p.m)
    (fun η => tests η z i j (excluded η) p) (by positivity)
    (samples_pos (by simpa using hp.size)) (fun _ _ => filter_subset _ _) ?_ ?_
  · intro η hη
    obtain ⟨hg, hv⟩ := mem_filter.mp hη
    exact detect_lift hz h hp (hr η hg) hv
  · intro η hη s hs
    apply rare_lift hz h hp (hr η (mem_filter.mp hη).1) hs
    intro σ hσ
    exact (mem_filter.mp (mem_filter.mp hσ).2.2).2.2.2

end Detection

section Union

open Continuation
open scoped Classical

variable {V : Type*} [LinearOrder V] [Fintype V] {H : SimpleGraph V} [DecidableRel H.Adj]
  {N : ℕ} [NeZero N] {z : ℂ} {p : Thresholds} {L : ℝ}

/-- R.improve, in the event format consumed by the continuation argument.
The factor |V|² pays for the directed-edge union. The measure is normalized
by the full labelled space even when s is a proper good-geometry event. -/
theorem improve_all (s : Finset (Lift H N)) (r : ℕ) (m : Local.Physical H)
    (B : Scale.Bands) (ε : ℂ → ℝ) (excluded : Lift H N → V → Finset (Fin N))
    (hz : 0 < z.im) (hp : p.Admissible N) (hR : 0 ≤ p.R) (ht : p.R ≤ (1/L)^3 * ε z / 2)
    (hr : ∀ ω ∈ s, (Local.tests ω r m B ε).Omega 1 z → ∀ i j, H.Adj i j →
      Regular ω z i j (excluded ω i) p) :
    ((event s (fun ω => (Local.tests ω r m B ε).BadR L z)).card : ℝ) ≤
      (Fintype.card V : ℝ)^2 * (2 * (1 / (p.k.factorial : ℝ))) * Fintype.card (Lift H N) := by
  let good := event s fun ω => (Local.tests ω r m B ε).Omega 1 z
  let bad := fun (e : V × V) (ω : Lift H N) =>
    H.Adj e.1 e.2 ∧ (Local.tests ω r m B ε).Omega 1 z ∧ p.R < ‖edgeR ω z e.1 e.2‖
  let bound := 2 * (1 / (p.k.factorial : ℝ)) * Fintype.card (Lift H N)
  have hu : ∀ e ∈ (univ : Finset (V × V)), ((event s (bad e)).card : ℝ) ≤ bound := by
    rintro ⟨i,j⟩ _
    by_cases h : H.Adj i j
    · have he : event s (bad (i,j)) = good.filter fun ω => p.R < ‖edgeR ω z i j‖ := by
        ext ω
        simp only [mem_event, mem_filter, bad, good, h, true_and, and_assoc]
      rw [he]
      apply (div_le_iff₀ (by positivity : 0 < (Fintype.card (Lift H N) : ℝ))).mp
      apply improve hz h hp good (fun ω => excluded ω i)
      intro ω hω
      exact hr ω (mem_event.mp hω).1 (mem_event.mp hω).2 i j h
    · have he : event s (bad (i,j)) = ∅ := by ext; simp [bad, h]
      rw [he, card_empty, Nat.cast_zero]
      unfold bound
      positivity
  have hc : ∀ ω ∈ s, (Local.tests ω r m B ε).BadR L z →
      ∃ e ∈ (univ : Finset (V × V)), bad e ω := by
    intro ω _ hω
    by_contra hh
    apply (not_le_of_gt hω.2)
    apply le_trans _ ht
    change Local.residue ω z ≤ p.R
    apply max₀_le hR
    rintro ⟨i,j⟩ _
    by_cases h : H.Adj i j
    · rw [if_pos h]
      exact le_of_not_gt fun hv => hh ⟨(i,j), mem_univ _, h, hω.1, hv⟩
    · rw [if_neg h]
      exact hR
  have hcount := Continuation.card_union hc hu
  rw [card_univ, Fintype.card_prod, Nat.cast_mul] at hcount
  simpa only [bound, sq, mul_assoc] using hcount

end Union

end RandomLift.Residual
