import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases

/-!
# Dyson and empirical defect identities

All products below are bilinear in complex coordinates. In particular the
squared fluctuation in the signed defect is a square in ℂ. Absolute values
are introduced only after the linear terms have cancelled. The estimates
record their constants and retain the exact exceptional fraction.
-/

noncomputable section
open scoped BigOperators Matrix
namespace RandomLift.Algebra

/-- The final argument is the sum along nonbacktracking successors. -/
def residual (q z tail : ℂ) : ℂ := -1 / q - z - tail

def defect (a b c : ℂ) : ℂ := b ^ 2 - b - a * c

def donor (a b c : ℂ) : ℂ := c - b ^ 2 / a

def pairDet (a b c : ℂ) : ℂ := a * c - b ^ 2

section Dyson
variable {m q z s t : ℂ}

/-- T.identity, exact difference before clearing the linearized operator. -/
theorem residual_diff (hq : q ≠ 0) (hm : m ≠ 0) :
    residual q z s - residual m z t =
      (q - m) / (q * m) - (s - t) := by
  unfold residual
  field_simp
  ring

/-- T.identity, exact nonlinear remainder after subtracting a physical solution. -/
theorem linearize (hq : q ≠ 0) (hm : m ≠ 0) (h : residual m z t = 0) :
    (q - m) - m ^ 2 * (s - t) =
      m ^ 2 * residual q z s + (q - m) ^ 2 / q := by
  have hd := residual_diff (s := s) (z := z) (t := t) hq hm
  rw [h, sub_zero] at hd
  rw [hd]
  field_simp
  ring

/-- T.identity, the nonzero denominator connecting an edge to its head. -/
theorem head_identity {e r j : ℂ} (he : e ≠ 0)
    (hj : 1 / j = 1 / e - r) :
    1 - e * r = e / j := by
  calc
    _ = e * (1 / e - r) := by field_simp
    _ = e / j := by rw [← hj]; ring

/-- Reversal of the weighted edge, used for the bipartite balance. -/
theorem reciprocal {i j e r : ℂ} (hi : i ≠ 0) (hj : j ≠ 0)
    (he : e ≠ 0) (hr : r ≠ 0)
    (h₁ : 1 / j = 1 / e - r) (h₂ : 1 / i = 1 / r - e) :
    i * e = j * r := by
  have h : e / j = r / i := by
    rw [← head_identity he h₁, ← head_identity hr h₂, mul_comm]
  have hh := (div_eq_div_iff hj hi).mp h
  simpa only [mul_comm] using hh

/-- R.vertex, exact reconstruction after a change of the outgoing sum. -/
theorem vertex_shift (hq : q ≠ 0) (hm : m ≠ 0)
    (h : 1 / q = 1 / m - s) :
    (1 - m * s ≠ 0) ∧ q = m / (1 - m * s) ∧
    q - m = m ^ 2 * s / (1 - m * s) := by
  have h1 := head_identity hm h
  have hd : 1 - m * s ≠ 0 := by rw [h1]; exact div_ne_zero hm hq
  have h2 : q = m / (1 - m * s) := by
    rw [h1]; field_simp
  refine ⟨hd, h2, ?_⟩
  rw [h2]; field_simp; ring

/-- R.defect, reconstruct at the head and use the reverse empirical weight. -/
theorem signedResidual {i j p : ℂ} (_hi : i ≠ 0) (hj : j ≠ 0) (hp : p ≠ 0)
    (h : -1 / j = z + t + (-p / j)) :
    -p * j * residual (-p / i) z t = defect i p j := by
  have ht : t = -1 / j - z + p / j := by
    rw [h]
    ring
  unfold residual defect
  rw [ht]
  field_simp
  ring

/-- B.donor, with the sign appropriate to the convention (A-z)⁻¹. -/
theorem donor_product {a b c : ℂ} (ha : a ≠ 0) :
    a * donor a b c = -b - defect a b c := by
  unfold defect donor
  field_simp
  ring

theorem donor_cancellation {a b c i p w : ℂ} (ha : a ≠ 0) (hp : p = -i * w) :
    a * (donor a b c - w) = -defect a b c - (b - p) - w * (a - i) := by
  rw [mul_sub, donor_product ha, hp]
  ring

theorem donor_centered {a b c i p w : ℂ} (ha : a ≠ 0) (hp : p = -i * w) :
    i * (donor a b c - w) =
      -defect a b c - (b - p) - w * (a - i) - (a - i) * (donor a b c - w) := by
  rw [← donor_cancellation ha hp]
  ring

end Dyson

section Pair
variable {a b c : ℂ}

/-- The off-diagonal inverse entry differs from one by defect / pairDet. -/
theorem pairCoupling (h : pairDet a b c ≠ 0) :
    -b / pairDet a b c = 1 + defect a b c / pairDet a b c := by
  field_simp
  unfold pairDet defect
  ring

theorem pairDet_ne (h : pairDet a b c ≠ 0) (ha : a ≠ 0) :
    donor a b c ≠ 0 := by
  intro hz
  have h1 := donor_product (b := b) (c := c) ha
  rw [hz, mul_zero] at h1
  apply h
  unfold pairDet
  unfold defect at h1
  linear_combination -h1

/-- R.pair, the genuine matrix inverse written via the signed defect. -/
theorem pairInverse (h : pairDet a b c ≠ 0) :
    (!![a,b;b,c] : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ =
    !![c / pairDet a b c, 1 + defect a b c / pairDet a b c;
       1 + defect a b c / pairDet a b c, a / pairDet a b c] := by
  rw [← pairCoupling h]
  apply Matrix.inv_eq_right_inv
  rw [Matrix.mul_fin_two, Matrix.one_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;>
    field_simp <;> (try unfold pairDet) <;> ring

theorem donor_inv (ha : a ≠ 0) :
    (donor a b c)⁻¹ = a / pairDet a b c := by
  have hh : donor a b c = pairDet a b c / a := by
    unfold donor pairDet
    field_simp
    ring
  rw [hh, inv_div]

theorem pairInverse_donor (h : pairDet a b c ≠ 0) (ha : a ≠ 0) (hc : c ≠ 0) :
    (!![a,b;b,c] : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ =
    !![(donor c b a)⁻¹, 1 + defect a b c / pairDet a b c;
       1 + defect a b c / pairDet a b c, (donor a b c)⁻¹] := by
  rw [pairInverse h, donor_inv ha, donor_inv hc]
  unfold pairDet
  rw [mul_comm c a]

theorem pair_defect_zero (h : pairDet a b c ≠ 0)
    (h₁ : ((!![a,b;b,c] : Matrix (Fin 2) (Fin 2) ℂ)⁻¹) 0 1 = 1) :
    defect a b c = 0 := by
  rw [pairInverse h] at h₁
  have h₂ : defect a b c / pairDet a b c = 0 := by
    apply add_left_cancel (a := (1 : ℂ))
    rw [add_zero]
    exact h₁
  exact (div_eq_zero_iff.mp h₂).resolve_right h

end Pair


section Average
variable {ι : Type*} [Fintype ι]

def mean (f : ι → ℂ) : ℂ := (Fintype.card ι : ℂ)⁻¹ * ∑ x, f x

def meanNorm (f : ι → ℂ) : ℝ := (Fintype.card ι : ℝ)⁻¹ * ∑ x, ‖f x‖

theorem mean_const [Nonempty ι] (a : ℂ) : mean (fun _ : ι => a) = a := by
  have h : (Fintype.card ι : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp [mean, nsmul_eq_mul, ← mul_assoc, h]

theorem mean_add (a b : ι → ℂ) :
    mean (fun x => a x + b x) = mean a + mean b := by
  simp [mean, Finset.sum_add_distrib, mul_add]

theorem mean_sub (a b : ι → ℂ) :
    mean (fun x => a x - b x) = mean a - mean b := by
  simp [mean, Finset.sum_sub_distrib, mul_sub]

theorem mean_scale (a : ℂ) (b : ι → ℂ) :
    mean (fun x => a * b x) = a * mean b := by
  unfold mean
  rw [← Finset.mul_sum]
  ring

theorem mean_neg (a : ι → ℂ) :
    mean (fun x => -a x) = -mean a := by
  simp [mean]

theorem norm_mean (a : ι → ℂ) : ‖mean a‖ ≤ meanNorm a := by
  unfold mean meanNorm
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)

theorem norm_mean_le [Nonempty ι] {a : ι → ℂ} {r : ℝ} (ha : ∀ x, ‖a x‖ ≤ r) :
    ‖mean a‖ ≤ r := by
  have hc : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  refine (norm_mean a).trans ?_
  unfold meanNorm
  calc
    _ ≤ (Fintype.card ι : ℝ)⁻¹ * ∑ _x : ι, r :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => ha x) (by positivity)
    _ = r := by simp [nsmul_eq_mul, ← mul_assoc, hc]

/-- Actual fraction of exceptionally located roots. -/
def fraction (bad : Finset ι) : ℝ := (Fintype.card ι : ℝ)⁻¹ * bad.card

theorem norm_mean_exceptional [Nonempty ι] [DecidableEq ι]
    {a : ι → ℂ} {r B : ℝ} (bad : Finset ι) (hr : 0 ≤ r)
    (hg : ∀ x, x ∉ bad → ‖a x‖ ≤ r) (hb : ∀ x, x ∈ bad → ‖a x‖ ≤ B) :
    ‖mean a‖ ≤ r + fraction bad * B := by
  have hc : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  refine (norm_mean a).trans ?_
  unfold meanNorm fraction
  calc
    _ ≤ (Fintype.card ι : ℝ)⁻¹ * ∑ x, (r + if x ∈ bad then B else (0 : ℝ)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      refine Finset.sum_le_sum fun x _ => ?_
      by_cases h : x ∈ bad
      · rw [if_pos h]; exact (hb x h).trans (le_add_of_nonneg_left hr)
      · rw [if_neg h, add_zero]; exact hg x h
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.sum_filter]
      simp [nsmul_eq_mul, mul_add, ← mul_assoc, hc]

/-- The deterministic version of the oscillation bound in R.entries. -/
theorem deviation [Nonempty ι] [DecidableEq ι] {a : ι → ℂ} {r B : ℝ}
    (bad : Finset ι) (hr : 0 ≤ r) (hbound : ∀ x, ‖a x‖ ≤ B)
    (hosc : ∀ x, x ∉ bad → ∀ y, y ∉ bad → ‖a x - a y‖ ≤ r)
    (v : ι) (hv : v ∉ bad) :
    ‖a v - mean a‖ ≤ r + fraction bad * (2 * B) := by
  have h : a v - mean a = mean (fun x => a v - a x) := by
    rw [mean_sub (fun _ => a v) a, mean_const]
  rw [h]
  apply norm_mean_exceptional bad hr (hosc v hv)
  intro x _
  exact (norm_sub_le _ _).trans (by linarith [hbound v, hbound x])

/-- R.defect, the pointwise signed Taylor expansion. -/
theorem defect_taylor (a b c i p j : ℂ) :
    defect a b c = defect i p j + (2*p-1) * (b-p) - i*(c-j) - j*(a-i)
      + (b-p)^2 - (a-i)*(c-j) := by
  unfold defect
  ring

/-- R.defect, exact identity including both fluctuation terms. -/
theorem averageDefect [Nonempty ι] {A B C : ι → ℂ} {i p j : ℂ}
    (hA : mean A = i) (hB : mean B = p) (hC : mean C = j) :
    mean (fun x => defect (A x) (B x) (C x)) =
      defect i p j + mean (fun x => (B x - p)^2) -
      mean (fun x => (A x - i) * (C x - j)) := by
  have hh : (fun x => defect (A x) (B x) (C x)) =
      (fun x => defect i p j + (2*p-1)*(B x-p) - i*(C x-j) - j*(A x-i)
        + (B x-p)^2 - (A x-i)*(C x-j)) := by
    funext x
    exact defect_taylor _ _ _ _ _ _
  rw [hh]
  simp only [mean_sub, mean_add, mean_scale, mean_const, hA, hB, hC, sub_self,
    mul_zero, add_zero, sub_zero]

theorem signedAverage [Nonempty ι] {A B C : ι → ℂ} {i p j z t : ℂ}
    (hA : mean A = i) (hB : mean B = p) (hC : mean C = j)
    (hi : i ≠ 0) (hj : j ≠ 0) (hp : p ≠ 0)
    (h : -1 / j = z + t + (-p / j)) :
    -p * j * residual (-p / i) z t =
      mean (fun x => defect (A x) (B x) (C x)) -
      mean (fun x => (B x - p)^2) + mean (fun x => (A x - i) * (C x - j)) := by
  rw [signedResidual hi hj hp h, averageDefect hA hB hC]
  ring

/-- A coordinatewise envelope indexed by the same bad set for both factors. -/
theorem meanProduct [Nonempty ι] [DecidableEq ι] {a c : ι → ℂ} {r B : ℝ}
    (bad : Finset ι) (ha : ∀ x, x ∉ bad → ‖a x‖ ≤ r)
    (hc : ∀ x, x ∉ bad → ‖c x‖ ≤ r)
    (ha' : ∀ x, x ∈ bad → ‖a x‖ ≤ B) (hc' : ∀ x, x ∈ bad → ‖c x‖ ≤ B) :
    ‖mean (fun x => a x * c x)‖ ≤ r^2 + fraction bad * B^2 := by
  apply norm_mean_exceptional bad (sq_nonneg _)
  · intro x hx
    rw [norm_mul, sq]
    exact mul_le_mul (ha x hx) (hc x hx) (norm_nonneg _) ((norm_nonneg _).trans (ha x hx))
  · intro x hx
    rw [norm_mul, sq]
    exact mul_le_mul (ha' x hx) (hc' x hx) (norm_nonneg _) ((norm_nonneg _).trans (ha' x hx))

/-- Quantitative form of the three oscillation estimates needed in R.reduce.
The global bound M is imposed only on the exceptional set. -/
structure Fluctuations (A B C : ι → ℂ) (i p j : ℂ)
    (bad : Finset ι) (r M : ℝ) : Prop where
  ain : ∀ x, x ∉ bad → ‖A x - i‖ ≤ r
  bin : ∀ x, x ∉ bad → ‖B x - p‖ ≤ r
  cin : ∀ x, x ∉ bad → ‖C x - j‖ ≤ r
  aout : ∀ x, x ∈ bad → ‖A x - i‖ ≤ M
  bout : ∀ x, x ∈ bad → ‖B x - p‖ ≤ M
  cout : ∀ x, x ∈ bad → ‖C x - j‖ ≤ M

theorem defectError [Nonempty ι] [DecidableEq ι] {A B C : ι → ℂ} {i p j : ℂ}
    {bad : Finset ι} {r M : ℝ}
    (hA : mean A = i) (hB : mean B = p) (hC : mean C = j)
    (hf : Fluctuations A B C i p j bad r M) :
    ‖mean (fun x => defect (A x) (B x) (C x)) - defect i p j‖ ≤
      2 * (r^2 + fraction bad * M^2) := by
  have hb := meanProduct (a := fun x => B x - p) (c := fun x => B x - p)
    bad hf.bin hf.bin hf.bout hf.bout
  have hac := meanProduct (a := fun x => A x - i) (c := fun x => C x - j)
    bad hf.ain hf.cin hf.aout hf.cout
  rw [averageDefect hA hB hC, sub_right_comm, add_sub_cancel_left]
  simp only [sq] at hb ⊢
  simp only [sq] at hac
  refine (norm_sub_le _ _).trans ?_
  linarith only [hb, hac]

/-- R.reduce, stated with the actual normalizing denominator. -/
theorem reduceResidual [Nonempty ι] [DecidableEq ι] {A B C : ι → ℂ} {i p j z t : ℂ}
    {bad : Finset ι} {r M : ℝ}
    (hA : mean A = i) (hB : mean B = p) (hC : mean C = j)
    (hi : i ≠ 0) (hj : j ≠ 0) (hp : p ≠ 0)
    (h : -1 / j = z + t + (-p / j))
    (hf : Fluctuations A B C i p j bad r M) :
    ‖residual (-p / i) z t‖ ≤
      (meanNorm (fun x => defect (A x) (B x) (C x)) +
      2 * (r^2 + fraction bad * M^2)) / (‖p‖ * ‖j‖) := by
  apply (le_div_iff₀ (mul_pos (norm_pos_iff.mpr hp) (norm_pos_iff.mpr hj))).mpr
  rw [mul_comm, ← norm_mul, ← norm_mul]
  have hsgn : p * j * residual (-p / i) z t = - defect i p j := by
    rw [← signedResidual hi hj hp h]
    ring
  rw [hsgn, norm_neg]
  have hh := defectError hA hB hC hf
  let zeta := fun x => defect (A x) (B x) (C x)
  calc
    _ = ‖mean zeta - (mean zeta - defect i p j)‖ := by rw [sub_sub_cancel]
    _ ≤ _ := (norm_sub_le _ _).trans (add_le_add (norm_mean zeta) hh)

end Average


section Cancellation

/-- R.cancel, the Lipschitz constant of the signed defect on a bounded box. -/
theorem defect_lipschitz {u v w a b c : ℂ} {M δ : ℝ}
    (hu : ‖u‖ ≤ M) (hv : ‖v‖ ≤ M) (hb : ‖b‖ ≤ M) (hc : ‖c‖ ≤ M)
    (da : ‖u - a‖ ≤ δ) (db : ‖v - b‖ ≤ δ) (dc : ‖w - c‖ ≤ δ) :
    ‖defect u v w - defect a b c‖ ≤ (4*M+1)*δ := by
  have hM : 0 ≤ M := (norm_nonneg _).trans hu
  have hδ : 0 ≤ δ := (norm_nonneg _).trans da
  have h₁ : ‖(v+b)*(v-b)‖ ≤ (M+M)*δ := by
    rw [norm_mul]
    exact mul_le_mul ((norm_add_le _ _).trans (add_le_add hv hb)) db
      (norm_nonneg _) (add_nonneg hM hM)
  have h₂ : ‖u*(w-c)‖ ≤ M*δ := by
    rw [norm_mul]; exact mul_le_mul hu dc (norm_nonneg _) hM
  have h₃ : ‖(u-a)*c‖ ≤ δ*M := by
    rw [norm_mul]; exact mul_le_mul da hc (norm_nonneg _) hδ
  calc
    _ = ‖(v+b)*(v-b) - (v-b) - (u*(w-c) + (u-a)*c)‖ := by
      congr 1
      unfold defect
      ring
    _ ≤ ((M+M)*δ+δ) + (M*δ+δ*M) := by
      apply (norm_sub_le _ _).trans
      exact add_le_add ((norm_sub_le _ _).trans (add_le_add h₁ db))
        ((norm_add_le _ _).trans (add_le_add h₂ h₃))
    _ = _ := by ring

variable {ι κ : Type*} [Fintype ι] {X Y E : Matrix ι ι ℂ} {π : ι → κ} {i : κ}

/-- R.cancel. On a moved block the old coupling has no internal endpoints.
The first-order matrix correction vanishes identically on that block. -/
theorem movedCancellation
    (hX : ∀ u v, π u ≠ π v → X u v = 0)
    (hE : ∀ u v, π u = i → π v = i → E u v = 0)
    {x y : ι} (hx : π x = i) (hy : π y = i) : (X * E * X) x y = 0 := by
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro v _
  by_cases hv : π v = i
  · suffices h : (X * E) x v = 0 by rw [h, zero_mul]
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro u _
    by_cases hu : π u = i
    · rw [hE u v hu hv, mul_zero]
    · rw [hX x u (by rw [hx]; exact Ne.symm hu), zero_mul]
  · rw [hX v y (by rw [hy]; exact hv), mul_zero]

/-- Extract the small error from the first-order expansion on a moved block. -/
theorem movedEntry {δ : ℝ}
    (hX : ∀ u v, π u ≠ π v → X u v = 0)
    (hE : ∀ u v, π u = i → π v = i → E u v = 0)
    {x y : ι} (hx : π x = i) (hy : π y = i)
    (hδ : ∀ u v, ‖(Y - X + X * E * X) u v‖ ≤ δ) : ‖Y x y - X x y‖ ≤ δ := by
  have h := hδ x y
  rw [Matrix.add_apply, Matrix.sub_apply, movedCancellation hX hE hx hy, add_zero] at h
  exact h

/-- The input δ bounds only the remainder after subtracting the first-order
term. The output controls the full defect of the new edge. -/
theorem rematchedDefect {δ M : ℝ}
    (hX : ∀ u v, π u ≠ π v → X u v = 0)
    (hE : ∀ u v, π u = i → π v = i → E u v = 0)
    {x y : ι} (hx : π x = i) (hy : π y = i)
    (hδ : ∀ u v, ‖(Y - X + X * E * X) u v‖ ≤ δ)
    (hM : ∀ u v, ‖X u v‖ ≤ M) (hY : ∀ u v, ‖Y u v‖ ≤ M)
    (h0 : defect (X x x) (X x y) (X y y) = 0) :
    ‖defect (Y x x) (Y x y) (Y y y)‖ ≤ (4*M+1)*δ := by
  have h := defect_lipschitz (hY x x) (hY x y) (hM x y) (hM y y)
    (movedEntry hX hE hx hx hδ) (movedEntry hX hE hx hy hδ) (movedEntry hX hE hy hy hδ)
  rw [h0, sub_zero] at h
  exact h

end Cancellation


section BoundaryMean

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- G.population. Fill rejected positions by zero **after** centering. -/
def truncatedDonor (bad : Finset ι) (A B C : ι → ℂ) (w : ℂ) (x : ι) : ℂ :=
  if x ∈ bad then 0 else donor (A x) (B x) (C x) - w

/-- Pointwise input for the boundary average on tree roots. -/
theorem individualDonor {a b c i p w : ℂ} {e r : ℝ}
    (ha : a ≠ 0) (hp : p = -i * w)
    (he : ‖defect a b c‖ ≤ e) (hv : ‖b - p‖ ≤ r) (hu : ‖a - i‖ ≤ r) :
    ‖donor a b c - w‖ ≤ (e + r + ‖w‖ * r) / ‖a‖ := by
  apply (le_div_iff₀ (norm_pos_iff.mpr ha)).mpr
  rw [mul_comm, ← norm_mul, donor_cancellation ha hp]
  apply (norm_sub_le _ _).trans
  rw [norm_mul]
  apply add_le_add _ (mul_le_mul_of_nonneg_left hu (norm_nonneg _))
  apply (norm_sub_le _ _).trans
  rw [norm_neg]
  exact add_le_add he hv

/-- G.mean. The correlation of the centred denominator and the donor error
is quadratic. The exceptional fraction is kept as a separate additive cost. -/
theorem donorEstimate [Nonempty ι] {A B C : ι → ℂ} {i p j z t w : ℂ}
    {bad : Finset ι} {r M d K : ℝ}
    (hA : mean A = i) (hB : mean B = p) (hC : mean C = j)
    (hi : i ≠ 0) (hj : j ≠ 0) (hp : p ≠ 0)
    (hs : -1 / j = z + t + (-p / j))
    (hw : w = -p / i)
    (hf : Fluctuations A B C i p j bad r M)
    (hr : 0 ≤ r) (hd : 0 ≤ d)
    (hAz : ∀ x, x ∉ bad → A x ≠ 0)
    (hdon : ∀ x, x ∉ bad → ‖donor (A x) (B x) (C x) - w‖ ≤ d)
    (hbad : ∀ x, x ∈ bad → ‖defect (A x) (B x) (C x)‖ ≤ K) :
    ‖mean (truncatedDonor bad A B C w) + w * j * residual w z t‖ ≤
      (r*d + fraction bad * (K + M + ‖w‖*M) +
        2 * (r^2 + fraction bad * M^2)) / ‖i‖ := by
  let X := truncatedDonor bad A B C w
  let ζ := fun x => defect (A x) (B x) (C x)
  let D := fun x => i * X x + ζ x + (B x - p) + w * (A x - i)
  have hw' : p = -i*w := by rw [hw]; field_simp
  have hD : ‖mean D‖ ≤ r*d + fraction bad * (K+M+‖w‖*M) := by
    apply norm_mean_exceptional bad (mul_nonneg hr hd)
    · intro x hx
      have he : D x = -((A x-i)*(donor (A x) (B x) (C x) - w)) := by
        unfold D X ζ truncatedDonor
        rw [if_neg hx, donor_centered (hAz x hx) hw']
        ring
      rw [he, norm_neg, norm_mul]
      exact mul_le_mul (hf.ain x hx) (hdon x hx) (norm_nonneg _) hr
    · intro x hx
      unfold D X ζ truncatedDonor
      rw [if_pos hx, mul_zero, zero_add]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · exact (norm_add_le _ _).trans (add_le_add (hbad x hx) (hf.bout x hx))
      · rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hf.aout x hx) (norm_nonneg _)
  have hDa : mean D = i * mean X + mean ζ := by
    unfold D
    simp only [mean_add, mean_sub, mean_scale, mean_const, hA, hB, sub_self,
      mul_zero, add_zero]
  have hres : i * (w * j * residual w z t) = defect i p j := by
    rw [← signedResidual hi hj hp hs, ← hw]
    nth_rw 1 [hw']
    ring
  apply (le_div_iff₀ (norm_pos_iff.mpr hi)).mpr
  rw [mul_comm, ← norm_mul, mul_add, hres]
  have hEq : i * mean X + defect i p j = mean D - (mean ζ - defect i p j) := by
    rw [hDa]; ring
  change ‖i * mean X + defect i p j‖ ≤ _
  rw [hEq]
  exact (norm_sub_le _ _).trans (add_le_add hD (defectError hA hB hC hf))

/-- G.mean. Replace the full-fibre normalization by the number of
accepted samples and keep the precise correction from renormalization. -/
theorem renormalizeDonor [Nonempty ι] {A B C : ι → ℂ} {w : ℂ}
    {bad : Finset ι} {d : ℝ} (_hd : 0 ≤ d)
    (hg : (Finset.univ \ bad).Nonempty)
    (h : ∀ x, x ∉ bad → ‖donor (A x) (B x) (C x) - w‖ ≤ d) :
    let U := Finset.univ \ bad
    let hbar := (U.card : ℂ)⁻¹ * ∑ x ∈ U, donor (A x) (B x) (C x)
    ‖(hbar - w) - mean (truncatedDonor bad A B C w)‖ ≤ fraction bad * d := by
  intro U hbar
  let X := truncatedDonor bad A B C w
  have hc : (Fintype.card ι : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hU : (U.card : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hg).ne'
  have hs : ∑ x, X x = ∑ x ∈ U, (donor (A x) (B x) (C x) - w) := by
    apply Eq.trans (b := ∑ x ∈ U, X x)
    · exact (Finset.sum_subset (Finset.subset_univ U) (by
        intro x _ hx
        have hb : x ∈ bad := by simpa [U] using hx
        simp [X, truncatedDonor, hb])).symm
    · exact Finset.sum_congr rfl fun x hx => if_neg (Finset.mem_sdiff.mp hx).2
  have hsum : ∑ x, X x = (U.card : ℂ) * (hbar - w) := by
    rw [hs, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    unfold hbar
    rw [mul_sub, mul_inv_cancel_left₀ hU]
  have hnorm : ‖hbar - w‖ ≤ d := by
    have hs' : ‖∑ x, X x‖ ≤ U.card * d := by
      rw [hs]
      apply (norm_sum_le _ _).trans
      exact (Finset.sum_le_sum (fun x hx => h x (Finset.mem_sdiff.mp hx).2)).trans_eq
        (by simp [U, nsmul_eq_mul])
    rw [hsum, norm_mul, Complex.norm_natCast] at hs'
    have hU' : (0:ℝ) < U.card := Nat.cast_pos.mpr (Finset.card_pos.mpr hg)
    exact le_of_mul_le_mul_left hs' hU'
  have hcount : (U.card : ℂ) + bad.card = Fintype.card ι := by
    exact_mod_cast (Finset.card_sdiff_add_card_eq_card (Finset.subset_univ bad))
  have he : (hbar - w) - mean X =
      ((Fintype.card ι : ℂ)⁻¹ * bad.card) * (hbar - w) := by
    rw [mean, hsum]
    field_simp
    linear_combination -(hbar - w) * hcount
  change ‖(hbar - w) - mean X‖ ≤ _
  rw [he, norm_mul, norm_mul, norm_inv, Complex.norm_natCast, Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left hnorm (by positivity)

end BoundaryMean
end RandomLift.Algebra

