import RandomLift.Population
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Finite concentration inequalities

The exponential moment argument uses finite sums throughout. Arbitrary
nonnegative weights include conditional laws on a finite history.
-/

noncomputable section
open Finset Real
namespace RandomLift.Sampling

variable {α : Type*}

private theorem mgf_calc (M P Q : ℝ → ℝ) (a d : ℝ)
    (hm : ∀ x, 0 < M x) (hp : P 0 = 0)
    (hM : ∀ x, HasDerivAt M (P x) x) (hP : ∀ x, HasDerivAt P (Q x) x)
    (hQ : ∀ x, Q x - 2*a * P x + a^2 * M x ≤ d^2 * M x)
    {s : ℝ} (hs : 0 ≤ s) : M s ≤ M 0 * exp (s^2*d^2/2) := by
  have hF : Antitone (fun x => P x / M x - x*d^2) := by
    apply antitone_of_hasDerivAt_nonpos
      (f' := fun x => (Q x*M x - P x*P x)/(M x)^2 - 1*d^2)
    · intro x
      exact ((hP x).div (hM x) (hm x).ne').sub ((hasDerivAt_id' x).mul_const _)
    · intro x
      change _ - 1*d^2 ≤ (0:ℝ)
      rw [sub_nonpos, one_mul, div_le_iff₀ (sq_pos_of_pos (hm x))]
      nlinarith only [sq_nonneg (P x - a*M x),mul_le_mul_of_nonneg_right (hQ x) (hm x).le]
  have hbound (x : ℝ) (hx : 0 ≤ x) : P x ≤ x*d^2 * M x := by
    have hh : P x / M x - x*d^2 ≤ P 0 / M 0 - 0*d^2 := hF hx
    simpa [hp, sub_nonpos,div_le_iff₀ (hm x)] using hh
  let F := fun x => M x * exp (-(x^2*d^2/2))
  have hder (x : ℝ) : HasDerivAt F ((P x - x*d^2*M x)*exp (-(x^2*d^2/2))) x := by
    have h := (hM x).mul (((((hasDerivAt_id' x).pow 2).mul_const (d^2)).div_const 2).neg.exp)
    convert h using 1
    norm_num
    ring
  have hD : Differentiable ℝ F := fun x => (hder x).differentiableAt
  have hanti : AntitoneOn F (Set.Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici _) hD.continuous.continuousOn hD.differentiableOn
    intro x hx
    rw [(hder x).deriv]
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hbound _ (interior_subset hx)))
      (exp_pos _).le
  have hh : F s ≤ F 0 := hanti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hs) hs
  simpa [F,exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)] using hh

/-- Hoeffding's lemma for a centered interval on a finite weighted space.
The midpoint a need not be zero. No normalization is required. -/
theorem bounded_mgf (u : Finset α) (w Y : α → ℝ) {a d s : ℝ}
    (hw : ∀ i ∈ u, 0 ≤ w i) (hcenter : ∑ i ∈ u, w i * Y i = 0)
    (hband : ∀ i ∈ u, (Y i - a)^2 ≤ d^2) (hs : 0 ≤ s) :
    ∑ i ∈ u, w i * exp (s*Y i) ≤ (∑ i ∈ u, w i) * exp (s^2*d^2/2) := by
  by_cases h : ∃ i ∈ u, 0 < w i
  · obtain ⟨i, hi, hi'⟩ := h
    let A := fun j x => w j * exp (x*Y j)
    let M := fun x => ∑ j ∈ u, A j x
    let P := fun x => ∑ j ∈ u, A j x * Y j
    let Q := fun x => ∑ j ∈ u, A j x * Y j * Y j
    have hm (x : ℝ) : 0 < M x :=
      sum_pos' (fun j hj => mul_nonneg (hw _ hj) (exp_pos _).le)
        ⟨i,hi,mul_pos hi' (exp_pos _)⟩
    have hp : P 0 = 0 := by simpa [P,A] using hcenter
    have hA (j : α) (x : ℝ) : HasDerivAt (A j) (A j x * Y j) x := by
      simpa [A,mul_assoc] using
        (((hasDerivAt_id' x).mul_const (Y j)).exp.const_mul (w j))
    have hM (x : ℝ) : HasDerivAt M (P x) x :=
      HasDerivAt.sum (fun j _ => hA j x)
    have hP (x : ℝ) : HasDerivAt P (Q x) x :=
      HasDerivAt.sum (fun j _ => (hA j x).mul_const (Y j))
    have hQ (x : ℝ) : Q x - 2*a * P x + a^2 * M x ≤ d^2 * M x := by
      unfold Q P M
      rw [mul_sum,mul_sum,mul_sum,← sum_sub_distrib,← sum_add_distrib]
      refine sum_le_sum fun j hj => ?_
      have hnn : 0 ≤ A j x := mul_nonneg (hw _ hj) (exp_pos _).le
      nlinarith only [mul_le_mul_of_nonneg_left (hband j hj) hnn]
    simpa [M,A] using mgf_calc M P Q a d hm hp hM hP hQ hs
  · push_neg at h
    have hz (j : α) (hj : j ∈ u) : w j = 0 := le_antisymm (h j hj) (hw j hj)
    rw [sum_eq_zero (fun j hj => by rw [hz j hj, zero_mul]),sum_eq_zero hz,zero_mul]


/-- A finite sequence of bounded increments. The history need only determine
the preceding partial sum. Empty fibres have zero mass. -/
structure Increments {β : Type*} [DecidableEq β] (u : Finset α) (w : α → ℝ)
    (H : ℕ → α → β) (Y : ℕ → α → ℝ) (d : ℕ → ℝ) (n : ℕ) : Prop where
  history : ∀ j < n, ∀ a, ∃ r, ∀ i ∈ fiber (H j) a u, ∑ k ∈ range j, Y k i = r
  center : ∀ j < n, ∀ a, ∑ i ∈ fiber (H j) a u, w i * Y j i = 0
  band : ∀ j < n, ∀ a, ∃ r, ∀ i ∈ fiber (H j) a u, (Y j i - r)^2 ≤ d j ^ 2

variable {β : Type*} [DecidableEq β] {u : Finset α} {w : α → ℝ}
  {H : ℕ → α → β} {Y : ℕ → α → ℝ} {d : ℕ → ℝ} {n : ℕ}

theorem Increments.neg (h : Increments u w H Y d n) :
    Increments u w H (fun j i => -Y j i) d n where
  history := by
    intro j hj a
    obtain ⟨r,hr⟩ := h.history j hj a
    exact ⟨-r, fun i hi => by rw [sum_neg_distrib,hr i hi]⟩
  center := by
    intro j hj a
    simp_rw [mul_neg,sum_neg_distrib,h.center j hj a,neg_zero]
  band := by
    intro j hj a
    obtain ⟨r,hr⟩ := h.band j hj a
    refine ⟨-r,fun i hi => ?_⟩
    rw [show -Y j i - -r = -(Y j i - r) by ring,neg_sq]
    exact hr i hi

theorem Increments.mgf (h : Increments u w H Y d n)
    (hw : ∀ i ∈ u, 0 ≤ w i) {s : ℝ} (hs : 0 ≤ s) :
    ∑ i ∈ u, w i * exp (s * ∑ k ∈ range n, Y k i) ≤
      (∑ i ∈ u, w i) * exp (s^2 * (∑ k ∈ range n, d k ^ 2) / 2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have prev : Increments u w H Y d n :=
      ⟨fun j hj => h.history j (Nat.lt_succ_of_lt hj),
       fun j hj => h.center j (Nat.lt_succ_of_lt hj),
       fun j hj => h.band j (Nat.lt_succ_of_lt hj)⟩
    have ht : ∀ i ∈ u, H n i ∈ u.image (H n) := fun i hi => mem_image_of_mem _ hi
    let S := fun i => ∑ k ∈ range n, Y k i
    calc
      _ ≤ ∑ i ∈ u, w i * exp (s * S i) * exp (s^2*d n^2/2) := by
        rw [← sum_fiberwise_of_maps_to ht, ← sum_fiberwise_of_maps_to ht
          (fun i => w i * exp (s * S i) * exp (s^2*d n^2/2))]
        apply sum_le_sum
        intro a _
        let v := fiber (H n) a u
        obtain ⟨r,hr⟩ := h.history n (by omega) a
        obtain ⟨z,hz⟩ := h.band n (by omega) a
        have hw' : ∀ i ∈ v, 0 ≤ w i := fun i hi => hw i (mem_fiber.mp hi).1
        have hb := bounded_mgf v w (Y n) hw' (h.center n (by omega) a) hz hs
        calc
          _ = exp (s*r) * (∑ i ∈ v, w i * exp (s*Y n i)) := by
            rw [mul_sum]
            refine sum_congr rfl fun i hi => ?_
            rw [sum_range_succ,hr i hi,mul_add,exp_add]
            ring
          _ ≤ _ := by
            refine (mul_le_mul_of_nonneg_left hb (exp_pos _).le).trans_eq ?_
            rw [sum_mul,mul_sum]
            refine sum_congr rfl fun i hi => ?_
            unfold S
            rw [hr i hi]
            ring
      _ ≤ _ := by
        rw [← sum_mul,sum_range_succ (fun k => d k ^ 2),mul_add,add_div,exp_add,← mul_assoc]
        exact mul_le_mul_of_nonneg_right (ih prev) (exp_pos _).le

/-- The elementary two-sided Chernoff bound for an unnormalized measure. -/
theorem chernoff (u : Finset α) (w X : α → ℝ) {D t : ℝ}
    (hw : ∀ i ∈ u, 0 ≤ w i) (ht : 0 < t) (hD : 0 < D)
    (hp : ∀ s : ℝ, 0 ≤ s → ∑ i ∈ u, w i * exp (s * X i) ≤
      (∑ i ∈ u, w i) * exp (s^2 * D / 2))
    (hn : ∀ s : ℝ, 0 ≤ s → ∑ i ∈ u, w i * exp (s * -X i) ≤
      (∑ i ∈ u, w i) * exp (s^2 * D / 2)) :
    ∑ i ∈ u.filter (fun i => t < |X i|), w i ≤
      (∑ i ∈ u, w i) * (2 * exp (-(t^2)/(2*D))) := by
  let s := t / D
  have hs : 0 ≤ s := by unfold s; positivity
  have id : -(t^2)/(2*D) = s^2 * D / 2 - s*t := by unfold s; field_simp; ring
  rw [id,exp_sub, ← mul_div_assoc, ← mul_div_assoc, le_div_iff₀ (exp_pos _),sum_mul]
  let g := fun i => w i * exp (s*X i) + w i * exp (s * -X i)
  calc
    _ ≤ ∑ i ∈ u.filter (fun i => t < |X i|), g i := by
      refine sum_le_sum fun i hi => ?_
      obtain ⟨hi, hi'⟩ := mem_filter.mp hi
      have hwi := hw i hi
      unfold g
      rcases lt_abs.mp hi' with h|h
      · exact le_add_of_le_of_nonneg
          (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_mul_of_nonneg_left h.le hs)) hwi)
          (mul_nonneg hwi (exp_pos _).le)
      · exact le_add_of_nonneg_of_le (mul_nonneg hwi (exp_pos _).le)
          (mul_le_mul_of_nonneg_left
            (exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith) hs)) hwi)
    _ ≤ ∑ i ∈ u, g i := by
      apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      intro i hi _
      unfold g
      have := hw i hi
      positivity
    _ ≤ _ := by
      unfold g
      rw [sum_add_distrib]
      linarith only [hp s hs,hn s hs]

/-- S.increments, valid also for distributions with zero-weight outcomes. -/
theorem increments (h : Increments u w H Y d n) (hw : ∀ i ∈ u, 0 ≤ w i)
    {t : ℝ} (ht : 0 < t) (hD : 0 < ∑ k ∈ range n, d k ^ 2) :
    ∑ i ∈ u.filter (fun i => t < |∑ k ∈ range n, Y k i|), w i ≤
      (∑ i ∈ u, w i) * (2 * exp (-(t^2)/(2 * ∑ k ∈ range n, d k ^ 2))) := by
  apply chernoff u w _ hw ht hD (fun _ hs => h.mgf hw hs)
  intro s hs
  simpa [sum_neg_distrib] using h.neg.mgf hw hs


/-- For a vanishing sum of squared half-widths each increment is zero
on the support. -/
theorem increments_zero (h : Increments u w H Y d n) (hw : ∀ i ∈ u, 0 ≤ w i)
    (hD : (∑ k ∈ range n, d k ^ 2) = 0) {i : α} (hi : i ∈ u) (hwi : 0 < w i) :
    ∑ k ∈ range n, Y k i = 0 := by
  refine sum_eq_zero fun k hk => ?_
  have hd := (sum_eq_zero_iff_of_nonneg (fun k _ => sq_nonneg (d k))).mp hD k hk
  have hk' := mem_range.mp hk
  let v := fiber (H k) (H k i) u
  have hiv : i ∈ v := mem_fiber.mpr ⟨hi,rfl⟩
  obtain ⟨a,ha⟩ := h.band k hk' (H k i)
  have he (j : α) (hj : j ∈ v) : Y k j = a := by
    have := ha j hj
    nlinarith
  have hp : 0 < ∑ j ∈ v, w j := sum_pos' (fun j hj => hw j (mem_fiber.mp hj).1) ⟨i,hiv,hwi⟩
  have h0 : (∑ j ∈ v, w j) * a = 0 := by
    rw [sum_mul, ← h.center k hk' (H k i)]
    exact sum_congr rfl fun j hj => by rw [he j hj]
  exact (he i hiv).trans ((mul_eq_zero.mp h0).resolve_left hp.ne')

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*} [∀ j, Fintype (A j)]

/-- Factorization of the exponential moment for a finite product law. -/
theorem product_mgf (p X : ∀ j, A j → ℝ) (a d : ι → ℝ)
    (hw : ∀ j i, 0 ≤ p j i) (hn : ∀ j, ∑ i, p j i = 1)
    (hc : ∀ j, ∑ i, p j i * X j i = 0)
    (hb : ∀ j i, (X j i - a j)^2 ≤ (d j)^2) {s : ℝ} (hs : 0 ≤ s) :
    ∑ x : ∀ j, A j, (∏ j, p j (x j)) * exp (s * ∑ j, X j (x j)) ≤
      exp (s^2 * (∑ j, (d j)^2) / 2) := by
  calc
    _ = ∏ j, ∑ i, p j i * exp (s * X j i) := by
      rw [Fintype.prod_sum]
      refine sum_congr rfl fun x _ => ?_
      rw [mul_sum, exp_sum, prod_mul_distrib]
    _ ≤ ∏ j, exp (s^2 * (d j)^2 / 2) := by
      apply prod_le_prod
      · exact fun j _ => sum_nonneg fun i _ => mul_nonneg (hw j i) (exp_pos _).le
      · intro j _
        simpa only [hn,one_mul] using
          bounded_mgf univ (p j) (X j) (fun i _ => hw j i) (hc j) (fun i _ => hb j i) hs
    _ = _ := by
      rw [← exp_sum]
      simp only [div_eq_mul_inv,← sum_mul,← mul_sum]

theorem product_tail (p X : ∀ j, A j → ℝ) (a d : ι → ℝ)
    (hw : ∀ j i, 0 ≤ p j i) (hn : ∀ j, ∑ i, p j i = 1)
    (hc : ∀ j, ∑ i, p j i * X j i = 0)
    (hb : ∀ j i, (X j i - a j)^2 ≤ (d j)^2)
    {t : ℝ} (ht : 0 < t) (hD : 0 < ∑ j, (d j)^2) :
    ∑ x ∈ (univ : Finset (∀ j, A j)).filter (fun x => t < |∑ j, X j (x j)|),
      (∏ j, p j (x j)) ≤ 2 * exp (-(t^2)/(2 * ∑ j, (d j)^2)) := by
  have hmass : (∑ x : ∀ j, A j, ∏ j, p j (x j)) = 1 := by
    rw [← Fintype.prod_sum p]
    simp [hn]
  have hn' (j : ι) : ∑ i, p j i * (-X j i) = 0 := by simp [hc,sum_neg_distrib]
  have hb' (j : ι) (i : A j) : (-X j i - -a j)^2 ≤ (d j)^2 := by
    nlinarith only [hb j i]
  have hh := chernoff univ (fun x : ∀ j, A j => ∏ j, p j (x j))
    (fun x => ∑ j, X j (x j)) (fun x _ => prod_nonneg fun j _ => hw j (x j)) ht hD
  simp only [hmass,one_mul] at hh
  apply hh (fun _ hs => product_mgf p X a d hw hn hc hb hs)
  intro s hs
  simpa only [sum_neg_distrib] using
    product_mgf p (fun j i => -X j i) (fun j => -a j) d hw hn hn' hb' hs

/-- Combine the real and imaginary tails without any independence between
the coordinates. -/
theorem complex_tail (v : Finset α) (p : α → ℝ) (X : α → ℂ)
    {D t : ℝ} (ht : 0 < t) (hp : ∀ i ∈ v, 0 ≤ p i)
    (hre : ∀ r : ℝ, 0 < r → ∑ i ∈ v.filter (fun i => r < |(X i).re|), p i ≤
      2 * exp (-(r^2)/(2 * D)))
    (him : ∀ r : ℝ, 0 < r → ∑ i ∈ v.filter (fun i => r < |(X i).im|), p i ≤
      2 * exp (-(r^2)/(2 * D))) :
    ∑ i ∈ v.filter (fun i => t < ‖X i‖), p i ≤ 4 * exp (-(t^2)/(4 * D)) := by
  classical
  let r := t / √2
  have hr : 0 < r := by unfold r; positivity
  have hr2 : r^2 = t^2/2 := by unfold r; rw [div_pow,sq_sqrt (by norm_num)]
  let R := v.filter fun i => r < |(X i).re|
  let I := v.filter fun i => r < |(X i).im|
  have hs : v.filter (fun i => t < ‖X i‖) ⊆ R ∪ I := by
    intro i hi
    obtain ⟨hi,hi'⟩ := mem_filter.mp hi
    by_contra h
    simp only [R,I,mem_union,mem_filter,hi,true_and,not_or,not_lt] at h
    have h1 := pow_le_pow_left₀ (abs_nonneg _) h.1 2
    have h2 := pow_le_pow_left₀ (abs_nonneg _) h.2 2
    rw [sq_abs] at h1 h2
    have h3 : t^2 < ‖X i‖^2 := by nlinarith
    rw [sq_norm_re_im] at h3
    linarith
  have hv : R ∪ I ⊆ v := union_subset (filter_subset _ _) (filter_subset _ _)
  have hi : 0 ≤ ∑ i ∈ R ∩ I, p i :=
    sum_nonneg fun i hi => hp i (mem_filter.mp (mem_inter.mp hi).1).1
  calc
    _ ≤ ∑ i ∈ R ∪ I, p i :=
      sum_le_sum_of_subset_of_nonneg hs fun i hi _ => hp i (hv hi)
    _ ≤ (∑ i ∈ R, p i) + ∑ i ∈ I, p i := by
      linarith only [sum_union_inter (s₁ := R) (s₂ := I) (f := p),hi]
    _ ≤ _ := by
      have he : -(r^2)/(2*D) = -(t^2)/(4*D) := by rw [hr2]; ring
      change _ + _ ≤ 4 * exp (-(t^2)/(4 * D))
      rw [← he]
      unfold R I
      linarith only [hre r hr,him r hr]


private theorem projected_tail (p : ∀ j, A j → ℝ) (Z : ∀ j, A j → ℂ)
    (a : ι → ℂ) (d : ι → ℝ) (L : ℂ →ₗ[ℝ] ℝ) (hl : ∀ z, |L z| ≤ ‖z‖)
    (hw : ∀ j i, 0 ≤ p j i) (hn : ∀ j, ∑ i, p j i = 1)
    (hc : ∀ j, ∑ i, p j i • Z j i = 0)
    (hb : ∀ j i, ‖Z j i - a j‖ ≤ d j)
    {t : ℝ} (ht : 0 < t) (hD : 0 < ∑ j, (d j)^2) :
    ∑ x ∈ (univ : Finset (∀ j, A j)).filter (fun x => t < |L (∑ j, Z j (x j))|),
      (∏ j, p j (x j)) ≤ 2 * exp (-(t^2)/(2 * ∑ j, (d j)^2)) := by
  simp_rw [map_sum]
  apply product_tail p (fun j i => L (Z j i)) (fun j => L (a j)) d hw hn _ _ ht hD
  · intro j
    simpa only [map_sum,map_smul,map_zero,smul_eq_mul] using congrArg L (hc j)
  · intro j i
    rw [← map_sub, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) ((hl _).trans (hb j i)) 2

/-- S.hoeffding for independent complex variables with arbitrary finite
marginal laws and deterministic complex coefficients. -/
theorem hoeffding (p : ∀ j, A j → ℝ) (X : ∀ j, A j → ℂ) (c : ι → ℂ) (b : ι → ℝ)
    (hw : ∀ j i, 0 ≤ p j i) (hn : ∀ j, ∑ i, p j i = 1)
    (hb : ∀ j i, ‖X j i‖ ≤ b j)
    {t : ℝ} (ht : 0 < t) (hD : 0 < ∑ j, ‖c j‖^2 * (b j)^2) :
    ∑ x ∈ (univ : Finset (∀ j, A j)).filter
        (fun x => t < ‖∑ j, c j * (X j (x j) - ∑ i, (p j i : ℂ) * X j i)‖),
      (∏ j, p j (x j)) ≤ 4 * exp (-(t^2)/(4 * ∑ j, ‖c j‖^2 * (b j)^2)) := by
  let μ j := ∑ i, (p j i : ℂ) * X j i
  let Z := fun j (i : A j) => c j * (X j i - μ j)
  let a j := -(c j * μ j)
  let d j := ‖c j‖ * b j
  have hc (j : ι) : ∑ i, p j i • Z j i = 0 := by
    calc
      _ = c j * (μ j - (∑ i, (p j i : ℂ)) * μ j) := by
        rw [sum_mul]
        unfold Z μ
        rw [← sum_sub_distrib,mul_sum]
        exact sum_congr rfl fun i _ => by rw [Complex.real_smul]; ring
      _ = _ := by rw [← Complex.ofReal_sum,hn,Complex.ofReal_one,one_mul,sub_self,mul_zero]
  have hz (j : ι) (i : A j) : ‖Z j i - a j‖ ≤ d j := by
    have he : Z j i - a j = c j * X j i := by unfold Z a; ring
    rw [he,norm_mul]
    exact mul_le_mul_of_nonneg_left (hb _ _) (norm_nonneg _)
  simp_rw [← mul_pow] at hD ⊢
  refine complex_tail (D := ∑ j, (d j)^2) univ (fun x : ∀ j, A j => ∏ j, p j (x j))
    (fun x => ∑ j, Z j (x j)) ht (fun x _ => prod_nonneg fun j _ => hw j (x j)) ?_ ?_
  · exact fun _ hr => projected_tail p Z a d Complex.reLm Complex.abs_re_le_norm hw hn hc hz hr hD
  · exact fun _ hr => projected_tail p Z a d Complex.imLm Complex.abs_im_le_norm hw hn hc hz hr hD

omit [DecidableEq ι] in
/-- The zero-denominator case of the independent estimate is deterministic. -/
theorem hoeffding_zero (p : ∀ j, A j → ℝ) (X : ∀ j, A j → ℂ) (c : ι → ℂ) (b : ι → ℝ)
    (hb : ∀ j i, ‖X j i‖ ≤ b j) (hD : (∑ j, ‖c j‖^2 * (b j)^2) = 0)
    (x : ∀ j, A j) :
    ∑ j, c j * (X j (x j) - ∑ i, (p j i : ℂ) * X j i) = 0 := by
  refine sum_eq_zero fun j hj => ?_
  have he := (sum_eq_zero_iff_of_nonneg
    (fun j _ => mul_nonneg (sq_nonneg ‖c j‖) (sq_nonneg (b j)))).mp hD j hj
  rcases mul_eq_zero.mp he with h|h
  · rw [norm_eq_zero.mp (sq_eq_zero_iff.mp h),zero_mul]
  · have hz (i : A j) : X j i = 0 :=
      norm_le_zero_iff.mp ((hb _ _).trans_eq (sq_eq_zero_iff.mp h))
    simp [hz]

end RandomLift.Sampling

