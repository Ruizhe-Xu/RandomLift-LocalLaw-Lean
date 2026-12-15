import RandomLift.Geometry
import RandomLift.Resolvent
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Large-modulus expansion by walks

The graph on the second side of the comparison need only be locally finite.
This permits an infinite tree extension. All series are entrywise. Their
absolute convergence and their identification with the finite Green matrix
are proved below.
-/

noncomputable section
open Finset SimpleGraph Matrix
namespace RandomLift.WalkSeries
variable {X Y W : Type*} {G : SimpleGraph X} {F : SimpleGraph Y} {H : SimpleGraph W}
  {z : ℂ} {D : ℝ} {r n : ℕ}

/-- A short walk lives in the union of the two closed balls, even if
there is another component disjoint from either endpoint. -/
theorem support_short {x y : X} (p : G.Walk x y) (hp : p.length < 2 * r + 2)
    {v : X} (hv : v ∈ p.support) : v ∈ pairBall G x y r := by
  classical
  have h := congrArg Walk.length (p.take_spec hv)
  rw [Walk.length_append] at h
  by_cases ht : (p.takeUntil v hv).length ≤ r
  · exact Or.inl (mem_ball_iff_walk.mpr ⟨_, ht⟩)
  · exact Or.inr (ball_symm (mem_ball_iff_walk.mpr ⟨p.dropUntil v hv, by omega⟩))

private theorem exists_cons {a b : X} (p : G.Walk a b) (hp : p.length = n+1) :
    ∃ (v : X) (h : G.Adj a v) (q : G.Walk v b), p = .cons h q := by
  cases p with
  | nil => simp at hp
  | cons h p => exact ⟨_, h, p, rfl⟩

/-- Any walk supported inside the image of an induced embedding lifts to it. -/
theorem lift_supported (f : F ↪g G) {x y : Y} (p : G.Walk (f x) (f y))
    (hp : p.length = n) (hs : ∀ v ∈ p.support, v ∈ Set.range f) :
    ∃ q : F.Walk x y, q.map f.toHom = p := by
  induction n generalizing x with
  | zero =>
    have he : x = y := f.injective (Walk.eq_of_length_eq_zero hp)
    subst x
    cases p with
    | nil => exact ⟨.nil, rfl⟩
    | cons h p => simp at hp
  | succ n ih =>
    obtain ⟨v, h, q, rfl⟩ := exists_cons p hp
    obtain ⟨w, rfl⟩ := hs v (by simp)
    obtain ⟨t, ht⟩ := ih q (by simpa using hp)
      (fun a ha => hs a (by simp [ha]))
    refine ⟨.cons (f.map_rel_iff.mp h) t, ?_⟩
    rw [Walk.map_cons, ht]

section Infinite
variable [DecidableEq X] [LocallyFinite G] [DecidableEq Y] [LocallyFinite F]

/-- The coefficient in the Neumann series counts genuine graph walks. -/
def count (G : SimpleGraph X) [LocallyFinite G] (n : ℕ) (x y : X) : ℂ :=
  Fintype.card {p : G.Walk x y | p.length = n}

theorem count_short (f : F ↪g G) (x y : Y)
    (hball : pairBall G (f x) (f y) r ⊆ Set.range f) (hn : n < 2 * r + 2) :
    count G n (f x) (f y) = count F n x y := by
  let m : {p : F.Walk x y | p.length = n} → {p : G.Walk (f x) (f y) | p.length = n} :=
    fun q => ⟨q.1.map f.toHom, (Walk.length_map f.toHom q.1).trans q.2⟩
  have hm : Function.Bijective m := by
    constructor
    · intro p q h
      apply Subtype.ext
      apply Walk.map_injective_of_injective (f := f.toHom) f.injective x y
      exact congrArg Subtype.val h
    · rintro ⟨p,hp⟩
      obtain ⟨q,hq⟩ := lift_supported f p hp (fun _ hv =>
        hball (support_short p (hp.trans_lt hn) hv))
      refine ⟨⟨q, ?_⟩, Subtype.ext hq⟩
      exact (Walk.length_map f.toHom q).symm.trans ((congrArg Walk.length hq).trans hp)
  exact congrArg (Nat.cast : ℕ → ℂ) (Fintype.card_congr (Equiv.ofBijective m hm)).symm

theorem count_zero (G : SimpleGraph X) [LocallyFinite G] (x y : X) :
    count G 0 x y = if x = y then 1 else 0 := by
  rw [count, card_set_walk_length_eq]
  obtain rfl | h := eq_or_ne x y <;> simp [finsetWalkLength, *]

theorem count_succ (G : SimpleGraph X) [LocallyFinite G] (n : ℕ) (x y : X) :
    count G (n+1) x y = ∑ u ∈ G.neighborFinset x, count G n u y := by
  simp only [count, card_set_walk_length_eq, finsetWalkLength]
  rw [Finset.card_biUnion]
  · simp only [Nat.cast_sum, card_map, neighborFinset_def]
    exact Finset.sum_set_coe (G.neighborSet x) (f := fun v => ((G.finsetWalkLength n v y).card : ℂ))
  · rintro ⟨a,ha⟩ - ⟨b,hb⟩ - hab
    rw [Function.onFun, disjoint_iff_inf_le]
    intro p hp
    simp only [inf_eq_inter, mem_inter, mem_map, Function.Embedding.coeFn_mk, exists_prop] at hp
    obtain ⟨⟨q, _, rfl⟩, ⟨t, _, he⟩⟩ := hp
    cases he
    simp at hab

theorem count_bound (hD : 0 ≤ D) (hg : ∀ x, (G.degree x : ℝ) ≤ D)
    (n : ℕ) (x y : X) : ‖count G n x y‖ ≤ D ^ n := by
  induction n generalizing x with
  | zero => rw [count_zero]; split <;> simp
  | succ n ih =>
    rw [count_succ]
    refine (norm_sum_le _ _).trans ((sum_le_sum (fun x _ => ih x)).trans ?_)
    rw [sum_const, nsmul_eq_mul, card_neighborFinset_eq_degree, pow_succ']
    exact mul_le_mul_of_nonneg_right (hg x) (pow_nonneg hD _)

/-- Uniform branching bound and the large-modulus regime. -/
structure High (G : SimpleGraph X) [LocallyFinite G] (z : ℂ) (D : ℝ) : Prop where
  positive : 0 < D
  degree : ∀ x, (G.degree x : ℝ) ≤ D
  large : 2 * D ≤ ‖z‖

omit [DecidableEq X] in
theorem High.zpos (h : High G z D) : 0 < ‖z‖ := (by linarith [h.positive, h.large])

omit [DecidableEq X] in
theorem High.ratio (h : High G z D) : D / ‖z‖ ≤ 1 / 2 :=
  (div_le_iff₀ h.zpos).mpr (by linarith [h.large])

def term (G : SimpleGraph X) [LocallyFinite G] (z : ℂ) (x y : X) (n : ℕ) : ℂ :=
  -count G n x y / z ^ (n+1)

def kernel (G : SimpleGraph X) [LocallyFinite G] (z : ℂ) (x y : X) : ℂ :=
  ∑' n, term G z x y n

theorem term_bound (h : High G z D) (x y : X) (n : ℕ) :
    ‖term G z x y n‖ ≤ (D / ‖z‖) ^ n / ‖z‖ := by
  rw [term, norm_div, norm_neg, norm_pow, div_pow, div_div,
    pow_succ]
  have hD := count_bound h.positive.le h.degree n x y
  simpa using div_le_div_of_nonneg_right hD
    (mul_nonneg (pow_nonneg (norm_nonneg z) n) (norm_nonneg z))

theorem term_tail_bound (h : High G z D) (x y : X) (k n : ℕ) :
    ‖term G z x y (n + k)‖ ≤ (1 / 2 : ℝ) ^ n * ((D / ‖z‖) ^ k / ‖z‖) := by
  apply (term_bound h x y _).trans
  rw [pow_add, mul_div_assoc]
  have hq := (div_pos h.positive h.zpos).le
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hq h.ratio _)
    (div_nonneg (pow_nonneg hq _) h.zpos.le)

theorem summable_term (h : High G z D) (x y : X) : Summable (term G z x y) :=
  Summable.of_norm_bounded _
    ((summable_geometric_of_lt_one (div_pos h.positive h.zpos).le
      (h.ratio.trans_lt (by norm_num))).div_const ‖z‖) (term_bound h x y)

/-- The geometric remainder beyond walks of length strictly less than k. -/
theorem tail_bound (h : High G z D) (x y : X) (k : ℕ) :
    ‖∑' n, term G z x y (n + k)‖ ≤ 2 * ((D / ‖z‖) ^ k / ‖z‖) := by
  have hs := ((summable_nat_add_iff k).mpr (summable_term h x y)).norm
  have hg := summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  apply (norm_tsum_le_tsum_norm hs).trans
  apply (hs.tsum_le_tsum (term_tail_bound h x y k) (hg.mul_right _)).trans
  rw [tsum_mul_right, tsum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)]
  norm_num

theorem kernel_bound (h : High G z D) (x y : X) :
    ‖kernel G z x y‖ ≤ 2 / ‖z‖ := by
  simpa [kernel, mul_div_assoc] using tail_bound h x y 0

theorem term_succ (h : High G z D) (x y : X) (n : ℕ) :
    z * term G z x y (n+1) = ∑ v ∈ G.neighborFinset x, term G z v y n := by
  simp only [term, count_succ, ← Finset.sum_div, Finset.sum_neg_distrib]
  have hz := norm_pos_iff.mp h.zpos
  rw [pow_succ z (n+1)]
  field_simp
  ring

/-- The Neumann sum solves the inverse equation on any locally finite graph. -/
theorem kernel_equation (h : High G z D) (x y : X) :
    (∑ v ∈ G.neighborFinset x, kernel G z v y) - z * kernel G z x y =
      if x = y then 1 else 0 := by
  unfold kernel
  rw [(summable_term h x y).tsum_eq_zero_add, mul_add, ← tsum_mul_left]
  simp only [term_succ h]
  rw [Summable.tsum_finsetSum (f := fun v => term G z v y) (fun v _ => summable_term h v y)]
  rw [term, count_zero, zero_add, pow_one, mul_div_cancel₀ _ (norm_pos_iff.mp h.zpos)]
  ring

/-- Any bounded column solving the same equation agrees with the sum.
This identifies the series on an infinite extension too, without requiring
a choice of matrix norm or enumeration on that extension. -/
theorem eq_kernel (h : High G z D) {y : X} {v : X → ℂ} {C : ℝ}
    (hv : ∀ x, ‖v x‖ ≤ C)
    (he : ∀ x, (∑ u ∈ G.neighborFinset x, v u) - z * v x = if x = y then 1 else 0)
    (x : X) : v x = kernel G z x y := by
  have hc : 0 ≤ C := (norm_nonneg _).trans (hv x)
  have hi (n : ℕ) (a : X) :
      ‖v a - kernel G z a y‖ ≤ (1/2 : ℝ)^n * (C + 2 / ‖z‖) := by
    induction n generalizing a with
    | zero =>
      rw [pow_zero, one_mul]
      exact (norm_sub_le _ _).trans (add_le_add (hv a) (kernel_bound h a y))
    | succ n ih =>
      let b := (1/2 : ℝ)^n * (C + 2 / ‖z‖)
      have hb : 0 ≤ b := by dsimp [b]; positivity
      have he' : z * (v a - kernel G z a y) =
          ∑ u ∈ G.neighborFinset a, (v u - kernel G z u y) := by
        rw [mul_sub, sum_sub_distrib]
        rw [sub_eq_iff_eq_add.mp (he a), sub_eq_iff_eq_add.mp (kernel_equation h a y),
          add_sub_add_left_eq_sub]
      apply le_of_mul_le_mul_left _ h.zpos
      rw [← norm_mul, he']
      apply (norm_sum_le _ _).trans
      apply (sum_le_sum (fun u _ => ih u)).trans
      rw [sum_const, nsmul_eq_mul, card_neighborFinset_eq_degree, pow_succ']
      apply (mul_le_mul_of_nonneg_right (h.degree a) hb).trans
      apply (mul_le_mul_of_nonneg_right (show D ≤ ‖z‖ * (1/2) by linarith [h.large]) hb).trans
      dsimp [b]
      exact le_of_eq (by ring)
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_const (C + 2 / ‖z‖)
  rw [zero_mul] at ht
  exact sub_eq_zero.mp (norm_le_zero_iff.mp
    (ge_of_tendsto ht (Filter.Eventually.of_forall fun n => hi n x)))

/-- Agreement of coefficients through degree k−1 leaves only the two tails. -/
theorem compare {x y : X} {u v : Y} (h : High G z D) (h' : High F z D)
    (k : ℕ) (he : ∀ i < k, count G i x y = count F i u v) :
    ‖kernel G z x y - kernel F z u v‖ ≤ 4 * ((D / ‖z‖) ^ k / ‖z‖) := by
  have hs : ∑ i ∈ range k, term G z x y i = ∑ i ∈ range k, term F z u v i :=
    sum_congr rfl fun i hi => by rw [term, term, he i (mem_range.mp hi)]
  rw [kernel, kernel, ← (summable_term h x y).sum_add_tsum_nat_add k,
    ← (summable_term h' u v).sum_add_tsum_nat_add k, hs, add_sub_add_left_eq_sub]
  exact (norm_sub_le _ _).trans ((add_le_add (tail_bound h x y k)
    (tail_bound h' u v k)).trans_eq (by ring))

omit [DecidableEq X] in
theorem short_bound (h : High G z D) (r : ℕ) :
    4 * ((D / ‖z‖) ^ (2*r+2) / ‖z‖) ≤
    4 * D^2 * (1 / 4 : ℝ)^r / ‖z‖^3 := by
  have hp := pow_le_pow_left₀ (div_pos h.positive h.zpos).le h.ratio (2*r)
  rw [pow_add]
  apply (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hp (sq_nonneg _)) h.zpos.le) (by norm_num : (0:ℝ) ≤ 4)).trans
  rw [pow_mul, show (1/2 : ℝ)^2 = 1/4 by norm_num]
  exact le_of_eq (by ring)

variable [DecidableEq W] [LocallyFinite H]

/-- C.walk. A common induced graph containing both radius-r balls
is enough to match all the coefficients before degree 2r+2. -/
theorem compare_extensions (h : High G z D) (h' : High H z D)
    (f : F ↪g G) (g : F ↪g H) (x y : Y)
    (hf : pairBall G (f x) (f y) r ⊆ Set.range f)
    (hg : pairBall H (g x) (g y) r ⊆ Set.range g) :
    ‖kernel G z (f x) (f y) - kernel H z (g x) (g y)‖ ≤
      4 * D^2 * (1 / 4 : ℝ)^r / ‖z‖^3 := by
  apply le_trans _ (short_bound h r)
  exact compare h h' _ fun _ hn => (count_short f x y hf hn).trans (count_short g x y hg hn).symm

end Infinite

section Finite
variable [DecidableEq X] [Fintype X] [DecidableRel G.Adj]

theorem green_eq_kernel (h : High G z D) (x y : X) :
    green (G.adjMatrix ℂ) z x y = kernel G z x y := by
  let K : Matrix X X ℂ := Matrix.of (kernel G z)
  have he : (G.adjMatrix ℂ - Matrix.scalar X z) * K = 1 := by
    rw [Matrix.sub_mul, scalar_eq_smul_one, Matrix.smul_mul, Matrix.one_mul]
    ext i j
    rw [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply,
      SimpleGraph.adjMatrix_mul_apply]
    exact kernel_equation h i j
  rw [green, Matrix.inv_eq_right_inv he]
  rfl

/-- The actual inverse of the finite adjacency shift has the Neumann expansion. -/
theorem green_series (h : High G z D) (x y : X) :
    HasSum (fun n : ℕ => -(G.adjMatrix ℂ ^ n) x y / z ^ (n+1))
      (green (G.adjMatrix ℂ) z x y) := by
  rw [green_eq_kernel h]
  simp only [SimpleGraph.adjMatrix_pow_apply_eq_card_walk]
  exact (summable_term h x y).hasSum

end Finite

end RandomLift.WalkSeries
end
