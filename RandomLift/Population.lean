import RandomLift.Sampling
import Mathlib.Analysis.Complex.Basic

/-!
# Statistics of a uniform sample without replacement

We count subsets containing a prescribed finite set. Double counting then
gives both inclusion moments without factorial division or boundary cases
when the sample size is one.
-/

noncomputable section
open Finset
namespace RandomLift.Sampling

variable {α K : Type*}

/-- Arithmetic mean on a finite set. -/
def avg [Field K] (s : Finset α) (X : α → K) : K :=
  (∑ i ∈ s, X i) / (s.card : K)

/-- The sample space of all m-subsets. -/
def samples (α : Type*) [Fintype α] (m : ℕ) : Finset (Finset α) :=
  (univ : Finset α).powersetCard m

/-- Number of samples containing a fixed r-subset. -/
def countContaining (N m r : ℕ) : ℕ :=
  if r ≤ m then (N-r).choose (m-r) else 0

variable [Fintype α] {m : ℕ}

@[simp] theorem mem_samples {s : Finset α} : s ∈ samples α m ↔ s.card = m :=
  mem_powersetCard_univ

theorem samples_pos (hm : m ≤ Fintype.card α) : 0 < ((samples α m).card : ℝ) := by
  rw [samples, card_powersetCard, card_univ]
  exact_mod_cast Nat.choose_pos hm

theorem count_containing [DecidableEq α] (s : Finset α) (m : ℕ) :
    ((samples α m).filter fun u => s ⊆ u).card = countContaining (Fintype.card α) m s.card := by
  classical
  unfold countContaining
  split_ifs with h
  · rw [← card_compl, ← card_powersetCard]
    have dis (v : Finset α) (hv : v ⊆ sᶜ) : Disjoint v s :=
      disjoint_left.mpr fun i hi => mem_compl.mp (hv hi)
    apply card_bij' (fun u _ => u \ s) (fun v _ => v ∪ s)
    · intro u hu
      obtain ⟨h₁,h₂⟩ := mem_filter.mp hu
      have := card_sdiff_add_card_eq_card h₂
      have := mem_samples.mp h₁
      exact mem_powersetCard.mpr ⟨fun i hi => mem_compl.mpr (mem_sdiff.mp hi).2, by omega⟩
    · intro v hv
      obtain ⟨h₁,h₂⟩ := mem_powersetCard.mp hv
      exact mem_filter.mpr ⟨mem_samples.mpr (by rw [card_union_of_disjoint (dis v h₁), h₂,
        Nat.sub_add_cancel h]), subset_union_right⟩
    · intro u hu
      exact sdiff_union_of_subset (mem_filter.mp hu).2
    · intro v hv
      have hv' := (mem_powersetCard.mp hv).1
      ext i
      simp only [mem_sdiff,mem_union]
      exact ⟨fun hi => hi.1.resolve_right hi.2, fun hi => ⟨Or.inl hi, mem_compl.mp (hv' hi)⟩⟩
  · rw [filter_eq_empty_iff.mpr (fun u hu hsu => h (by
      simpa [mem_samples.mp hu] using card_le_card hsu)), card_empty]

/-- Each vertex belongs to equally many samples. -/
theorem sum_samples (X : α → ℝ) (m : ℕ) :
    (∑ u ∈ samples α m, ∑ i ∈ u, X i) =
    (countContaining (Fintype.card α) m 1 : ℝ) * ∑ i, X i := by
  classical
  calc
    _ = ∑ u ∈ samples α m, ∑ i, if i ∈ u then X i else 0 := by
      refine sum_congr rfl fun u _ => ?_
      rw [← sum_filter]
      simp
    _ = _ := by
      rw [sum_comm, mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      have hi := count_containing ({i} : Finset α) m
      simp only [singleton_subset_iff,card_singleton] at hi
      rw [hi]

/-- Count ordered pairs in a uniform sample, allowing coincidences. -/
theorem sum_pairs (X : α → α → ℝ) (m : ℕ) :
    (∑ u ∈ samples α m, ∑ i ∈ u, ∑ j ∈ u, X i j) =
    (countContaining (Fintype.card α) m 2 : ℝ) * (∑ i, ∑ j, X i j) +
    ((countContaining (Fintype.card α) m 1 : ℝ) - countContaining (Fintype.card α) m 2) *
      ∑ i, X i i := by
  classical
  let C (r : ℕ) := (countContaining (Fintype.card α) m r : ℝ)
  calc
    _ = ∑ u ∈ samples α m, ∑ p : α × α,
          if ({p.1,p.2} : Finset α) ⊆ u then X p.1 p.2 else 0 := by
      refine sum_congr rfl fun u _ => ?_
      rw [← sum_filter]
      have hp : (univ.filter fun p : α × α => ({p.1,p.2} : Finset α) ⊆ u) = u ×ˢ u := by
        ext p
        simp [insert_subset_iff]
      rw [hp, sum_product]
    _ = ∑ i, ∑ j, (C 2 * X i j + if i = j then (C 1 - C 2) * X i i else 0) := by
      rw [sum_comm,Fintype.sum_prod_type]
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      simp only [← sum_filter, sum_const, nsmul_eq_mul, count_containing]
      by_cases hij : i = j
      · subst j
        simp [C]
        ring
      · simp [card_pair hij,hij,C]
    _ = _ := by
      simp_rw [sum_add_distrib, ← mul_sum]
      simp [C, ← mul_sum]

theorem first_moment_count (α : Type*) [Fintype α] (m : ℕ) :
    (countContaining (Fintype.card α) m 1 : ℝ) * (Fintype.card α : ℝ) =
      ((samples α m).card : ℝ) * m := by
  have h := (sum_samples (fun _ : α => 1) m).symm
  simp only [sum_const, nsmul_eq_mul,card_univ,mul_one] at h
  rw [h]
  calc
    _ = ∑ _ ∈ samples α m, (m : ℝ) :=
      sum_congr rfl fun u hu => congrArg Nat.cast (mem_samples.mp hu)
    _ = _ := by rw [sum_const,nsmul_eq_mul]

theorem second_moment_count (α : Type*) [Fintype α] (m : ℕ) :
    ((countContaining (Fintype.card α) m 1 : ℝ) - countContaining (Fintype.card α) m 2) *
       Fintype.card α * ((Fintype.card α : ℝ) - 1) =
      ((samples α m).card : ℝ) * m * ((Fintype.card α : ℝ) - m) := by
  let N := (Fintype.card α : ℝ)
  let S := ((samples α m).card : ℝ)
  let C (r : ℕ) := (countContaining (Fintype.card α) m r : ℝ)
  have h₁ : C 1 * N = S * m := first_moment_count α m
  have h₂ : C 2 * (N*N) + (C 1 - C 2) * N = S * (m*(m : ℝ)) := by
    have h := (sum_pairs (fun _ _ : α => 1) m).symm
    simp only [sum_const,nsmul_eq_mul,card_univ,mul_one] at h
    refine h.trans ?_
    calc
      _ = ∑ _ ∈ samples α m, (m : ℝ) * m := by
        exact sum_congr rfl fun u hu => by rw [mem_samples.mp hu]
      _ = _ := by rw [sum_const,nsmul_eq_mul]
  change (C 1 - C 2) * N * (N-1) = S * m * (N-m)
  calc
    _ = (C 1 * N) * N - (C 2 * (N*N) + (C 1 - C 2) * N) := by ring
    _ = _ := by rw [h₁,h₂]; ring


theorem sample_mean (X : α → ℝ) (hm : 0 < m) (hmN : m ≤ Fintype.card α) :
    avg (samples α m) (fun u => avg u X) = avg univ X := by
  have hs := samples_pos hmN
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have hn : 0 < (Fintype.card α : ℝ) := by exact_mod_cast hm.trans_le hmN
  have h : ∑ u ∈ samples α m, avg u X =
      (∑ u ∈ samples α m, ∑ i ∈ u, X i) / (m : ℝ) := by
    rw [div_eq_mul_inv,sum_mul]
    refine sum_congr rfl fun u hu => ?_
    rw [avg,mem_samples.mp hu,div_eq_mul_inv]
  rw [avg, h, sum_samples, avg, card_univ]
  field_simp
  have hc := first_moment_count α m
  linear_combination (∑ i, X i) * hc

theorem centered_sum (X : α → ℝ) (h : 0 < (Fintype.card α : ℝ)) :
    ∑ i, (X i - avg univ X) = 0 := by
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,avg,card_univ,mul_div_cancel₀ _ h.ne',sub_self]

theorem sample_variance (X : α → ℝ) (hm : 0 < m) (hmN : m ≤ Fintype.card α)
    (hN : 2 ≤ Fintype.card α) :
    avg (samples α m) (fun u => (avg u X - avg univ X)^2) =
    ((Fintype.card α : ℝ)-m) / (m * ((Fintype.card α : ℝ)-1)) *
      avg univ (fun i => (X i - avg univ X)^2) := by
  have hs := samples_pos hmN
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have hn : 0 < (Fintype.card α : ℝ) := by exact_mod_cast hm.trans_le hmN
  have hn' : 0 < (Fintype.card α : ℝ)-1 := sub_pos.mpr (by exact_mod_cast hN)
  let Y i := X i - avg univ X
  have hy : ∑ i, Y i = 0 := centered_sum X hn
  have h : ∑ u ∈ samples α m, (avg u X - avg univ X)^2 =
      (∑ u ∈ samples α m, ∑ i ∈ u, ∑ j ∈ u, Y i * Y j) / (m : ℝ)^2 := by
    rw [div_eq_mul_inv,sum_mul]
    refine sum_congr rfl fun u hu => ?_
    simp_rw [← mul_sum, ← sum_mul, ← sq, ← div_eq_mul_inv, ← div_pow]
    congr 1
    unfold Y
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul,mem_samples.mp hu,sub_div,
      mul_div_cancel_left₀ _ hm'.ne',avg,mem_samples.mp hu]
  rw [avg,h,sum_pairs]
  simp only [← mul_sum, hy,mul_zero, zero_mul,sum_const_zero,zero_add,← sq]
  change _ = _ * (avg univ (fun i => (Y i)^2))
  rw [avg,card_univ]
  field_simp
  have hc := second_moment_count α m
  linear_combination (∑ i, (Y i)^2) * (m : ℝ) * hc

omit [Fintype α] in
theorem avg_re (s : Finset α) (X : α → ℂ) :
    (avg s X).re = avg s (fun i => (X i).re) := by
  rw [avg,Complex.div_natCast_re,Complex.re_sum,avg]

omit [Fintype α] in
theorem avg_im (s : Finset α) (X : α → ℂ) :
    (avg s X).im = avg s (fun i => (X i).im) := by
  rw [avg,Complex.div_natCast_im,Complex.im_sum,avg]

omit [Fintype α] in
theorem avg_add (s : Finset α) (X Y : α → ℝ) :
    avg s (fun i => X i + Y i) = avg s X + avg s Y := by
  rw [avg,sum_add_distrib,add_div,avg,avg]

theorem sq_norm_re_im (z : ℂ) : ‖z‖^2 = z.re^2 + z.im^2 := by
  rw [Complex.sq_norm,Complex.normSq_apply,sq,sq]

/-- S.variance for a complex-valued finite population. -/
theorem variance (X : α → ℂ) (hm : 0 < m) (hmN : m ≤ Fintype.card α)
    (hN : 2 ≤ Fintype.card α) :
    avg (samples α m) (fun u => avg u X) = avg univ X ∧
    avg (samples α m) (fun u => ‖avg u X - avg univ X‖^2) =
    ((Fintype.card α : ℝ)-m) / (m * ((Fintype.card α : ℝ)-1)) *
      avg univ (fun i => ‖X i - avg univ X‖^2) := by
  constructor
  · apply Complex.ext
    · simp_rw [avg_re,sample_mean _ hm hmN]
    · simp_rw [avg_im,sample_mean _ hm hmN]
  · simp_rw [sq_norm_re_im,Complex.sub_re,Complex.sub_im,avg_re,avg_im,avg_add,
      sample_variance _ hm hmN hN, mul_add]

/-- S.variance, nonnegative bounded populations. -/
theorem variance_le (X : α → ℝ) {b : ℝ} (hx : ∀ i, 0 ≤ X i ∧ X i ≤ b)
    (hn : 0 < (Fintype.card α : ℝ)) :
    avg univ (fun i => (X i - avg univ X)^2) ≤ b * avg univ X := by
  let a := avg univ X
  have ha : ∑ i, X i = (Fintype.card α : ℝ) * a := by
    rw [show a = avg univ X from rfl, avg, card_univ,mul_div_cancel₀ _ hn.ne']
  rw [avg,card_univ,div_le_iff₀ hn]
  calc
    _ ≤ ∑ i, ((b-2*a) * X i + a^2) := by
      refine sum_le_sum fun i _ => ?_
      change (X i - a)^2 ≤ _
      nlinarith [(hx i).1,(hx i).2]
    _ ≤ _ := by
      rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,card_univ,ha]
      change _ ≤ b * a * _
      nlinarith [mul_nonneg hn.le (sq_nonneg a)]


omit [Fintype α] in
theorem avg_mono (s : Finset α) {X Y : α → ℝ} (h : ∀ i ∈ s, X i ≤ Y i) :
    avg s X ≤ avg s Y :=
  div_le_div_of_nonneg_right (sum_le_sum h) (Nat.cast_nonneg _)

omit [Fintype α] in
theorem avg_mul (s : Finset α) (r : ℝ) (X : α → ℝ) :
    avg s (fun i => r * X i) = r * avg s X := by
  rw [avg,← mul_sum,avg,mul_div_assoc]

omit [Fintype α] in
theorem avg_const (s : Finset α) (hs : 0 < (s.card : ℝ)) (r : ℝ) :
    avg s (fun _ => r) = r := by
  rw [avg,sum_const,nsmul_eq_mul,mul_div_cancel_left₀ _ hs.ne']

omit [Fintype α] in
theorem avg_indicator (s : Finset α) (P : α → Prop) [DecidablePred P] :
    avg s (fun i => if P i then (1 : ℝ) else 0) = ((s.filter P).card : ℝ)/s.card := by
  rw [avg,← sum_filter,sum_const,nsmul_eq_mul,mul_one]

omit [Fintype α] in
theorem markov (s : Finset α) (X : α → ℝ) (P : α → Prop) [DecidablePred P]
    {t : ℝ} (ht : 0 < t) (hx : ∀ i ∈ s, 0 ≤ X i) (hp : ∀ i ∈ s, P i → t ≤ X i) :
    ((s.filter P).card : ℝ) / s.card ≤ avg s X / t := by
  rw [← avg_indicator, le_div_iff₀ ht, mul_comm, ← avg_mul]
  apply avg_mono
  intro i hi
  by_cases h : P i
  · simpa [h] using hp i hi h
  · simpa [h] using hx i hi

/-- Exact off-diagonal interaction energy, the counting step of R.cross. -/
theorem cross (W : α → α → ℝ) (hdiag : ∀ i, W i i = 0)
    (hmN : m ≤ Fintype.card α) (hN : 2 ≤ Fintype.card α) :
    avg (samples α m) (fun u => ∑ i ∈ u, ∑ j ∈ u, W i j) =
      (m : ℝ)*(m-1 : ℝ) / ((Fintype.card α : ℝ)*((Fintype.card α : ℝ)-1)) *
      (∑ i, ∑ j, W i j) := by
  have hs := samples_pos hmN
  have hn' : 0 < (Fintype.card α : ℝ)-1 := sub_pos.mpr (by exact_mod_cast hN)
  have hn : 0 < (Fintype.card α : ℝ) := by linarith
  rw [avg,sum_pairs]
  simp only [hdiag,sum_const_zero,mul_zero,add_zero]
  field_simp
  have hc := first_moment_count α m
  have hd := second_moment_count α m
  linear_combination (∑ i, ∑ j, W i j) * (((Fintype.card α : ℝ)-1) * hc - hd)

/-- Expected number of hits in an exceptional set. -/
theorem expected_hits [DecidableEq α] (E : Finset α) (hm : 0 < m)
    (hmN : m ≤ Fintype.card α) :
    avg (samples α m) (fun u => ((u ∩ E).card : ℝ)) =
    (m : ℝ) * E.card / Fintype.card α := by
  let X := fun i : α => if i ∈ E then (1 : ℝ) else 0
  have hits (u : Finset α) (hu : u ∈ samples α m) :
      ((u ∩ E).card : ℝ) = m * avg u X := by
    unfold X
    rw [avg_indicator,mem_samples.mp hu,mul_div_cancel₀ _ (by exact_mod_cast hm.ne')]
    congr 2
  calc
    _ = avg (samples α m) (fun u => (m : ℝ) * avg u X) := by
      rw [avg,avg,sum_congr rfl hits]
    _ = _ := by
      rw [avg_mul,sample_mean _ hm hmN]
      unfold X
      rw [avg_indicator,card_univ,mul_div_assoc]
      simp

theorem hit_prob [DecidableEq α] (E : Finset α) (hm : 0 < m)
    (hmN : m ≤ Fintype.card α) :
    (((samples α m).filter fun u => ¬ Disjoint u E).card : ℝ) / (samples α m).card ≤
      (m : ℝ) * E.card / Fintype.card α := by
  rw [← expected_hits E hm hmN,← div_one (avg _ _)]
  apply markov _ _ _ zero_lt_one (fun _ _ => Nat.cast_nonneg _)
  intro u _ hu
  have : (u ∩ E).Nonempty := nonempty_iff_ne_empty.mpr (mt disjoint_iff_inter_eq_empty.mpr hu)
  exact_mod_cast card_pos.mpr this

/-- Scaled Chebyshev estimate used to test a truncated defect. -/
theorem lower_moment (X : α → ℝ) {b t : ℝ} (ht : 0 < t) (hb : 0 ≤ b)
    (hx : ∀ i, 0 ≤ X i ∧ X i ≤ b) (ha : 3*t < avg univ X)
    (hm : 0 < m) (hmN : m ≤ Fintype.card α) (hN : 2 ≤ Fintype.card α) :
    avg (samples α m) (fun u => (avg u X - avg univ X)^2) / (avg univ X / 3)^2 ≤
      3*b / (m*t) := by
  let a := avg univ X
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have hn' : 0 < (Fintype.card α : ℝ)-1 := sub_pos.mpr (by exact_mod_cast hN)
  have hn : 0 < (Fintype.card α : ℝ) := by linarith
  have ha' : 0 < a := by unfold a; linarith
  have hmn : 0 ≤ (Fintype.card α : ℝ) - m := by exact sub_nonneg.mpr (by exact_mod_cast hmN)
  have hf : ((Fintype.card α : ℝ)-m) / (m * ((Fintype.card α : ℝ)-1)) ≤ 1/(m : ℝ) := by
    rw [div_le_div_iff₀ (by positivity) hm']
    have h1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    nlinarith
  have hv : 0 ≤ avg univ (fun i => (X i - avg univ X)^2) :=
    div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)
  rw [sample_variance _ hm hmN hN]
  calc
    _ ≤ (1/(m : ℝ) * (b*a)) / (a/3)^2 :=
      div_le_div_of_nonneg_right (mul_le_mul hf (variance_le _ hx hn) hv (by positivity))
        (sq_nonneg _)
    _ ≤ _ := by
      rw [show 1 / (m : ℝ) * (b*a) / (a/3)^2 = 9*b / (m*a) by field_simp; ring,
        div_le_div_iff₀ (by positivity) (by positivity)]
      change 3*t < a at ha
      nlinarith only [mul_nonneg (mul_nonneg hb hm'.le) (sub_nonneg.mpr ha.le)]

theorem lower_tail (X : α → ℝ) {b t : ℝ} (ht : 0 < t) (hb : 0 ≤ b)
    (hx : ∀ i, 0 ≤ X i ∧ X i ≤ b) (ha : 3*t < avg univ X)
    (hm : 0 < m) (hmN : m ≤ Fintype.card α) (hN : 2 ≤ Fintype.card α) :
    (((samples α m).filter fun u => avg u X ≤ 2*t).card : ℝ) / (samples α m).card ≤
      3*b / (m*t) := by
  have ha' : 0 < avg univ X := by linarith
  refine le_trans ?_ (lower_moment X ht hb hx ha hm hmN hN)
  apply markov _ _ _ (by positivity) (fun _ _ => sq_nonneg _)
  intro u _ hu
  have h : avg univ X / 3 ≤ -(avg u X - avg univ X) := by linarith
  nlinarith only [h,ha']


/-- R.detect, finite quantitative form. X is the truncation of the full
test Y and W is the squared interaction energy divided by its threshold.
Only the sum of the three error probabilities must be small. -/
theorem detect [DecidableEq α] (E : Finset α) (X Y : α → ℝ) (W : Finset α → ℝ)
    {b t θ : ℝ} (ht : 0 < t) (hb : 0 ≤ b)
    (hx : ∀ i, 0 ≤ X i ∧ X i ≤ b) (hxy : ∀ i, X i ≤ Y i) (ha : 3*t < avg univ X)
    (hm : 0 < m) (hmN : m ≤ Fintype.card α) (hN : 2 ≤ Fintype.card α)
    (hw : ∀ u ∈ samples α m, 0 ≤ W u) (hw' : avg (samples α m) W ≤ θ)
    (hsmall : (m : ℝ)*E.card / Fintype.card α + θ + 3*b/(m*t) ≤ 1/2) :
    1/2 ≤ (((samples α m).filter fun u =>
      Disjoint u E ∧ W u ≤ 1 ∧ 2*t < avg u Y).card : ℝ) / (samples α m).card := by
  let good := fun u : Finset α => Disjoint u E ∧ W u ≤ 1 ∧ 2*t < avg u Y
  let bad := fun u : Finset α => ¬ Disjoint u E
  let low := fun u => avg u X ≤ 2*t
  let S := samples α m
  have h : avg S (fun _ => (1 : ℝ)) ≤ avg S (fun u =>
      (if good u then 1 else 0) + (if bad u then 1 else 0) + W u +
      (if low u then 1 else 0)) := by
    apply avg_mono
    intro u hu
    have hW := hw u hu
    by_cases hg : good u
    · rw [if_pos hg]
      split_ifs <;> linarith
    by_cases he : bad u
    · rw [if_pos he]
      split_ifs <;> linarith
    by_cases hl : low u
    · rw [if_pos hl,if_neg hg,if_neg he]
      linarith
    have hy := avg_mono u (fun i _ => hxy i)
    have hc : ¬ W u ≤ 1 :=
      fun hw1 => hg ⟨not_not.mp he,hw1,lt_of_lt_of_le (lt_of_not_ge hl) hy⟩
    rw [if_neg hg,if_neg he,if_neg hl]
    linarith
  simp only [avg_const S (samples_pos hmN), avg_add, avg_indicator] at h
  have he := hit_prob E hm hmN
  have hl := lower_tail X ht hb hx ha hm hmN hN
  unfold S bad low good at h
  linarith only [he,hw',hl,hsmall,h]

/-- Loss of the mean after discarding exceptional vertices. -/
theorem truncation [DecidableEq α] (E : Finset α) (Y : α → ℝ)
    {B t : ℝ} (h : 4*t < avg univ Y) (hy : ∀ i ∈ E, Y i ≤ B)
    (hE : B * ((E.card : ℝ) / Fintype.card α) ≤ t) :
    3*t < avg univ (fun i => if i ∈ E then 0 else Y i) := by
  have hh : avg univ Y ≤ avg univ (fun i => (if i ∈ E then 0 else Y i)
      + B * (if i ∈ E then 1 else 0)) := by
    refine avg_mono _ fun i _ => ?_
    by_cases hi : i ∈ E
    · simpa [hi] using hy i hi
    · simp [hi]
  rw [avg_add,avg_mul,avg_indicator,card_univ] at hh
  have he : (univ.filter fun i => i ∈ E) = E := by ext; simp
  rw [he] at hh
  linarith

end RandomLift.Sampling

