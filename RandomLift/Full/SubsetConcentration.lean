import RandomLift.Full.Concentration

/-!
# Uniform subset concentration via elementary symmetric means

The exponential moment of sampling without replacement is at most the
moment of independent sampling. We prove the needed symmetric mean inequality
by double counting omissions and pairing the opposite differences.
-/

noncomputable section
open Finset Real
namespace RandomLift.Sampling

variable {α : Type*} [DecidableEq α]

private def elem (s : Finset α) (f : α → ℝ) (k : ℕ) :=
  ∑ u ∈ s.powersetCard k, ∏ i ∈ u, f i

private theorem filter_omit (s : Finset α) (i : α) (k : ℕ) :
    (s.powersetCard k).filter (fun u => i ∉ u) = (s.erase i).powersetCard k := by
  ext u
  rw [mem_filter,mem_powersetCard,mem_powersetCard]
  constructor
  · rintro ⟨⟨hu,hk⟩,hi⟩
    exact ⟨fun j hj => mem_erase.mpr ⟨fun h => hi (h ▸ hj),hu hj⟩,hk⟩
  · rintro ⟨hu,hk⟩
    exact ⟨⟨Subset.trans hu (erase_subset _ _),hk⟩,fun hi => not_mem_erase _ _ (hu hi)⟩

private theorem elem_step (s : Finset α) (f : α → ℝ) {i : α} (hi : i ∈ s) (k : ℕ) :
    elem s f (k+1) = f i * elem (s.erase i) f k + elem (s.erase i) f (k+1) := by
  unfold elem
  rw [← sum_filter_add_sum_filter_not (s.powersetCard (k+1)) (fun u => i ∈ u),
    filter_omit,mul_sum]
  congr 1
  refine sum_bij' (fun u _ => u.erase i) (fun v _ => insert i v) ?_ ?_ ?_ ?_ ?_
  · intro u hu
    obtain ⟨hu,hiu⟩ := mem_filter.mp hu
    obtain ⟨hus,hk⟩ := mem_powersetCard.mp hu
    exact mem_powersetCard.mpr ⟨erase_subset_erase _ hus,
      by rw [card_erase_of_mem hiu,hk,Nat.add_sub_cancel]⟩
  · intro v hv
    obtain ⟨hvs,hk⟩ := mem_powersetCard.mp hv
    have hn : i ∉ v := fun h => not_mem_erase _ _ (hvs h)
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨insert_subset hi (Subset.trans hvs (erase_subset _ _)),
      by rw [card_insert_of_not_mem hn,hk]⟩,mem_insert_self _ _⟩
  · exact fun u hu => insert_erase (mem_filter.mp hu).2
  · intro v hv
    exact erase_insert (fun h => not_mem_erase _ _ ((mem_powersetCard.mp hv).1 h))
  · intro u hu
    exact (mul_prod_erase u f (mem_filter.mp hu).2).symm

private theorem sum_omit (s : Finset α) (f : α → ℝ) (k : ℕ) :
    (∑ i ∈ s, elem (s.erase i) f k) = ((s.card : ℝ) - k) * elem s f k := by
  unfold elem
  simp_rw [← filter_omit,sum_filter]
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun u hu => ?_
  obtain ⟨hus,hk⟩ := mem_powersetCard.mp hu
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  have h : s.filter (fun i => i ∉ u) = s \ u := by ext; simp
  have hcard := card_sdiff_add_card_eq_card hus
  rw [h]
  congr 1
  rw [← hk,eq_sub_iff_add_eq]
  exact_mod_cast hcard

private theorem sum_omit_mul (s : Finset α) (f : α → ℝ) (k : ℕ) :
    (∑ i ∈ s, f i * elem (s.erase i) f k) = ((k : ℝ)+1) * elem s f (k+1) := by
  have h := sum_congr (s₁ := s) rfl (fun i hi => elem_step s f hi k)
  rw [sum_const,nsmul_eq_mul,sum_add_distrib,sum_omit] at h
  push_cast at h
  linarith

private theorem omit_mono (s : Finset α) (f : α → ℝ) (hf : ∀ i, 0 ≤ f i) (k : ℕ)
    {i j : α} (hi : i ∈ s) (hj : j ∈ s) :
    (f i - f j) * (elem (s.erase i) f k - elem (s.erase j) f k) ≤ 0 := by
  by_cases he : i = j
  · simp [he]
  cases k with
  | zero => simp [elem,powersetCard_zero]
  | succ k =>
    rw [elem_step _ _ (mem_erase.mpr ⟨Ne.symm he,hj⟩ : j ∈ s.erase i),
        elem_step _ _ (mem_erase.mpr ⟨he,hi⟩ : i ∈ s.erase j), erase_right_comm (s := s) (a := j)]
    have hnn : 0 ≤ elem ((s.erase i).erase j) f k :=
      sum_nonneg fun _ _ => prod_nonneg fun l _ => hf l
    nlinarith only [mul_nonneg (sq_nonneg (f i - f j)) hnn]

private theorem symm_step (s : Finset α) (f : α → ℝ) (hf : ∀ i, 0 ≤ f i) (k : ℕ) :
    (s.card : ℝ) * (((k : ℝ)+1) * elem s f (k+1)) ≤
      (∑ i ∈ s, f i) * (((s.card : ℝ)-k) * elem s f k) := by
  let g i := elem (s.erase i) f k
  have h : (∑ i ∈ s, ∑ j ∈ s, (f i*g i + f j*g j - f i*g j - g i*f j)) ≤ 0 := by
    refine sum_nonpos fun i hi => sum_nonpos fun j hj => ?_
    unfold g
    nlinarith only [omit_mono s f hf k hi hj]
  simp only [sum_sub_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum,← sum_mul] at h
  rw [← sum_omit_mul,← sum_omit]
  unfold g at h
  linarith


private theorem symm_bound (s : Finset α) (f : α → ℝ) (hf : ∀ i, 0 ≤ f i) (k : ℕ)
    (h0 : 0 < (s.card : ℝ)) (hk : k ≤ s.card) :
    elem s f k ≤ ((s.powersetCard k).card : ℝ) * (avg s f)^k := by
  induction k with
  | zero => simp [elem,powersetCard_zero]
  | succ k ih =>
    have hk' : k ≤ s.card := Nat.le_of_succ_le hk
    have hc : ((k : ℝ)+1) * ((s.powersetCard (k+1)).card : ℝ) =
        ((s.card : ℝ)-k) * ((s.powersetCard k).card : ℝ) := by
      have h := sum_omit_mul s (fun _ => 1) k
      simp only [one_mul,sum_omit] at h
      simpa [elem] using h.symm
    have ha : (∑ i ∈ s, f i) = (s.card : ℝ) * avg s f := by
      rw [avg,mul_div_cancel₀ _ h0.ne']
    have hn : 0 ≤ (s.card : ℝ) - k := sub_nonneg.mpr (by exact_mod_cast hk')
    have hs : 0 ≤ ∑ i ∈ s, f i := sum_nonneg (fun i _ => hf i)
    apply le_of_mul_le_mul_left _ h0
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (k : ℝ)+1)
    calc
      _ = (s.card : ℝ) * (((k : ℝ)+1) * elem s f (k+1)) := by ring
      _ ≤ _ := symm_step s f hf k
      _ ≤ (∑ i ∈ s, f i) * (((s.card : ℝ)-k) *
           (((s.powersetCard k).card : ℝ) * (avg s f)^k)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (ih hk') hn) hs
      _ = _ := by rw [ha,← mul_assoc ((s.card : ℝ)-k),← hc]; ring

/-- Sampling without replacement has smaller positive product moments. -/
theorem subset_product (s : Finset α) (f : α → ℝ) (hf : ∀ i, 0 ≤ f i) (k : ℕ)
    (h0 : 0 < (s.card : ℝ)) (hk : k ≤ s.card) :
    avg (s.powersetCard k) (fun u => ∏ i ∈ u, f i) ≤ (avg s f)^k := by
  have hpos : 0 < ((s.powersetCard k).card : ℝ) := by
    rw [card_powersetCard]
    exact_mod_cast Nat.choose_pos hk
  rw [avg,div_le_iff₀ hpos,mul_comm]
  exact symm_bound s f hf k h0 hk

variable [Fintype α] {k : ℕ} {b t : ℝ}

/-- Moment comparison applied to the exponential of a centered subset mean. -/
theorem subset_mgf (X : α → ℝ) (hb : ∀ i, |X i| ≤ b) (hk : 0 < k)
    (hkN : k ≤ Fintype.card α) {s : ℝ} (hs : 0 ≤ s) :
    ∑ u ∈ samples α k, exp (s * (avg u X - avg univ X)) ≤
      ((samples α k).card : ℝ) * exp (s^2 * (b^2 / k) / 2) := by
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  have hn : 0 < (Fintype.card α : ℝ) := by exact_mod_cast hk.trans_le hkN
  have hn' : 0 < ((univ : Finset α).card : ℝ) := by simpa using hn
  let Y i := X i - avg univ X
  let f i := exp ((s/k)*Y i)
  have hY : ∑ i, (1 : ℝ) * Y i = 0 := by simpa [Y] using centered_sum X hn
  have hband (i : α) (_ : i ∈ univ) : (Y i - -avg univ X)^2 ≤ b^2 := by
    unfold Y
    rw [sub_neg_eq_add,sub_add_cancel,← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hb i) _
  have hav : avg univ f ≤ exp ((s/k)^2*b^2/2) := by
    rw [avg,div_le_iff₀ hn',mul_comm]
    simpa [f] using bounded_mgf univ (fun _ => 1) Y (fun _ _ => zero_le_one)
      hY hband (div_nonneg hs hk'.le)
  have hp : 0 ≤ avg univ f :=
    div_nonneg (sum_nonneg fun _ _ => (exp_pos _).le) hn'.le
  have he (u : Finset α) (hu : u ∈ samples α k) :
      exp (s * (avg u X - avg univ X)) = ∏ i ∈ u, f i := by
    unfold f Y
    rw [← exp_sum,← mul_sum,sum_sub_distrib,sum_const,nsmul_eq_mul,avg]
    rw [mem_samples.mp hu]
    congr 1
    field_simp
  have hcmp := subset_product univ f (fun _ => (exp_pos _).le) k hn' (by simpa using hkN)
  rw [sum_congr rfl he,mul_comm,← div_le_iff₀ (samples_pos hkN)]
  refine hcmp.trans ((pow_le_pow_left₀ hp hav k).trans_eq ?_)
  rw [← exp_nat_mul]
  congr 1
  field_simp
  ring

theorem subset_tail (X : α → ℝ) (hb : ∀ i, |X i| ≤ b) (hk : 0 < k)
    (hkN : k ≤ Fintype.card α) (ht : 0 < t) (hb' : 0 < b) :
    (((samples α k).filter fun u => t < |avg u X - avg univ X|).card : ℝ)
      ≤ ((samples α k).card : ℝ) * (2 * exp (-(t^2)/(2 * (b^2 / k)))) := by
  have hD : 0 < b^2 / k := by positivity
  have hp (s : ℝ) (hs : 0 ≤ s) := subset_mgf X hb hk hkN hs
  have hn (s : ℝ) (hs : 0 ≤ s) := subset_mgf (fun i => -X i)
    (b := b) (fun i => by rw [abs_neg]; exact hb i) hk hkN hs
  have he (u : Finset α) : avg u (fun i => -X i) = -avg u X := by
    rw [avg,sum_neg_distrib,neg_div,avg]
  have hf := chernoff (samples α k) (fun _ => 1) (fun u => avg u X - avg univ X)
    (fun _ _ => zero_le_one) ht hD
  simp only [sum_const,nsmul_eq_mul,mul_one,one_mul] at hf
  apply hf hp
  intro s hs
  simpa only [he,neg_sub',sub_neg_eq_add] using hn s hs


/-- S.hoeffding for a uniform k-subset, with the finite-population endpoint
k = N included. -/
theorem subset_hoeffding (X : α → ℂ) (hb : ∀ i, ‖X i‖ ≤ b) (hk : 0 < k)
    (hkN : k ≤ Fintype.card α) (ht : 0 < t) (hb' : 0 < b) :
    (((samples α k).filter fun u => t < ‖avg u X - avg univ X‖).card : ℝ) /
      (samples α k).card ≤ 4 * exp (-(k*t^2)/(4*b^2)) := by
  let S := samples α k
  have hS : 0 < (S.card : ℝ) := samples_pos hkN
  have he : -(k*t^2)/(4*b^2) = -(t^2)/(4 * (b^2/k)) := by
    field_simp
    ring
  have hreal (Y : α → ℝ) (hy : ∀ i, |Y i| ≤ b) (r : ℝ) (hr : 0 < r) :
      ∑ _ ∈ S.filter (fun u => r < |avg u Y - avg univ Y|), (S.card : ℝ)⁻¹ ≤
        2 * exp (-(r^2)/(2 * (b^2/k))) := by
    rw [sum_const,nsmul_eq_mul,← div_eq_mul_inv,div_le_iff₀ hS,mul_comm]
    exact subset_tail Y hy hk hkN hr hb'
  have h := complex_tail S (fun _ => (S.card : ℝ)⁻¹)
    (fun u => avg u X - avg univ X) (D := b^2/k) ht (fun _ _ => (inv_pos.mpr hS).le)
  rw [he]
  have hm : ∀ E : Finset (Finset α), ∑ _ ∈ E, (S.card : ℝ)⁻¹ = (E.card : ℝ) / S.card :=
    fun E => by rw [sum_const,nsmul_eq_mul,div_eq_mul_inv]
  rw [← hm]
  apply h
  · simp_rw [Complex.sub_re,avg_re]
    exact hreal _ (fun i => (Complex.abs_re_le_norm _).trans (hb i))
  · simp_rw [Complex.sub_im,avg_im]
    exact hreal _ (fun i => (Complex.abs_im_le_norm _).trans (hb i))

omit [DecidableEq α] in
theorem subset_hoeffding_zero (X : α → ℂ) (hb : ∀ i, ‖X i‖ ≤ 0) (k : ℕ) (ht : 0 < t) :
    (((samples α k).filter fun u => t < ‖avg u X - avg univ X‖).card : ℝ) /
      (samples α k).card = 0 := by
  have hz (i : α) : X i = 0 := norm_le_zero_iff.mp (hb i)
  simp [avg,hz,not_lt.mpr ht.le]

end RandomLift.Sampling

