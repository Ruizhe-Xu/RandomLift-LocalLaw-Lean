import RandomLift.Full.Concentration

/-!
# Diagonal concentration under independent uniform permutations
-/

noncomputable section
open Finset Real
namespace RandomLift.Sampling

variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]

omit [DecidableEq α] in
/-- The product probability form of S.hoeffding for uniform marginals. -/
theorem hoeffding_uniform [Nonempty α] (X : ι → α → ℂ) (c : ι → ℂ) (b : ι → ℝ)
    {t : ℝ} (ht : 0 < t) (hD : 0 < ∑ j, ‖c j‖^2 * (b j)^2)
    (hb : ∀ j i, ‖X j i‖ ≤ b j) :
    prob ((univ : Finset (ι → α)).filter fun x =>
      t < ‖∑ j, c j * (X j (x j) - avg univ (X j))‖) ≤
        4 * exp (-(t^2)/(4 * ∑ j, ‖c j‖^2 * (b j)^2)) := by
  let p := fun (_ : ι) (_ : α) => (Fintype.card α : ℝ)⁻¹
  have hn : ∀ j, ∑ i, p j i = 1 := by
    intro j
    rw [sum_const,nsmul_eq_mul,card_univ]
    exact mul_inv_cancel₀ (by exact_mod_cast (Fintype.card_pos (α := α)).ne')
  have h := hoeffding (A := fun _ : ι => α) p X c b
    (fun _ _ => inv_nonneg.mpr (Nat.cast_nonneg _)) hn hb ht hD
  have hm (j : ι) : ∑ i, (p j i : ℂ) * X j i = avg univ (X j) := by
    unfold p
    rw [← mul_sum, Complex.ofReal_inv, Complex.ofReal_natCast,avg,card_univ,div_eq_mul_inv,mul_comm]
  have hw (x : ι → α) : ∏ j, p j (x j) = (Fintype.card (ι → α) : ℝ)⁻¹ := by
    rw [Fintype.card_fun,Nat.cast_pow]
    unfold p
    rw [prod_const,card_univ,inv_pow]
  simp_rw [hm,hw] at h
  rw [sum_const,nsmul_eq_mul,← div_eq_mul_inv] at h
  exact h

/-- A fixed slot of a uniform permutation is uniform. -/
theorem avg_permutation (a : α) (X : α → ℂ) :
    avg univ (fun σ : Equiv.Perm α => X (σ a)) = avg univ X := by
  letI : Nonempty α := ⟨a⟩
  have ha : (Fintype.card α : ℂ) ≠ 0 :=
    by exact_mod_cast (Fintype.card_pos (α := α)).ne'
  have hσ : (Fintype.card (Equiv.Perm α) : ℂ) ≠ 0 :=
    by exact_mod_cast (Fintype.card_pos (α := Equiv.Perm α)).ne'
  rw [avg,avg,card_univ,card_univ,div_eq_div_iff hσ ha]
  calc
    _ = ∑ b : α, ∑ σ : Equiv.Perm α, X (σ b) := by
      rw [mul_comm,← card_univ,← nsmul_eq_mul,← sum_const]
      refine sum_congr rfl fun b _ => ?_
      exact sum_equiv (Equiv.mulRight (Equiv.swap b a)) (fun _ => by simp)
        (fun σ _ => by simp [Equiv.Perm.mul_apply])
    _ = _ := by
      rw [sum_comm]
      simp_rw [Equiv.sum_comp]
      rw [sum_const,nsmul_eq_mul,card_univ,mul_comm]

/-- Translation by a fixed bias. -/
theorem norm_shift (u v : ℂ) {d t : ℝ} (hd : ‖v‖ ≤ d)
    (h : t + d < ‖u‖) : t < ‖u - v‖ := by
  have hh := norm_add_le (u-v) v
  rw [sub_add_cancel] at hh
  linarith

/-- G.diagonal. Use independent permutations at the distinguished slot.
The bias bound concerns the exact slot averages. -/
theorem diagonal (a : α) (X : ι → α → ℂ) (q c : ι → ℂ) (b : ι → ℝ)
    {d t : ℝ} (ht : 0 < t) (hD : 0 < ∑ j, ‖c j‖^2 * (b j)^2)
    (hb : ∀ j i, ‖X j i - q j‖ ≤ b j)
    (hd : ‖∑ j, c j * (avg univ (X j) - q j)‖ ≤ d) :
    prob ((univ : Finset (ι → Equiv.Perm α)).filter fun σ =>
      t + d < ‖∑ j, c j * (X j (σ j a) - q j)‖) ≤
        4 * exp (-(t^2)/(4 * ∑ j, ‖c j‖^2 * (b j)^2)) := by
  let Y := fun j (σ : Equiv.Perm α) => X j (σ a) - q j
  have hy (j : ι) : avg univ (Y j) = avg univ (X j) - q j := by
    letI : Nonempty α := ⟨a⟩
    have ha : (Fintype.card α : ℂ) ≠ 0 :=
      by exact_mod_cast (Fintype.card_pos (α := α)).ne'
    rw [show Y j = (fun σ : Equiv.Perm α => (fun i => X j i - q j) (σ a)) from rfl,
      avg_permutation a (fun i => X j i - q j),avg,sum_sub_distrib,sum_const,nsmul_eq_mul,card_univ,
      sub_div,mul_div_cancel_left₀ _ ha,avg,card_univ]
  refine le_trans ?_ (hoeffding_uniform Y c b ht hD (fun j σ => hb j (σ a)))
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro σ hσ
  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
  have hh := norm_shift _ _ hd (mem_filter.mp hσ).2
  simp_rw [hy, mul_sub, sum_sub_distrib]
  unfold Y
  simp_rw [mul_sub,sum_sub_distrib] at hh ⊢
  exact hh

end RandomLift.Sampling

