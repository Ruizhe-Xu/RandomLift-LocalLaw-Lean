import RandomLift.Sampling

/-! The probability transfer argument for partial sampling laws. Sampling
failures may be discarded when their mass is irrelevant to the test. -/

noncomputable section
open Finset
namespace RandomLift.Sampling
variable {Γ Ω Φ : Type*}

/-- S.transfer. There is no assumption that an erased class consists of
good graphs. The event C contains exactly the admissible bad pairs. -/
theorem transfer_le [Fintype Ω] [Fintype Γ] [Nonempty Γ] [Fintype Φ]
    [DecidableEq Γ] [DecidableEq Φ]
    (g : Ω → Γ) (f : Ω → Φ) (J : Finset Γ) (C : Finset Ω) (w : Ω → ℝ)
    (hw : ∀ x, 0 ≤ w x)
    (hnorm : ∀ a, ∑ x ∈ fiber g a univ, w x ≤ 1)
    (hinv : ∀ x y, f x = f y → w x = w y)
    (hC : ∀ x ∈ C, g x ∈ J)
    {c δ : ℝ} (hc : 0 < c) (hδ : 0 ≤ δ)
    (hdetect : ∀ a ∈ J, c ≤ ∑ x ∈ fiber g a C, w x)
    (hrare : ∀ x ∈ C, 0 < w x →
      ((fiber f (f x) C).card : ℝ) / (fiber f (f x) univ).card ≤ δ) :
    prob J ≤ δ / c := by
  have hlow : (J.card : ℝ) * c ≤ ∑ x ∈ C, w x := by
    rw [← nsmul_eq_mul, ← sum_const]
    calc
      _ ≤ ∑ a ∈ J, ∑ x ∈ fiber g a C, w x := sum_le_sum hdetect
      _ = _ := sum_fiberwise_of_maps_to hC w
  have hlocal : ∀ a : Φ, ∑ x ∈ fiber f a C, w x ≤ δ * ∑ x ∈ fiber f a univ, w x := by
    intro a
    by_cases h : (fiber f a C).Nonempty
    · obtain ⟨x, hx⟩ := h
      obtain ⟨hxC, rfl⟩ := mem_fiber.mp hx
      by_cases hpos : 0 < w x
      · have hmass : 0 < ∑ y ∈ fiber f (f x) univ, w y := by
          exact sum_pos' (fun y _ => hw y) ⟨x, mem_fiber.mpr ⟨mem_univ _,rfl⟩,hpos⟩
        apply (div_le_iff₀ hmass).mp
        rw [uniform f w hinv x hpos C]
        exact hrare x hxC hpos
      · have hz : w x = 0 := le_antisymm (le_of_not_gt hpos) (hw x)
        rw [mass_constant _ _ hinv, mass_constant _ _ hinv, hz]
        simp
    · rw [not_nonempty_iff_eq_empty.mp h, sum_empty]
      exact mul_nonneg hδ (sum_nonneg (fun x _ => hw x))
  have hall : ∑ x, w x ≤ (Fintype.card Γ : ℝ) := by
    rw [← Finset.sum_fiberwise univ g w]
    change (∑ a, ∑ x ∈ fiber g a univ, w x) ≤ _
    simpa using sum_le_sum (s := univ) (fun a _ => hnorm a)
  have hupp : ∑ x ∈ C, w x ≤ δ * (Fintype.card Γ : ℝ) := by
    calc
      _ = ∑ a, ∑ x ∈ fiber f a C, w x := (Finset.sum_fiberwise C f w).symm
      _ ≤ ∑ a, δ * ∑ x ∈ fiber f a univ, w x := sum_le_sum (fun a _ => hlocal a)
      _ = δ * ∑ x, w x := by rw [← mul_sum, ← Finset.sum_fiberwise univ f w]; rfl
      _ ≤ _ := mul_le_mul_of_nonneg_left hall hδ
  unfold prob
  have hΓ : 0 < (Fintype.card Γ : ℝ) := by positivity
  exact (div_le_div_iff₀ hΓ hc).mpr (hlow.trans hupp)
end RandomLift.Sampling
