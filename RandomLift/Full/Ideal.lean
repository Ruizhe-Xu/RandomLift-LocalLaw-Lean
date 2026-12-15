import RandomLift.Blocks

/-! Inverting an arbitrary disjoint union of isolated coordinates and
two-site blocks. Fixed points are allowed and the norm is dimension-free. -/
noncomputable section
open Matrix Finset
open scoped Matrix.L2OpNorm
namespace RandomLift.Blocks

theorem ideal_bound {ν : Type*} [Fintype ν] [DecidableEq ν] {M : Matrix ν ν ℂ}
    {d w : ν → ℂ} {e : Equiv.Perm ν} {C : ℝ}
    (hC : 0 ≤ C)
    (hM : ∀ i j, M i j = (if i=j then d i else 0) + (if e i=j then w i else 0))
    (he : Function.Involutive e) (hw : ∀ i, w i = w (e i))
    (hn : ∀ i, d i * d (e i) - w i^2 ≠ 0)
    (hd : ∀ i, ‖d (e i)/(d i * d (e i) - w i^2)‖ ≤ C)
    (hw' : ∀ i, ‖w i/(d i * d (e i) - w i^2)‖ ≤ C) :
    IsUnit M ∧ ‖M⁻¹‖ ≤ 2*C := by
  let det := fun i => d i * d (e i) - w i^2
  let P : Matrix ν ν ℂ := Matrix.of fun i j => if i=j then d (e i)/det i else 0
  let Q : Matrix ν ν ℂ := Matrix.of fun i j => if e i=j then w i/det i else 0
  have hdet (i : ν) : det (e i) = det i := by
    unfold det
    rw [he i,← hw i,mul_comm]
  have hunit : M * (P-Q) = 1 := by
    ext i j
    have h : det i ≠ 0 := hn i
    rw [Matrix.mul_apply,Matrix.one_apply]
    simp only [hM, add_mul, ite_mul, zero_mul, sum_add_distrib, sum_ite_eq, mem_univ,
      if_true, Matrix.sub_apply, P, Q, Matrix.of_apply, hdet,he i,← hw i]
    split_ifs <;> field_simp <;> unfold det <;> ring
  have hu : IsUnit M := by
    rw [Matrix.isUnit_iff_isUnit_det]
    apply isUnit_of_mul_isUnit_left (y := (P-Q).det)
    rw [← Matrix.det_mul,hunit,Matrix.det_one]
    exact isUnit_one
  have hinv : M⁻¹ = P-Q := by
    calc
      _ = M⁻¹ * (M*(P-Q)) := by rw [hunit,mul_one]
      _ = _ := by rw [← mul_assoc, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hu),
        one_mul]
  refine ⟨hu,?_⟩
  rw [hinv,two_mul]
  exact (norm_sub_le _ _).trans (add_le_add
    (weighted_permutation_bound (e := Equiv.refl ν) hC hd (fun _ _ => rfl))
    (weighted_permutation_bound (e := e) hC hw' (fun _ _ => rfl)))
end RandomLift.Blocks
