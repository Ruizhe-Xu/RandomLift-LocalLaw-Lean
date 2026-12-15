import RandomLift.Local

/-!
# Freeze the empirical weights during the collar switch

The bound uses the sum of the absolute entries of the adjacency change.
For a simple lift this counts changed oriented incidences. The proof
includes the cost of evaluating the new numerator at a new neighbour.
-/
noncomputable section
namespace RandomLift.Green
open Matrix Finset

section Matrices
variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]

def editMass (A B : Matrix ι ι ℂ) : ℝ := ∑ i, ∑ j, ‖(A-B) i j‖

private theorem along {f : κ → ι} (hf : Function.Injective f) (u : ι → ℝ)
    (hu : ∀ i, 0 ≤ u i) : (∑ i, u (f i)) ≤ ∑ j, u j := by
  rw [← Finset.sum_image (s := univ) (g := f) (f := u) (fun _ _ _ _ h => hf h)]
  exact Finset.sum_le_univ_sum_of_nonneg hu

/-- Ward on a partial matching, with a separate input for the changed
adjacency. Neither injection needs to be surjective. -/
theorem partial_matching {A B : Matrix ι ι ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    {z : ℂ} (hz : 0 < z.im) {M : ℝ} (hM : 0 ≤ M)
    (hu : ∀ i, ‖green A z i i‖ ≤ M) (hv : ∀ i, ‖green B z i i‖ ≤ M)
    {f g : κ → ι} (hf : Function.Injective f) (hg : Function.Injective g) :
    ∑ i, ‖green B z (f i) (g i) - green A z (f i) (g i)‖ ≤
      editMass A B * (M / z.im) := by
  let X := green A z
  let Y := green B z
  let D := A - B
  have he : Y - X = X * (D * Y) := by
    have h := Matrix.inv_sub_inv (iff_of_true (shift_isUnit hA hz) (shift_isUnit hB hz))
    rw [sub_sub_sub_cancel_right, ← neg_sub A B, Matrix.mul_neg, Matrix.neg_mul] at h
    unfold Y X D green
    rw [← neg_sub, h, neg_neg, Matrix.mul_assoc]
  have hxy (u v : ι) :
      ∑ i, ‖X (f i) u * (D u v * Y v (g i))‖ ≤ ‖D u v‖ * (M / z.im) := by
    have hx : (∑ i, ‖X (f i) u‖^2) ≤ M / z.im := by
      refine (along hf (fun j => ‖X j u‖^2) (fun _ => sq_nonneg _)).trans ?_
      unfold X
      rw [ward_col hA hz]
      exact div_le_div_of_nonneg_right ((Complex.im_le_norm _).trans (hu u)) hz.le
    have hy : (∑ i, ‖Y v (g i)‖^2) ≤ M / z.im := by
      refine (along hg (fun j => ‖Y v j‖^2) (fun _ => sq_nonneg _)).trans ?_
      unfold Y
      rw [ward hB hz]
      exact div_le_div_of_nonneg_right ((Complex.im_le_norm _).trans (hv v)) hz.le
    have hcs := (sum_mul_sq_le_sq_mul_sq univ (fun i => ‖X (f i) u‖) (fun i => ‖Y v (g i)‖)).trans
      (mul_le_mul hx hy (by positivity) (by positivity))
    have hh : (∑ i, ‖X (f i) u‖ * ‖Y v (g i)‖) ≤ M / z.im := by
      nlinarith [show 0 ≤ M / z.im by positivity]
    apply le_trans _ (mul_le_mul_of_nonneg_left hh (norm_nonneg (D u v)))
    rw [Finset.mul_sum]
    exact le_of_eq (sum_congr rfl fun i _ => by simp only [norm_mul]; ring)
  calc
    _ ≤ ∑ i, ∑ u, ∑ v, ‖X (f i) u * (D u v * Y v (g i))‖ := by
      apply sum_le_sum
      intro i _
      change ‖(Y - X) (f i) (g i)‖ ≤ _
      rw [he, Matrix.mul_apply]
      apply (norm_sum_le _ _).trans
      apply sum_le_sum
      intro u _
      rw [Matrix.mul_apply, Finset.mul_sum]
      exact norm_sum_le _ _
    _ ≤ _ := by
      rw [Finset.sum_comm, editMass, Finset.sum_mul]
      apply sum_le_sum
      intro u _
      rw [Finset.sum_comm, Finset.sum_mul]
      exact sum_le_sum fun v _ => hxy u v

end Matrices

section Lift
variable {V : Type*} [LinearOrder V] [Fintype V] {H : SimpleGraph V} [DecidableRel H.Adj]
    {N : ℕ} {ω τ : Lift H N} {z : ℂ} {M B m : ℝ}

theorem edit_nonneg (ω τ : Lift H N) : 0 ≤ editMass (adjacency ω) (adjacency τ) :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => norm_nonneg _

/-- Replacing an old neighbour by a new one costs at most twice the
entry bound for each changed incidence. -/
theorem changed_neighbour (hτ : Residual.EntryBound τ z M) (hM : 0 ≤ M)
    (ω : Lift H N) {i j : V} (h : H.Adj i j) :
    (∑ x, ‖green (adjacency τ) z (i,x) (j,edgePerm τ i j x) -
      green (adjacency τ) z (i,x) (j,edgePerm ω i j x)‖) ≤
        2*M*editMass (adjacency ω) (adjacency τ) := by
  let D := adjacency ω - adjacency τ
  have hi : Function.Injective (fun x : Fin N => (i,x)) :=
    fun _ _ he => congrArg Prod.snd he
  have hb := along hi (fun u => ∑ v, ‖D u v‖) (fun _ => sum_nonneg fun _ _ => norm_nonneg _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 2*M))
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro x _
  by_cases hx : edgePerm τ i j x = edgePerm ω i j x
  · rw [hx, sub_self, norm_zero]
    positivity
  have h1 : ‖D (i,x) (j,edgePerm ω i j x)‖ = 1 := by
    simp [D, adjacency, liftGraph_adj, h, hx]
  have h2 : 1 ≤ ∑ v, ‖D (i,x) v‖ :=
    h1 ▸ single_le_sum (f := fun v => ‖D (i,x) v‖)
      (fun _ _ => norm_nonneg _) (mem_univ (j,edgePerm ω i j x))
  have he := (norm_sub_le _ _).trans (add_le_add
    (hτ (i,x) (j,edgePerm τ i j x)) (hτ (i,x) (j,edgePerm ω i j x)))
  exact he.trans (by rw [← two_mul]; simpa only [mul_one] using
    mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 2*M))

def vertexCost (N : ℕ) (M m : ℝ) (z : ℂ) := m * (M / z.im) / N
def pairCost (N : ℕ) (M m : ℝ) (z : ℂ) := (2*M*m + m * (M / z.im)) / N
def freezeCost (N : ℕ) (M m B : ℝ) (z : ℂ) :=
  B * (pairCost N M m z + vertexCost N M m z * B)

theorem vertex_freeze (hz : 0 < z.im) (hM : 0 ≤ M)
    (hω : Residual.EntryBound ω z M) (hτ : Residual.EntryBound τ z M)
    (hm : editMass (adjacency ω) (adjacency τ) ≤ m) (i : V) :
    ‖Qvertex τ z i - Qvertex ω z i‖ ≤ vertexCost N M m z := by
  have hf : Function.Injective (fun x : Fin N => (i,x)) :=
    fun _ _ he => congrArg Prod.snd he
  have h := partial_matching (adjacency_hermitian ω) (adjacency_hermitian τ) hz hM
    (fun j => hω j j) (fun j => hτ j j) hf hf
  rw [Qvertex, Qvertex, ← sub_div, ← Finset.sum_sub_distrib, norm_div, Complex.norm_natCast]
  exact div_le_div_of_nonneg_right
    ((norm_sum_le _ _).trans (h.trans (mul_le_mul_of_nonneg_right hm (by positivity))))
    (Nat.cast_nonneg _)

theorem pair_freeze (hz : 0 < z.im) (hM : 0 ≤ M)
    (hω : Residual.EntryBound ω z M) (hτ : Residual.EntryBound τ z M)
    (hm : editMass (adjacency ω) (adjacency τ) ≤ m) {i j : V} (h : H.Adj i j) :
    ‖pairAvg τ z i j - pairAvg ω z i j‖ ≤ pairCost N M m z := by
  have hf : Function.Injective (fun x : Fin N => (i,x)) :=
    fun _ _ he => congrArg Prod.snd he
  have hg : Function.Injective (fun x : Fin N => (j,edgePerm ω i j x)) :=
    fun _ _ he => (edgePerm ω i j).injective (congrArg Prod.snd he)
  have h₁ := partial_matching (adjacency_hermitian ω) (adjacency_hermitian τ) hz hM
    (fun j => hω j j) (fun j => hτ j j) hf hg
  have h₂ := changed_neighbour hτ hM ω h
  simp only [pairAvg, h, if_true, ← sub_div, ← Finset.sum_sub_distrib,
    norm_div, Complex.norm_natCast]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply (norm_sum_le _ _).trans
  refine le_trans ?_ (add_le_add
    (h₂.trans (mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ 2*M)))
    (h₁.trans (mul_le_mul_of_nonneg_right hm (by positivity))))
  rw [← sum_add_distrib]
  exact sum_le_sum (fun _ _ => norm_sub_le_norm_sub_add_norm_sub _ _ _)


variable [NeZero N]

/-- G.freeze. The dependence on the size of the perturbation is
linear, including the change of the matching used in the numerator. -/
theorem freeze (hz : 0 < z.im) (hM : 0 ≤ M) (hB : 0 ≤ B)
    (hω : Residual.EntryBound ω z M) (hτ : Residual.EntryBound τ z M)
    (hq : ∀ i j, ‖Qedge ω z i j‖ ≤ B) (hv : ∀ i, ‖(Qvertex τ z i)⁻¹‖ ≤ B)
    (hm : editMass (adjacency ω) (adjacency τ) ≤ m) (i j : V) :
    ‖Qedge τ z i j - Qedge ω z i j‖ ≤ freezeCost N M m B z := by
  have hm0 := (edit_nonneg _ _).trans hm
  by_cases h : H.Adj i j
  · have ht := pairAvg_eq τ hz i j
    have ho := pairAvg_eq ω hz i j
    have he : Qedge τ z i j - Qedge ω z i j = (Qvertex τ z i)⁻¹ *
        (-(pairAvg τ z i j - pairAvg ω z i j) -
         (Qvertex τ z i - Qvertex ω z i) * Qedge ω z i j) := by
      rw [ht, ho]
      have hn := Qvertex_ne_zero τ hz i
      field_simp
      ring
    rw [he, norm_mul]
    apply mul_le_mul (hv i) _ (norm_nonneg _) hB
    refine (norm_sub_le _ _).trans ?_
    rw [norm_neg, norm_mul]
    exact add_le_add (pair_freeze hz hM hω hτ hm h)
      (mul_le_mul (vertex_freeze hz hM hω hτ hm i) (hq i j) (norm_nonneg _)
        (by unfold vertexCost; positivity))
  · rw [Qedge_of_nonedge τ z h, Qedge_of_nonedge ω z h, sub_zero, norm_zero]
    unfold freezeCost pairCost vertexCost
    positivity

/-- G.return. Compare with the fixed reference after first freezing the
empirical weights in the new local model. Only the fixed-weight comparison
is needed from the collar geometry. -/
theorem return_comparison (hz : 0 < z.im) (hM : 0 ≤ M) (hB : 0 ≤ B)
    (hω : Residual.EntryBound ω z M) (hτ : Residual.EntryBound τ z M)
    (hq : ∀ i j, ‖Qedge ω z i j‖ ≤ B) (hv : ∀ i, ‖(Qvertex τ z i)⁻¹‖ ≤ B)
    (hm : editMass (adjacency ω) (adjacency τ) ≤ m)
    {r : ℕ} {x y : Local.Site V N} {K d : ℝ} {ref : ℂ}
    (hp : IsUnit (Local.ext τ r x y z (Qedge τ z)))
    (hu : IsUnit (Local.ext τ r x y z (Qedge ω z)))
    (mp : Local.Mass τ r x y z (Qedge τ z) K)
    (mu : Local.Mass τ r x y z (Qedge ω z) K)
    (hc : ‖Local.localEntry τ r x y z (Qedge ω z) - ref‖ ≤ d) :
    ‖Local.localEntry τ r x y z (Qedge τ z) - ref‖ ≤ freezeCost N M m B z * K + d := by
  have hcost := freeze hz hM hB hω hτ hq hv hm
  have hc0 := (norm_nonneg _).trans (hcost x.1 y.1)
  have h := Local.change τ r x y z hp hu mp mu hc0 hcost
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add h hc)

end Lift
end RandomLift.Green
end
