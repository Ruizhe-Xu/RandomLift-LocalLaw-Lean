import RandomLift.Model
import RandomLift.Resolvent
import RandomLift.Algebra

/-!
# Empirical coordinates on the full lift

The two directed arrays are extended by zero on nonedges. This convention
lets us sum over the vertex type of the head, without choosing an enumeration
of the outgoing directed edges. There is no positivity assumption on Qedge.
-/

noncomputable section

open Finset

namespace RandomLift

variable {V : Type*} [LinearOrder V] [Fintype V] {H : SimpleGraph V} [DecidableRel H.Adj]
  {N : ℕ} (ω : Lift H N) {z : ℂ}

def Qvertex (ω : Lift H N) (z : ℂ) (i : V) : ℂ :=
  (∑ a : Fin N, green (adjacency ω) z (i,a) (i,a)) / (N : ℂ)

def pairAvg (ω : Lift H N) (z : ℂ) (i j : V) : ℂ :=
  (∑ a : Fin N, if H.Adj i j then
    green (adjacency ω) z (i,a) (j,edgePerm ω i j a) else 0) / (N : ℂ)

def Qedge (ω : Lift H N) (z : ℂ) (i j : V) : ℂ :=
  -pairAvg ω z i j / Qvertex ω z i

theorem pairAvg_of_nonedge (z : ℂ) {i j : V} (h : ¬H.Adj i j) :
    pairAvg ω z i j = 0 := by simp [pairAvg,h]

theorem Qedge_of_nonedge (z : ℂ) {i j : V} (h : ¬H.Adj i j) :
    Qedge ω z i j = 0 := by simp [Qedge,pairAvg_of_nonedge ω z h]

theorem pairAvg_symm (z : ℂ) (i j : V) : pairAvg ω z i j = pairAvg ω z j i := by
  unfold pairAvg
  congr 1
  rw [← Equiv.sum_comp (edgePerm ω i j) (fun a =>
    if H.Adj j i then green (adjacency ω) z (j,a) (i,edgePerm ω j i a) else 0)]
  apply sum_congr rfl
  intro a _
  rw [edgePerm_reverse_apply,
    (green_symm (adjacency_symm ω) z).apply (i,a) (j,edgePerm ω i j a)]
  simp only [H.adj_comm]

theorem Qvertex_continuousAt (hz : 0 < z.im) (i : V) :
    ContinuousAt (fun w => Qvertex ω w i) z := by
  apply ContinuousAt.div_const
  apply tendsto_finset_sum
  intro a _
  exact green_continuousAt (adjacency_hermitian ω) hz _ _

theorem pairAvg_continuousAt (hz : 0 < z.im) (i j : V) :
    ContinuousAt (fun w => pairAvg ω w i j) z := by
  apply ContinuousAt.div_const
  apply tendsto_finset_sum
  intro a _
  by_cases h : H.Adj i j
  · simp only [if_pos h]
    exact green_continuousAt (adjacency_hermitian ω) hz _ _
  · simp only [if_neg h]
    exact continuousAt_const

variable [NeZero N]

theorem Qvertex_im_pos (hz : 0 < z.im) (i : V) :
    0 < (Qvertex ω z i).im := by
  rw [Qvertex, Complex.div_natCast_im, Complex.im_sum]
  exact div_pos (sum_pos (fun a _ => green_im_pos (adjacency_hermitian ω) hz (i,a))
    univ_nonempty) (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N))

theorem Qvertex_ne_zero (hz : 0 < z.im) (i : V) : Qvertex ω z i ≠ 0 := by
  intro h
  have hp := Qvertex_im_pos ω hz i
  simp [h] at hp

theorem Qedge_continuousAt (hz : 0 < z.im) (i j : V) :
    ContinuousAt (fun w => Qedge ω w i j) z :=
  (pairAvg_continuousAt ω hz i j).neg.div (Qvertex_continuousAt ω hz i)
    (Qvertex_ne_zero ω hz i)

omit [NeZero N] in
private theorem diagonal_row (hz : 0 < z.im) (i : V) (a : Fin N) :
    (∑ j : V, if H.Adj i j then green (adjacency ω) z (i,a) (j,edgePerm ω i j a)
      else 0) = 1 + z * green (adjacency ω) z (i,a) (i,a) := by
  have h := mul_green (adjacency_hermitian ω) hz
  rw [sub_mul, scalar_eq_smul_one, Matrix.smul_mul, Matrix.one_mul] at h
  have hh := congrArg (fun A : Matrix (V × Fin N) (V × Fin N) ℂ => A (i,a) (i,a)) h
  simp only [Matrix.sub_apply, adjacency_mul_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.one_apply_eq] at hh
  rw [← sub_eq_iff_eq_add.mp hh]
  apply sum_congr rfl
  intro j _
  rw [(green_symm (adjacency_symm ω) z).apply (i,a) (j,edgePerm ω i j a)]

/-- F.empirical. The diagonal row of the exact resolvent equation averaged
over the whole fibre. -/
theorem empirical_identity (hz : 0 < z.im) (i : V) :
    1 + z * Qvertex ω z i = ∑ j : V, pairAvg ω z i j := by
  unfold Qvertex pairAvg
  rw [← Finset.sum_div, Finset.sum_comm]
  simp only [diagonal_row ω hz, sum_add_distrib, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, ← Finset.mul_sum]
  have hN : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  field_simp

/-- F.empirical. Division only uses a vertex coordinate. -/
theorem empirical_reconstruction (hz : 0 < z.im) (i : V) :
    -1 / Qvertex ω z i = z + ∑ j : V, Qedge ω z i j := by
  unfold Qedge
  rw [← Finset.sum_div, Finset.sum_neg_distrib, ← empirical_identity ω hz i]
  have hi := Qvertex_ne_zero ω hz i
  field_simp

theorem pairAvg_eq (hz : 0 < z.im) (i j : V) :
    pairAvg ω z i j = -Qvertex ω z i * Qedge ω z i j := by
  unfold Qedge
  have hi := Qvertex_ne_zero ω hz i
  field_simp

/-- Nonbacktracking sum at the head, excluding the reverse directed edge. -/
def outgoingExcept (q : V → V → ℂ) (i j : V) : ℂ :=
  ∑ k ∈ univ.erase i, q j k

theorem reconstruction_head (hz : 0 < z.im) (i j : V) :
    -1 / Qvertex ω z j =
      z + outgoingExcept (Qedge ω z) i j + -pairAvg ω z i j / Qvertex ω z j := by
  rw [empirical_reconstruction ω hz j, pairAvg_symm ω z i j, add_assoc]
  change _ = z + ((∑ k ∈ univ.erase i, Qedge ω z j k) + Qedge ω z j i)
  rw [sum_erase_add _ _ (mem_univ _)]

/-- R.defect for the actual empirical data, in the sign convention of the
blueprint. The nonzero hypothesis on the directed numerator is explicit. -/
theorem empirical_signedResidual (hz : 0 < z.im) {i j : V} (hp : pairAvg ω z i j ≠ 0) :
    -pairAvg ω z i j * Qvertex ω z j *
      Algebra.residual (Qedge ω z i j) z (outgoingExcept (Qedge ω z) i j) =
    Algebra.defect (Qvertex ω z i) (pairAvg ω z i j) (Qvertex ω z j) :=
  Algebra.signedResidual (Qvertex_ne_zero ω hz i) (Qvertex_ne_zero ω hz j) hp
    (reconstruction_head ω hz i j)

section Balance

variable {m : V → ℂ} {mE : V → V → ℂ}

omit [NeZero N] in
theorem dyson_head_identity {i j : V}
    (hv : -1 / m j = z + ∑ k, mE j k)
    (he : -1 / mE i j = z + outgoingExcept mE i j) :
    1 / m j = 1 / mE i j - mE j i := by
  rw [← sum_erase_add _ _ (mem_univ i), ← add_assoc] at hv
  change -1 / m j = z + outgoingExcept mE i j + mE j i at hv
  rw [← he, neg_div, neg_div] at hv
  linear_combination -hv

omit [NeZero N] [DecidableRel H.Adj] in
theorem dyson_reciprocal
    (hm : ∀ i, m i ≠ 0) (hmE : ∀ i j, H.Adj i j → mE i j ≠ 0)
    (hv : ∀ i, -1 / m i = z + ∑ j, mE i j)
    (he : ∀ i j, H.Adj i j → -1 / mE i j = z + outgoingExcept mE i j)
    {i j : V} (h : H.Adj i j) :
    m i * mE i j = m j * mE j i :=
  Algebra.reciprocal (hm i) (hm j) (hmE i j h) (hmE j i h.symm)
    (dyson_head_identity (hv j) (he i j h)) (dyson_head_identity (hv i) (he j i h.symm))

omit [LinearOrder V] [NeZero N] [DecidableRel H.Adj] in
private theorem bipartite_sum {p : V → V → ℂ} {σ : V → ℂ}
    (hσ : ∀ i j, H.Adj i j → σ i = -σ j)
    (h0 : ∀ i j, ¬H.Adj i j → p i j = 0)
    (hs : ∀ i j, H.Adj i j → p i j = p j i) :
    (∑ i, σ i * ∑ j, p i j) = 0 := by
  let S := ∑ i, σ i * ∑ j, p i j
  have h : S = -S := by
    simp only [S, mul_sum, ← sum_neg_distrib]
    rw [sum_comm]
    refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
    by_cases hij : H.Adj i j
    · rw [hσ i j hij, hs i j hij, neg_mul]
    · simp only [h0 i j hij, h0 j i (fun h => hij h.symm), mul_zero, neg_zero]
  have hS : (2 : ℂ) * S = 0 := by rw [two_mul, ← eq_neg_iff_add_eq_zero]; exact h
  exact (mul_eq_zero.mp hS).resolve_left (by norm_num)

/-- C.balance. No assumption on the sizes of the colour classes. The signs
can be arbitrary complex weights that reverse across every edge. -/
theorem bipartite_balance (hz : 0 < z.im) {σ : V → ℂ}
    (hσ : ∀ i j, H.Adj i j → σ i = -σ j)
    (hm : ∀ i, m i ≠ 0) (hmE : ∀ i j, H.Adj i j → mE i j ≠ 0)
    (h0 : ∀ i j, ¬H.Adj i j → mE i j = 0)
    (hv : ∀ i, -1 / m i = z + ∑ j, mE i j)
    (he : ∀ i j, H.Adj i j → -1 / mE i j = z + outgoingExcept mE i j) :
    (∑ i, σ i * (Qvertex ω z i - m i)) = 0 := by
  have hsum := bipartite_sum (p := fun i j => pairAvg ω z i j + m i * mE i j) hσ
    (fun i j h => by simp [pairAvg_of_nonedge ω z h,h0 i j h])
    (fun i j h => by dsimp only; rw [pairAvg_symm ω z i j,dyson_reciprocal hm hmE hv he h])
  have hz' : z ≠ 0 := fun h => by simp [h] at hz
  apply mul_left_cancel₀ hz'
  rw [mul_zero, ← hsum, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_add_distrib, ← empirical_identity ω hz i, ← mul_sum]
  have hi := (div_eq_iff (hm i)).mp (hv i)
  linear_combination σ i * hi

end Balance

end RandomLift
