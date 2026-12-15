import RandomLift.Full.PairControl
import RandomLift.Full.PairErrors

/-!
# Scalar controls shared by all rematchings

The perturbed empirical head identity bounds the two inverse coefficients
of every ideal matched pair. A separate normalization estimate includes
the original slot in the signed mean.
-/

noncomputable section
open Finset
namespace RandomLift.Residual

namespace UniformBounds
variable (b : UniformBounds)
def idealConstant := b.U/b.c + 2*b.U + 2*b.U*(b.U/b.c)

theorem ideal_nonneg : 0 ≤ b.idealConstant := by
  have h := b.hu
  have hc := b.hc
  unfold idealConstant
  positivity
end UniformBounds

variable {V : Type} [Fintype V] [LinearOrder V] {H : SimpleGraph V}
  [DecidableRel H.Adj] {N : ℕ} [NeZero N] {ω : Lift H N} {z : ℂ} {i j : V}
  {b : UniformBounds} {e L : ℝ} {bad bad' : Finset (Fin N)}

theorem DonorControl.upper (h : DonorControl ω z i j bad b e L) (hij : H.Adj i j) :
    ‖Qedge ω z i j‖ ≤ b.U/b.c := by
  rw [Qedge,norm_div,norm_neg]
  exact div_le_div₀ b.hu (norm_pairAvg h.entry hij) b.hc h.vertexLower

theorem DonorControl.ideal (h : DonorControl ω z i j bad b e L)
    (hr : DonorControl ω z j i bad' b e L) (hz : 0 < z.im) (hij : H.Adj i j) :
    let u := (Qedge ω z i j)⁻¹
    let v := (Qedge ω z j i)⁻¹
    u*v-1 ≠ 0 ∧ ‖v/(u*v-1)‖ ≤ b.idealConstant ∧ ‖1/(u*v-1)‖ ≤ b.idealConstant := by
  let D := Qvertex ω z j
  let q := Qedge ω z i j
  let t := Qedge ω z j i
  let R := edgeR ω z i j
  have hD : D ≠ 0 := Qvertex_ne_zero ω hz j
  have hq : q ≠ 0 := norm_pos_iff.mp (b.hc.trans_le h.edgeLower)
  have ht : t ≠ 0 := norm_pos_iff.mp (b.hc.trans_le hr.edgeLower)
  have he : q⁻¹ - t = D⁻¹ - R := by
    have hh := reconstruction_head ω hz i j
    rw [pairAvg_symm ω z i j] at hh
    change -1/D = z + outgoingExcept (Qedge ω z) i j + t at hh
    change q⁻¹ - t = D⁻¹ - (-1/q - z - outgoingExcept (Qedge ω z) i j)
    rw [neg_div,one_div] at hh ⊢
    linear_combination hh
  have ha : 1/2 ≤ ‖1-D*R‖ := by
    have hs : ‖D*R‖ ≤ 1/2 := h.residualSmall
    have hn := norm_sub_norm_le (1:ℂ) (D*R)
    rw [norm_one] at hn
    linarith
  have hx := norm_pos_iff.mp ((by norm_num : (0:ℝ)<1/2).trans_le ha)
  have hd : q⁻¹*t⁻¹-1 = (1-D*R)/(D*t) := by
    rw [eq_div_iff (mul_ne_zero hD ht)]
    field_simp at he ⊢
    linear_combination t * he
  have hn : ‖D/(1-D*R)‖ ≤ 2*b.U := by
    rw [norm_div]
    exact (div_le_div₀ b.hu (norm_Qvertex h.entry j) (by norm_num : (0:ℝ)<1/2) ha).trans_eq
      (by ring)
  have hU := b.hu
  have hc := b.hc
  change q⁻¹*t⁻¹-1 ≠ 0 ∧ ‖t⁻¹/(q⁻¹*t⁻¹-1)‖ ≤ _ ∧ ‖1/(q⁻¹*t⁻¹-1)‖ ≤ _
  rw [hd]
  refine ⟨div_ne_zero hx (mul_ne_zero hD ht),?_,?_⟩
  · rw [show t⁻¹/((1-D*R)/(D*t)) = D/(1-D*R) by field_simp]
    exact hn.trans ((le_add_of_nonneg_left (by positivity : 0 ≤ b.U/b.c)).trans
      (le_add_of_nonneg_right (by positivity : 0 ≤ 2*b.U*(b.U/b.c))))
  · rw [show 1/((1-D*R)/(D*t)) = D/(1-D*R)*t by field_simp,norm_mul]
    exact (mul_le_mul hn (hr.upper hij.symm) (norm_nonneg _) (by positivity)).trans
      (le_add_of_nonneg_left (by positivity))

end RandomLift.Residual


namespace RandomLift.Green
open Sampling Residual

variable {V α κ ν : Type} [Fintype V] [LinearOrder V] {H : SimpleGraph V}
    [DecidableRel H.Adj] {N : ℕ} {J : PosEdge H → Type}
    {ω : Lift H N} {z : ℂ} {b : UniformBounds} {e K L : ℝ} {R : ℕ}

theorem pairData [NeZero N] (hz : 0 < z.im)
    (hctrl : ∀ i j, H.Adj i j → DonorControl ω z i j (excludedLabels ω R i) b e L)
    (r : Groups J → Bool) :
    Sites.PairData (frozenQ ω z r) (reverseQ ω z r) b.idealConstant := by
  refine ⟨b.ideal_nonneg, ?_, ?_, ?_⟩
  · intro i
    rw [(frozen_eq ω z r i).1]
    exact norm_pos_iff.mp (b.hc.trans_le (hctrl _ _ (donor_adj r i)).edgeLower)
  · intro i
    have hi := donor_adj r i
    have ht := b.hu
    have hc := b.hc
    rw [(frozen_eq ω z r i).1]
    unfold UniformBounds.idealConstant
    exact ((hctrl _ _ hi).upper hi).trans
      ((le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity)))
  intro i c
  have hi := donor_adj r i
  cases c <;> simp only [Sites.pinWeight,Bool.not_true,Bool.not_false,Bool.false_eq_true,if_false,
    if_true,(frozen_eq ω z r i).1,(frozen_eq ω z r i).2]
  · exact (hctrl _ _ hi.symm).ideal (hctrl _ _ hi) hz hi.symm
  · exact (hctrl _ _ hi).ideal (hctrl _ _ hi.symm) hz hi

variable [∀ e, Fintype (J e)] [∀ e, DecidableEq (J e)]
    [Fintype α] [DecidableEq α] [Fintype κ] [DecidableEq κ] [Fintype ν] [DecidableEq ν]
    {s : Slots J α N} {r : Groups J → Bool} {x y : Local.Site V N}

theorem Sites.centered_signed (P : Sites κ ν ω s r x y)
    (hg : retained ω R r P.a (raw P.a (origin ω s r)))
    (hctrl : ∀ i j, H.Adj i j → DonorControl ω z i j (excludedLabels ω R i) b e L)
    (hdiag : ∀ i, ‖P.oldH z i i - frozenQ ω z r i‖ ≤ K*e)
    (hrow : ∀ i, ‖rowValue ω z R r P.a (raw P.a (origin ω s r)) i‖ ≤
      e/L^3 + b.meanConstant * ((1/L)^3*e))
    (hk : 1 ≤ K) (hb : b.radiusConstant ≤ K) (hm : 1+b.meanConstant ≤ K/2)
    (he : 0 < e) (hl : 2 ≤ L) (hc : L^8 ≤ (Fintype.card α : ℝ)) :
    (∀ i k, ‖P.h z i k - frozenQ ω z r i‖ ≤ K*e) ∧
      ∀ i, ‖avg univ (P.h z i) - frozenQ ω z r i‖ ≤ K*e/L^3 := by
  obtain ⟨ha,hd⟩ := P.donor_bounds rfl hg hctrl hdiag (mul_le_mul_of_nonneg_right hb he.le) hrow
  refine ⟨ha,fun i => (hd i).trans ?_⟩
  have hL : 1 ≤ L := by linarith
  have hp : 0 < L := zero_lt_one.trans_le hL
  have hK : 0 < K := zero_lt_one.trans_le hk
  have hc' : 2*L^3 ≤ (Fintype.card α : ℝ) := by
    apply le_trans _ hc
    have h₁ := mul_le_mul_of_nonneg_right hl (by positivity : 0 ≤ L^3)
    rw [← pow_succ'] at h₁
    exact h₁.trans (pow_le_pow_right₀ hL (by decide))
  have hm' : e/L^3 + b.meanConstant * ((1/L)^3*e) ≤ (K/2)*(e/L^3) := by
    apply le_trans _ (mul_le_mul_of_nonneg_right hm (by positivity : 0 ≤ e/L^3))
    exact le_of_eq (by ring)
  have hi := mul_le_mul_of_nonneg_right
    (one_div_le_one_div_of_le (by positivity : 0 < 2*L^3) hc') (by positivity : 0 ≤ K*e)
  rw [one_div,one_div] at hi
  exact (add_le_add hm' hi).trans_eq (by field_simp; ring)

end RandomLift.Green
end

