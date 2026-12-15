import RandomLift.Full.DonorSlots
import RandomLift.Full.ReverseQ

/-!
# Old donor inverse entries

The defect bounds both off-diagonal inverse entries. Each diagonal entry
is compared to the inverse reference in its own orientation by the same
signed identity, using the symmetry of the empirical edge numerator.
-/
noncomputable section
namespace RandomLift.Residual
open Algebra
variable {b : UniformBounds} {e : ℝ}

theorem diagonal_estimate {A B d i p w ξ : ℂ}
    (he : 0 < e) (hd : b.d ≤ ‖d‖) (hw : b.c ≤ ‖w‖)
    (hp : p = -i*w) (heq : d = -(B+ξ))
    (hA : ‖A-i‖ ≤ b.a*e) (hB : ‖B-p‖ ≤ b.a*e) (hx : ‖ξ‖ ≤ b.w*e) :
    ‖A/d - w⁻¹‖ ≤ b.pairConstant*e := by
  have hn := norm_pos_iff.mp (b.d0.trans_le hd)
  have hw' := norm_pos_iff.mp (b.hc.trans_le hw)
  have hs : A/d - w⁻¹ = ((A-i)+((B-p)+ξ)/w)/d := by
    rw [hp]
    field_simp
    rw [heq]
    ring
  have ha := b.a0
  have hbw := b.w0
  have hc := b.hc
  rw [hs, norm_div]
  have hh := ((norm_add_le _ _).trans (add_le_add hA (show ‖((B-p)+ξ)/w‖ ≤
      (b.a*e+b.w*e)/b.c by
    rw [norm_div]
    exact div_le_div₀ (by positivity) ((norm_add_le _ _).trans (add_le_add hB hx)) hc hw)))
  refine (div_le_div₀ (by positivity) hh b.d0 hd).trans ?_
  unfold UniformBounds.pairConstant
  rw [div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ b.d0.le
  have h := mul_nonneg hbw he.le
  rw [add_mul,add_mul,div_mul_eq_mul_div,add_mul]
  linarith only [h]

private theorem inverse_formula {A B C : ℂ} {T : Matrix Bool Bool ℂ}
    (hd : pairDet A B C ≠ 0) (ha : T false false = A) (hb : T false true = B)
    (hb' : T true false = B) (hc : T true true = C) :
    ∀ u v, T⁻¹ u v = (if u = v then (if u then A else C) else -B) / pairDet A B C := by
  let E : Matrix Bool Bool ℂ := Matrix.of fun u v =>
    (if u = v then (if u then A else C) else -B) / pairDet A B C
  have hi : T⁻¹ = E := by
    apply Matrix.inv_eq_right_inv
    ext u v
    cases u <;> cases v <;> simp [Matrix.mul_apply,Fintype.sum_bool,ha,hb,hb',hc,E,
      Matrix.one_apply] <;> field_simp <;> (try unfold pairDet) <;> ring
  intro u v
  rw [hi]
  rfl

variable {V : Type*} [LinearOrder V] [Fintype V]
  {H : SimpleGraph V} [DecidableRel H.Adj]
  {N : ℕ} {ω : Lift H N} {z : ℂ} {i j : V}
  {bad : Finset (Fin N)} {x : Fin N} {L : ℝ}

theorem DonorControl.pair [NeZero N] (h : DonorControl ω z i j bad b e L)
    (hz : 0 < z.im) (hrev : b.c ≤ ‖Qedge ω z j i‖) (hx : x ∉ bad)
    {T : Matrix Bool Bool ℂ}
    (ha : T false false = diag ω z i x)
    (hb : T false true = middle ω z i j x)
    (hb' : T true false = middle ω z i j x)
    (hc : T true true = headDiag ω z i j x) (u v : Bool) :
    ‖T⁻¹ u v‖ ≤ b.U/b.d ∧
    ‖T⁻¹ u v - (if u = v then
      (if u then (Qedge ω z i j)⁻¹ else (Qedge ω z j i)⁻¹) else 1)‖ ≤ b.pairConstant*e := by
  have hd := h.det x hx
  have hn := norm_pos_iff.mp (b.d0.trans_le hd)
  rw [inverse_formula hn ha hb hb' hc]
  constructor
  · rw [norm_div]
    apply div_le_div₀ b.hu _ b.d0 hd
    split
    · split <;> exact h.entry _ _
    · rw [norm_neg]; exact h.entry _ _
  · split
    · split
      · exact diagonal_estimate h.positive hd h.edgeLower (pairAvg_eq ω hz i j)
          (det_identity x) (h.fluct.ain x hx) (h.fluct.bin x hx) (h.excess x hx)
      · have hp := (pairAvg_symm ω z i j).trans (pairAvg_eq ω hz j i)
        exact diagonal_estimate h.positive hd hrev hp
          (det_identity x) (h.fluct.cin x hx) (h.fluct.bin x hx) (h.excess x hx)
    · rw [pairCoupling hn, add_sub_cancel_left, norm_div]
      have ha' := b.a0
      have hw := b.w0
      have hc' := b.hc
      have he := h.positive
      apply (div_le_div₀ (by positivity) (h.excess x hx) b.d0 hd).trans
      unfold UniformBounds.pairConstant
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) he.le) b.d0.le

end RandomLift.Residual


namespace RandomLift.Green
open Sampling Residual

variable {V α κ ν : Type} [Fintype V] [LinearOrder V] {H : SimpleGraph V}
    [DecidableRel H.Adj] {N : ℕ} {J : PosEdge H → Type}
    [∀ e, Fintype (J e)] [∀ e, DecidableEq (J e)]
    [Fintype α] [DecidableEq α] [Fintype κ] [DecidableEq κ] [Fintype ν] [DecidableEq ν]
    {ω : Lift H N} {z : ℂ} {s : Slots J α N} {r : Groups J → Bool}
    {x y : Local.Site V N} {b : UniformBounds} {e L : ℝ} {R : ℕ}

omit [∀ e, Fintype (J e)] [∀ e, DecidableEq (J e)] in
theorem frozen_eq (ω : Lift H N) (z : ℂ) (r : Groups J → Bool) (i : Groups J) :
    frozenQ ω z r i = Qedge ω z (donorTail r i) (donorHead r i) ∧
    reverseQ ω z r i = Qedge ω z (donorHead r i) (donorTail r i) := by
  cases hr : r i <;> simp [reverseQ,frozenQ,donorTail,donorHead,hr]

omit [Fintype V] [∀ e, Fintype (J e)] [∀ e, DecidableEq (J e)]
  [Fintype α] [DecidableEq α] in
theorem directed_slots (ω : Lift H N) (s : Slots J α N) (r : Groups J → Bool)
    (a : α) (i : DonorIndex J a) :
    let w := raw a (origin ω s r) i
    origin ω s r (i.1,i.2.val) = (donorTail r i.1, w) ∧
    target ω s r (i.1,i.2.val) =
      (donorHead r i.1,edgePerm ω (donorTail r i.1) (donorHead r i.1) w) := by
  cases hr : r i.1
  · simp [raw,donorTail,donorHead,origin,target,firstSite,secondSite, hr,edgePerm_pos]
  · simp only [raw,donorTail,donorHead,origin,target,firstSite,secondSite,hr,if_true]
    rw [edgePerm_reverse,edgePerm_pos]
    simp

omit [∀ e, DecidableEq (J e)] [DecidableEq α] in
theorem Sites.pair_bounds [NeZero N] (P : Sites κ ν ω s r x y)
    (hz : 0 < z.im) (hg : retained ω R r P.a (raw P.a (origin ω s r)))
    (hctrl : ∀ i j, H.Adj i j → DonorControl ω z i j (excludedLabels ω R i) b e L) :
    (∀ i u v, ‖(P.pairMatrix z i)⁻¹ u v‖ ≤ b.U/b.d) ∧
    (∀ i u v, ‖(P.pairMatrix z i)⁻¹ u v - (if u = v then (if u then
      (frozenQ ω z r i.1)⁻¹ else (reverseQ ω z r i.1)⁻¹) else 1)‖ ≤ b.pairConstant*e) := by
  have hp (i : DonorIndex J P.a) (u v : Bool) :
      ‖(P.pairMatrix z i)⁻¹ u v‖ ≤ b.U/b.d ∧
      ‖(P.pairMatrix z i)⁻¹ u v - (if u = v then (if u then
        (frozenQ ω z r i.1)⁻¹ else (reverseQ ω z r i.1)⁻¹) else 1)‖ ≤ b.pairConstant*e := by
    have hij := donor_adj r i.1
    have he := directed_slots ω s r P.a i
    rw [(frozen_eq ω z r i.1).1,(frozen_eq ω z r i.1).2]
    refine (hctrl _ _ hij).pair hz (hctrl _ _ hij.symm).edgeLower (hg i) ?_ ?_ ?_ ?_ u v
    all_goals simp only [pairMatrix,K,Matrix.submatrix_apply,(P.donor_at i).1,
      (P.donor_at i).2,he.1,he.2]
    · rfl
    · rfl
    · exact (green_symm (adjacency_symm ω) z).apply _ _
    · rfl
  exact ⟨fun i u v => (hp i u v).1, fun i u v => (hp i u v).2⟩

end RandomLift.Green
end

