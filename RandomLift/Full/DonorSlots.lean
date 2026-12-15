import RandomLift.Full.DonorReady
import RandomLift.Full.SwitchChart
import RandomLift.Full.RawDraw

/-!
# Signed donor rows for legal arrays

The raw data uses one sheet for every nondistinguished position. Dividing
the row by the total group size incorporates the original slot at exactly
the same normalization as the subsequent return calculation.
-/

noncomputable section
open Finset RandomLift.Sampling RandomLift.Residual
open scoped Classical

namespace RandomLift.Green

variable {V α κ ν C : Type} [Fintype V] [LinearOrder V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {N : ℕ}
    {J : PosEdge H → Type} [∀ e, Fintype (J e)] [∀ e, DecidableEq (J e)]
    [Fintype α] [DecidableEq α] [Fintype κ] [DecidableEq κ] [Fintype ν] [DecidableEq ν]
    {ω : Lift H N} {z : ℂ} {s : Slots J α N} {r : Groups J → Bool} {a : α}
    {x y : Local.Site V N} {R : ℕ} {e L : ℝ} {b : UniformBounds}

def donorTail (r : Groups J → Bool) (i : Groups J) : V :=
  if r i then i.1.1.2 else i.1.1.1

def donorHead (r : Groups J → Bool) (i : Groups J) : V :=
  if r i then i.1.1.1 else i.1.1.2

omit [Fintype V] [DecidableRel H.Adj] [∀ e, Fintype (J e)] [∀ e, DecidableEq (J e)] in
theorem donor_adj (r : Groups J → Bool) (i : Groups J) :
    H.Adj (donorTail r i) (donorHead r i) := by
  unfold donorTail donorHead
  split
  · exact i.1.2.1.symm
  · exact i.1.2.1

def donorRow (a : α) (i : Groups J) (j : DonorIndex J a) : ℂ :=
  if j.1 = i then (Fintype.card α : ℂ)⁻¹ else 0

def donorData (ω : Lift H N) (z : ℂ) (R : ℕ) (r : Groups J → Bool) (a : α)
    (j : DonorIndex J a) : Fin N → ℂ :=
  draws ω z R (donorTail r j.1) (donorHead r j.1)

def retained (ω : Lift H N) (R : ℕ) (r : Groups J → Bool) (a : α)
    (u : DonorIndex J a → Fin N) : Prop :=
  ∀ j, u j ∉ excludedLabels ω R (donorTail r j.1)

def rowValue (ω : Lift H N) (z : ℂ) (R : ℕ) (r : Groups J → Bool) (a : α)
    (u : DonorIndex J a → Fin N) (i : Groups J) : ℂ :=
  ∑ j, donorRow a i j * donorData ω z R r a j (u j)

theorem donorRow_sum (a : α) (i : Groups J) (F : DonorIndex J a → ℂ) :
    ∑ j, donorRow a i j * F j =
      (Fintype.card α : ℂ)⁻¹ * ∑ k : {k : α // k ≠ a}, F (i,k) := by
  rw [Fintype.sum_prod_type, sum_eq_single i]
  · simp only [donorRow, if_true, mul_sum]
  · intro j _ hj
    simp [donorRow, hj]
  · simp

omit [∀ e, DecidableEq (J e)] [∀ e, Fintype (J e)] [Fintype α] [DecidableEq α] in
theorem donor_value (i : Groups J) (k : α) :
    let G := green (adjacency ω) z
    let l := origin ω s r (i,k)
    let w := target ω s r (i,k)
    Algebra.donor (G l l) (G l w) (G w w) =
      donorValue ω z (donorTail r i) (donorHead r i) l.2 := by
  cases hr : r i
  · simp [donorValue,headDiag,middle,Residual.diag,donorTail,donorHead,origin,target,firstSite,
      secondSite, hr,edgePerm_pos]
  · simp only [donorValue,headDiag,middle,Residual.diag,donorTail,donorHead,origin,target,
      firstSite,secondSite,hr,if_true]
    rw [edgePerm_reverse,edgePerm_pos]
    simp

omit [∀ e, DecidableEq (J e)] in
theorem Sites.donor_off (P : Sites κ ν ω s r x y) (ha : P.a = a)
    (hgood : retained ω R r a (raw a (origin ω s r)))
    (i : Groups J) (k : {k : α // k ≠ a}) :
    P.h z i k - frozenQ ω z r i =
      donorData ω z R r a (i,k) (raw a (origin ω s r) (i,k)) := by
  have hg := hgood (i,k)
  simp only [Sites.h, ha, if_neg k.property, donorData, draws, population,
    Algebra.truncatedDonor,if_neg hg]
  rw [donor_value]
  change donorValue ω z (donorTail r i) (donorHead r i) (origin ω s r (i,k)).2 -
      frozenQ ω z r i = donorValue ω z (donorTail r i) (donorHead r i)
      (origin ω s r (i,k)).2 - Qedge ω z (donorTail r i) (donorHead r i)
  cases hr : r i <;> simp [frozenQ, donorTail, donorHead, hr]

theorem Sites.donor_identity (P : Sites κ ν ω s r x y) (ha : P.a = a)
    (hgood : retained ω R r a (raw a (origin ω s r))) (i : Groups J) :
    avg univ (P.h z i) - frozenQ ω z r i =
      rowValue ω z R r a (raw a (origin ω s r)) i +
      (Fintype.card α : ℂ)⁻¹ * (P.oldH z i i - frozenQ ω z r i) := by
  let q := frozenQ ω z r i
  letI : Nonempty α := ⟨a⟩
  have hc : (Fintype.card α : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hm : avg univ (P.h z i) - q =
      (Fintype.card α : ℂ)⁻¹ * ∑ k, (P.h z i k - q) := by
    rw [avg, card_univ, sum_sub_distrib, sum_const, nsmul_eq_mul, card_univ]
    field_simp
  rw [hm, ← sum_erase_add _ _ (mem_univ a), mul_add, rowValue, donorRow_sum]
  rw [sum_subtype (p := fun k => k ≠ a) (univ.erase a) (by simp)]
  congr 2
  · exact sum_congr rfl fun k _ => P.donor_off ha hgood i k
  · simp [Sites.h,ha,q]


theorem Sites.donor_bounds (P : Sites κ ν ω s r x y) (ha : P.a = a)
    (hgood : retained ω R r a (raw a (origin ω s r)))
    (hctrl : ∀ i j, H.Adj i j → DonorControl ω z i j (excludedLabels ω R i) b e L)
    {rb t : ℝ}
    (hold : ∀ i, ‖P.oldH z i i - frozenQ ω z r i‖ ≤ rb) (hr : b.radiusConstant * e ≤ rb)
    (hrow : ∀ i, ‖rowValue ω z R r a (raw a (origin ω s r)) i‖ ≤ t) :
    (∀ i k, ‖P.h z i k - frozenQ ω z r i‖ ≤ rb) ∧
    ∀ i, ‖avg univ (P.h z i) - frozenQ ω z r i‖ ≤ t + (Fintype.card α : ℝ)⁻¹ * rb := by
  constructor
  · intro i k
    by_cases hk : k = a
    · simpa [Sites.h,hk,ha] using hold i
    have hd := P.donor_off (z := z) ha hgood i ⟨k,hk⟩
    rw [show P.h z i k - _ = _ from hd]
    exact ((hctrl _ _ (donor_adj r i)).width _).trans hr
  · intro i
    rw [P.donor_identity ha hgood i]
    refine (norm_add_le _ _).trans (add_le_add (hrow i) ?_)
    rw [norm_mul,norm_inv,Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left (hold i) (by positivity)

theorem donor_bias (a : α) (r : Groups J → Bool)
    (hctrl : ∀ i j, H.Adj i j → DonorControl ω z i j (excludedLabels ω R i) b e L)
    (i : Groups J) :
    ‖∑ j, donorRow a i j * avg univ (donorData ω z R r a j)‖ ≤
      b.meanConstant * ((1/L)^3 * e) := by
  letI : Nonempty α := ⟨a⟩
  have hα : 0 < (Fintype.card α : ℝ) := by exact_mod_cast Fintype.card_pos
  have hcard : (Fintype.card {k : α // k ≠ a} : ℝ) ≤ Fintype.card α := by
    exact_mod_cast Fintype.card_subtype_le (fun k : α => k ≠ a)
  rw [donorRow_sum]
  simp only [donorData, sum_const, card_univ, nsmul_eq_mul, norm_mul, norm_inv,
    Complex.norm_natCast]
  refine le_trans ?_ (hctrl _ _ (donor_adj r i)).bias
  rw [inv_mul_le_iff₀ hα]
  exact mul_le_mul_of_nonneg_right hcard (norm_nonneg _)


def donorVariance (a : α) (b : UniformBounds) (e : ℝ) :=
  (Fintype.card {k : α // k ≠ a} : ℝ) *
    (((Fintype.card α : ℝ)⁻¹)^2 * (b.radiusConstant*e)^2)

theorem variance_eq (a : α) (b : UniformBounds) (e : ℝ) (i : Groups J) :
    ∑ j, ‖donorRow a i j‖^2 * (b.radiusConstant*e)^2 = donorVariance a b e := by
  rw [Fintype.sum_prod_type, sum_eq_single i]
  · simp [donorRow,donorVariance]
  · intro j _ hj
    simp [donorRow,hj]
  · simp

def donorCost (a : α) (b : UniformBounds) (e t : ℝ) :=
  4 * Real.exp (-(t^2)/(4 * donorVariance a b e))

def donorTests (ω : Lift H N) (z : ℂ) (R : ℕ) (r : Groups J → Bool) (a : α)
    (b : UniformBounds) (e L t : ℝ)
    (D B : Finset (DonorIndex J a → Fin N)) (Z : (DonorIndex J a → Fin N) → ℝ)
    (hgeo : ∀ u, u ∉ B → u ∈ D ∧ retained ω R r a u)
    (hctrl : ∀ i j, H.Adj i j → DonorControl ω z i j (excludedLabels ω R i) b e L)
    (hZ : ∀ u, 0 ≤ Z u) (ht : 0 < t) (hw : 0 < donorVariance a b e)
    (budget : prob B + avg univ Z + Fintype.card (Groups J) * donorCost a b e t ≤ 1/2) :
    CollarTests (DonorIndex J a) (Fin N) (Groups J) where
  A := univ.filter fun u => u ∉ B ∧ Z u ≤ 1 ∧
    ∀ i, ‖rowValue ω z R r a u i‖ ≤ t + b.meanConstant * ((1/L)^3*e)
  D := D
  B := B
  Z := Z
  X := donorData ω z R r a
  c := donorRow a
  b := fun _ => b.radiusConstant*e
  t := t
  d := b.meanConstant * ((1/L)^3*e)
  legal := fun u hu => (hgeo u (mem_filter.mp hu).2.1).1
  success := fun u hu hz hr => mem_filter.mpr ⟨mem_univ _,hu,hz,hr⟩
  nonneg := hZ
  positive := ht
  width := fun i => by rw [variance_eq]; exact hw
  bound := fun j x => (hctrl _ _ (donor_adj r j.1)).width x
  bias := donor_bias a r hctrl
  budget := by
    simp only [variance_eq, sum_const, card_univ, nsmul_eq_mul]
    exact budget


theorem Sites.legal_donor_bounds
    {p : Code H N C} (w : Arrays (legalArrays p a r))
    (P : Sites κ ν w.1 (legalSlots p a r w) r x y) (ha : P.a = a)
    {rb t : ℝ} {D B : Finset (DonorIndex J a → Fin N)} {Z : (DonorIndex J a → Fin N) → ℝ}
    {hgeo : ∀ u, u ∉ B → u ∈ D ∧ retained w.1 R r a u}
    {hctrl : ∀ i j, H.Adj i j → DonorControl w.1 z i j (excludedLabels w.1 R i) b e L}
    {hZ : ∀ u, 0 ≤ Z u} {ht : 0 < t} {hw : 0 < donorVariance a b e}
    {budget : prob B + avg univ Z + Fintype.card (Groups J) * donorCost a b e t ≤ 1/2}
    (hu : raw a w.2.val ∈ (donorTests w.1 z R r a b e L t D B Z hgeo hctrl hZ ht hw budget).A)
    (hold : ∀ i, ‖P.oldH z i i - frozenQ w.1 z r i‖ ≤ rb) (hr : b.radiusConstant * e ≤ rb) :
    (∀ i k, ‖P.h z i k - frozenQ w.1 z r i‖ ≤ rb) ∧
    ∀ i, ‖avg univ (P.h z i) - frozenQ w.1 z r i‖ ≤
      t + b.meanConstant * ((1/L)^3*e) + (Fintype.card α : ℝ)⁻¹ * rb := by
  obtain ⟨hb,_,hrow⟩ := (mem_filter.mp hu).2
  have hg := (hgeo _ hb).2
  rw [← (legalSlots_spec w).2] at hg hrow
  exact P.donor_bounds ha hg hctrl hold hr hrow

end RandomLift.Green
end

