import RandomLift.Full.Preparation
import RandomLift.Full.Sizes
import RandomLift.Full.RegularDomain
import RandomLift.Full.PathBridge

/-! Reduction from the bounded-domain regularity estimates to all the
kernel and short-step inputs used by continuation. -/
noncomputable section
open Filter
namespace RandomLift.Local
open Exposure Continuation Scale
variable {V : Type*} [LinearOrder V] [Fintype V] {H : SimpleGraph V} [DecidableRel H.Adj]
  {N : ℕ} {g : Regime N} {m : Physical H}
  {J c γ β δ : ℝ} {S : Finset ℝ} {B : Bands} {a b₀ : ℕ}

/-- The part of T.regularity used here. J and c are uniform constants.
The normalization of the imaginary parts may vary with the spectral point. -/
structure Regular (m : Physical H) (S : Finset ℝ) (δ J c : ℝ) : Prop where
  one : 1 ≤ J
  pos : 0 < c
  upper : ∀ z : ℂ, z.re ∈ energies H.maxDegree δ S → 0 < z.im → ∀ i, ‖m.vertex z i‖ ≤ J
  point : ∀ z : ℂ, z.re ∈ energies H.maxDegree δ S → 0 < z.im → ‖z‖ ≤ 2*H.maxDegree →
    ∃ s, RegularPoint m z J s
  vlo : ∀ z : ℂ, z.re ∈ energies H.maxDegree δ S → 0 < z.im → ‖z‖ ≤ 2*H.maxDegree →
    ∀ i, 3*c ≤ ‖m.vertex z i‖
  elo : ∀ z : ℂ, z.re ∈ energies H.maxDegree δ S → 0 < z.im → ‖z‖ ≤ 2*H.maxDegree →
    ∀ i j, H.Adj i j → 3*c ≤ ‖m.edge z i j‖

def K₀ (n : ℕ) (J : ℝ) := RegularPoint.cycleCost n J
def M₀ (n : ℕ) (J : ℝ) := pathMass (J^2) (J^3) (K₀ n J)
def U₀ (n : ℕ) (J : ℝ) := pathBound (J^2) (K₀ n J)
def A₀ (n : ℕ) (J : ℝ) := pathCut J (K₀ n J)
def T₀ (n : ℕ) (J : ℝ) (r : ℕ) := pathTotal r (J^2) (J^3) (K₀ n J)

theorem const_order (n : ℕ) (hJ : 1 ≤ J) :
    J ≤ U₀ n J ∧ U₀ n J ≤ M₀ n J ∧ 0 ≤ A₀ n J := by
  have hk : 0 < K₀ n J := RegularPoint.cycleCost_pos n hJ
  have hj : 0 < J := by linarith
  refine ⟨?_,le_max_left ..,?_⟩
  · have hi (x : ℝ) (hx : 0 ≤ x) : x ≤ edgeBound x (K₀ n J) :=
      le_add_of_nonneg_right (by positivity)
    exact (le_self_pow₀ hJ (by decide : 2 ≠ 0)).trans
      ((hi _ (sq_nonneg _)).trans (hi _ (by unfold edgeBound; positivity)))
  unfold A₀ pathCut edgeCut
  positivity

omit [LinearOrder V] in
theorem Canonical.inner (can : Canonical H.maxDegree γ β δ a b₀ S B g)
    {z : ℂ} (hz : g.d.Inside z) :
    z.re ∈ energies H.maxDegree δ S ∧ 0 < z.im ∧ ‖z‖ ≤ 2*H.maxDegree := by
  have he := hz.1
  rw [can.energy] at he
  have h := g.d.hb.trans_le hz.2.1
  have htop := hz.2.2
  rw [can.top] at htop
  have hsq := pow_le_pow_left₀ h.le htop 2
  rw [cap_sq (abs_le.mpr ⟨he.1,he.2.1⟩)] at hsq
  refine ⟨he,h,?_⟩
  rw [Complex.norm_eq_sqrt_sq_add_sq,Real.sqrt_le_iff]
  exact ⟨by positivity,by linarith only [hsq]⟩

theorem Regular.sizes (reg : Regular m S δ J c) (deg : ∀ i, 3 ≤ H.degree i)
    (can : Canonical H.maxDegree γ β δ a b₀ S B g) :
    PhysicalSizes g m (M₀ (Fintype.card V) J) c := by
  have hh := const_order (Fintype.card V) reg.one
  have hm := hh.1.trans hh.2.1
  refine ⟨deg,?_,?_,?_,?_⟩
  · intro z hz i
    exact (reg.upper z (by rw [← can.energy]; exact hz.1) (g.d.hb.trans_le hz.2) i).trans hm
  · intro z hz i j hij
    obtain ⟨he,hp,hb⟩ := can.inner hz
    obtain ⟨_,h⟩ := reg.point z he hp hb
    exact (h.edge _ _ hij).trans hm
  · intro z hz
    obtain ⟨he,hp,hb⟩ := can.inner hz
    exact reg.vlo z he hp hb
  intro z hz
  obtain ⟨he,hp,hb⟩ := can.inner hz
  exact reg.elo z he hp hb

theorem length_cost {r : ℕ} (hL : 1 ≤ g.L) (hr : (r:ℝ) ≤ g.L)
    (n : ℕ) (hm : 1 ≤ M₀ n J) :
    0 ≤ pathLength r ∧ pathLength r ≤ (3000*M₀ n J)*g.L ∧
    0 ≤ T₀ n J r ∧ T₀ n J r ≤ (3000*M₀ n J)*g.L := by
  have hs : 0 ≤ startingLength r := by unfold startingLength; positivity
  have h : startingLength r ≤ 100*g.L := by
    unfold startingLength forestDiameter
    push_cast
    linarith
  have hp := le_mul_of_one_le_left (zero_le_one.trans hL) hm
  have ht : T₀ n J r = startingLength r * M₀ n J := rfl
  rw [ht]
  refine ⟨by unfold pathLength edgeLength; positivity,?_,mul_nonneg hs (zero_le_one.trans hm),?_⟩
  · unfold pathLength edgeLength
    linarith only [h,hL,hp]
  linarith only [mul_le_mul_of_nonneg_right h (zero_le_one.trans hm),hp,hL]

theorem Regular.comparisons (reg : Regular m S δ J c) (hd : 3 ≤ H.maxDegree)
    (deg : ∀ i, 3 ≤ H.degree i) (can : Canonical H.maxDegree γ β δ a b₀ S B g)
    (ω : Lift H N) (hω : ω ∈ barOmega H N (typicalRadius H.maxDegree N γ) γ) :
    ∃ p : Paths g m (localRadius H.maxDegree N γ) ω
      (M₀ (Fintype.card V) J) (A₀ (Fintype.card V) J)
      (pathLength (localRadius H.maxDegree N γ)) (T₀ (Fintype.card V) J (localRadius H.maxDegree N γ)),
      ∀ z (hz : g.d.Inside z) x y, (p.data z hz).W x y x y ≤ U₀ (Fintype.card V) J := by
  have hh := const_order (Fintype.card V) reg.one
  refine pathBridge g m _ ω (β := RegularPoint.decay (Fintype.card V) J) ?_
    (reg.one.trans (hh.1.trans hh.2.1)) hd deg can.top can.degree can.rsize
    (barOmega_oneCycle hω)
  intro z hz
  obtain ⟨he,hp,hb⟩ := can.inner hz
  obtain ⟨_,h⟩ := reg.point z he hp hb
  exact ⟨_,h.constants hp deg⟩

abbrev CostSizes (g : Regime N) (m : Physical H) (γ J c : ℝ) :=
  Sizes g m (M₀ (Fintype.card V) J) (A₀ (Fintype.card V) J)
    (pathLength (localRadius H.maxDegree N γ))
    (T₀ (Fintype.card V) J (localRadius H.maxDegree N γ)) c g.L

theorem Regular.eventually (reg : Regular m S δ J c) (hd : 3 ≤ H.maxDegree)
    (deg : ∀ i, 3 ≤ H.degree i) :
    ∀ᶠ N : ℕ in atTop, ∀ {g : Regime N},
      Canonical H.maxDegree γ β δ a b₀ S B g → CostSizes g m γ J c := by
  have hh := const_order (Fintype.card V) reg.one
  have hm := reg.one.trans (hh.1.trans hh.2.1)
  have h₀ := zero_le_one.trans hm
  filter_upwards [eventually_sizes hd h₀ hh.2.2 reg.pos
    (show 0 ≤ 3000*M₀ (Fintype.card V) J by positivity)] with N h g can
  obtain ⟨h₁,h₂,h₃,h₄⟩ := length_cost g.hL can.rle _ hm
  exact h can (reg.sizes deg can) h₁ h₂ h₃ h₄ g.log_pos le_rfl

end RandomLift.Local
