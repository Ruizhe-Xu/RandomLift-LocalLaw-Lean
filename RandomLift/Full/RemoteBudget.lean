import RandomLift.Full.RemoteCut
import RandomLift.Full.DomainInputs

/-!
# The finite return cost for a remote deletion

The perturbation uses the enlarged radius, while the two exposed
vertices of the deleted edge are at least one local radius away.
All thresholds below are independent of the lift and of the energy.
-/

noncomputable section
open Filter
open scoped Classical

namespace RandomLift.Local
open Scale

def returnFactor (d n : ℕ) (J : ℝ) : ℝ :=
  4 * (1 + (d:ℝ) * (M₀ n J + 1)) *
    (2 * propagation (J^2) (K₀ n J) (RegularPoint.decay n J))^2

structure ReturnCost (d n : ℕ) (J β L : ℝ) : Prop where
  perturb : 2 * (1601 * (3 * (7 + Real.sqrt (M₀ n J)))) *
    (40000 * A₀ n J * (M₀ n J / 4)) ≤ L
  residue : 32 * 1600 * M₀ n J ≤ L
  remote : RegularPoint.decay n J ≤ β → 32 * returnFactor d n J ≤ L

theorem eventually_return_cost {d : ℕ} (hd : 3 ≤ d) (n : ℕ) (J β : ℝ) :
    ∀ᶠ N : ℕ in atTop, ReturnCost d n J β (lengthScale d N) := by
  have ht := lengthScale_growth hd
  filter_upwards [ht.eventually (eventually_ge_atTop
      (2 * (1601 * (3 * (7 + Real.sqrt (M₀ n J)))) * (40000 * A₀ n J * (M₀ n J / 4)))),
    ht.eventually (eventually_ge_atTop (32 * 1600 * M₀ n J)),
    ht.eventually (eventually_ge_atTop (32 * returnFactor d n J))] with N hp hr hc
  exact ⟨hp, hr, fun _ => hc⟩

private theorem large_lengths {r : ℕ} {L : ℝ} (h : 1 ≤ L) (hr : (r:ℝ) ≤ L) :
    startingLength (24 * r) ≤ 1600 * L ∧ pathLength (24 * r) ≤ 40000 * L := by
  unfold pathLength edgeLength startingLength forestDiameter
  push_cast
  constructor <;> linarith

private theorem small_perturbation {r : ℕ} {L e f u v M A : ℝ}
    (h : 1 ≤ L) (hr : (r:ℝ) ≤ L) (hm : 0 ≤ M) (ha : 0 ≤ A)
    (hu : u ≤ f) (hv : v ≤ (1/L)^3 * e / 2) (he : 0 ≤ e) (hef : e ≤ f)
    (hf : f ≤ 3 * (7 + Real.sqrt M) / L^8)
    (hcost : 2 * (1601 * (3 * (7 + Real.sqrt M))) * (40000 * A * (M / 4)) ≤ L) :
    (u + startingLength (24 * r) * v) * (pathLength (24 * r) * A * (M/4)) ≤ 1/2 := by
  have hl := zero_lt_one.trans_le h
  have hvf : v ≤ f := by
    have hp := pow_le_one₀ (by positivity : 0 ≤ 1/L) (by simpa only [div_le_iff₀ hl,one_mul] using h) (n := 3)
    linarith only [hv, he, hef, mul_le_mul_of_nonneg_right hp he]
  obtain ⟨h1,h2⟩ := large_lengths h hr
  have h3 : u + startingLength (24 * r) * v ≤ (1601 * L) * f := by
    have hf0 := he.trans hef
    linarith only [hu, mul_le_mul_of_nonneg_left hvf (starting_pos (24*r)).le,
      mul_le_mul_of_nonneg_right h1 hf0, mul_le_mul_of_nonneg_right h hf0]
  have h4 : 0 ≤ pathLength (24*r) := by
    unfold pathLength edgeLength startingLength
    positivity
  have h5 := h3.trans (mul_le_mul_of_nonneg_left hf (by positivity))
  calc
    _ ≤ 1601 * L * (3 * (7 + Real.sqrt M) / L^8) * (40000 * L * A * (M/4)) :=
      mul_le_mul h5 (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 ha)
        (by positivity)) (by positivity) (by positivity)
    _ = (1601 * (3 * (7 + Real.sqrt M))) * (40000 * A * (M/4)) / L^6 := by
      field_simp
      ring
    _ ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity : 0 < L^6)]
      linarith only [hcost, le_self_pow₀ h (by decide : 6 ≠ 0)]

private theorem small_residue {r : ℕ} {L v e M : ℝ}
    (h : 1 ≤ L) (hr : (r:ℝ) ≤ L) (hm : 0 ≤ M)
    (hv : v ≤ (1/L)^3 * e / 2) (he : 0 ≤ e) (hcost : 32 * 1600 * M ≤ L) :
    2 * (v * (startingLength (24 * r) * M)) ≤ (e / L) / 32 := by
  have hl := zero_lt_one.trans_le h
  have hs := (large_lengths h hr).1
  have h0 := starting_pos (24 * r)
  calc
    _ ≤ 2 * (((1/L)^3 * e / 2) * (1600 * L * M)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hv (mul_le_mul_of_nonneg_right hs hm)
        (by positivity) (by positivity)) (by norm_num)
    _ = (32 * 1600 * M) * e / (32 * L^2) := by field_simp; ring
    _ ≤ L * e / (32 * L^2) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hcost he) (by positivity)
    _ = (e / L) / 32 := by field_simp; ring


variable {V : Type} [Fintype V] [LinearOrder V] {H : SimpleGraph V} [DecidableRel H.Adj]
    {N : ℕ} {g : Regime N} {z : ℂ} {m : Physical H} {ω : Lift H N}
    {J c γ β δ : ℝ} {S : Finset ℝ} {B : Bands} {a b₀ : ℕ}

omit [DecidableRel H.Adj] in
private theorem small_remote {n j d : ℕ} (can : Canonical d γ β δ a b₀ S B g)
    (hz : g.d.All z) (hJ : 1 ≤ J) (hM : 0 ≤ M₀ n J)
    (cost : ReturnCost d n J β g.L) (hβ : RegularPoint.decay n J ≤ β) (hj : j ≤ 2) :
    remoteCost j d (localRadius d N γ) (M₀ n J + 1) (J^2) (K₀ n J) (RegularPoint.decay n J) ≤
      (g.eps m z / g.L) / 32 := by
  let r := localRadius d N γ
  let b := RegularPoint.decay n J
  have hb : 0 ≤ b := le_trans (by norm_num) (RegularPoint.decay_bounds n hJ).1
  have hbl : b ≤ 1 := (RegularPoint.decay_bounds n hJ).2.le
  have hp : (b^r)^2 ≤ g.tail := by
    rw [can.tail]
    exact (sq_le (pow_nonneg hb r) (pow_le_one₀ hb hbl)).trans (pow_le_pow_left₀ hb hβ r)
  have hc := cost.remote hβ
  have hh : 0 ≤ returnFactor d n J := by unfold returnFactor; positivity
  have h0 : (j:ℝ)^2 ≤ 4 := by
    exact (pow_le_pow_left₀ (Nat.cast_nonneg j) (by exact_mod_cast hj : (j:ℝ) ≤ 2) 2).trans
      (by norm_num)
  have h1 : g.L^2 * g.tail ≤ g.eps m z := by
    have ha := can.amin
    exact le_trans (mul_le_mul (pow_le_pow_right₀ g.hL (by omega : 2 ≤ 3*a))
      (le_add_of_nonneg_right (one_div_nonneg.mpr (mul_nonneg (Nat.cast_nonneg N)
        (g.d.hb.trans_le hz.2).le))) g.ht (pow_nonneg g.log_pos.le _)) (can.eps_lower m z)
  calc
    _ ≤ 4 * (1 + (d:ℝ) * (M₀ n J + 1)) * (2 * propagation (J^2) (K₀ n J) b * b^r)^2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h0 (by positivity)) (sq_nonneg _)
    _ = returnFactor d n J * (b^r)^2 := by
      unfold returnFactor b
      rw [mul_pow (2 * _)]
      simp only [mul_assoc]
    _ ≤ returnFactor d n J * g.tail := mul_le_mul_of_nonneg_left hp hh
    _ ≤ g.L / 32 * g.tail := mul_le_mul_of_nonneg_right (by linarith only [hc]) g.ht
    _ ≤ (g.eps m z / g.L) / 32 := by
      rw [le_div_iff₀ (by norm_num : (0:ℝ) < 32), le_div_iff₀ g.log_pos]
      linarith only [h1]


/-- Numerical estimates shared by large and small ambient components. -/
theorem return_estimates [NeZero N] (reg : Regular m S δ J c)
    (can : Canonical H.maxDegree γ β δ a b₀ S B g)
    (sz : CostSizes g m γ J c) (hz : g.d.Inside z)
    (hbad : (g.profile m (localRadius H.maxDegree N γ) ω).BadG g.L z)
    (cost : ReturnCost H.maxDegree (Fintype.card V) J β g.L)
    (hβ : RegularPoint.decay (Fintype.card V) J ≤ β) :
    ∃ L M C K B c b : ℝ, Constants m z c L M C b K ∧ 1 ≤ L ∧ 0 < b ∧ 0 ≤ B ∧
      (∀ i j, H.Adj i j → ‖Qedge ω z i j‖ ≤ B) ∧ (∀ i j, H.Adj i j → Qedge ω z i j ≠ 0) ∧
      perturbation ω m z (24 * localRadius H.maxDegree N γ) *
        (pathLength (24 * localRadius H.maxDegree N γ) * pathCut C K * (pathMass L M K/4)) ≤ 1/2 ∧
      ∀ n : ℕ, n ≤ 2 →
      2 * (residue ω z * pathTotal (24 * localRadius H.maxDegree N γ) L M K) +
        remoteCost n H.maxDegree (localRadius H.maxDegree N γ) B L K b ≤ g.eps m z / g.L / 16 := by
  obtain ⟨hi,hp,hz'⟩ := can.inner hz
  obtain ⟨s,hs⟩ := reg.point z hi hp hz'
  have h₁ := (RegularPoint.decay_bounds (Fintype.card V) reg.one).1
  have ha : g.d.All z := ⟨hz.1, hz.2.1⟩
  have he := g.eps_pos m ha
  have hf : g.eps m z ≤ g.envelope m z := star_lower ..
  have hu : directed ω m z ≤ g.envelope m z := by
    have hd : directed ω m z ≤ 1 * g.envelope m z := hbad.1.2.1
    exact (one_mul (g.envelope m z)) ▸ hd
  have hv : residue ω z ≤ (1/g.L)^3 * g.eps m z / 2 := hbad.2.1
  refine ⟨J^2,J^3,J,K₀ (Fintype.card V) J,M₀ (Fintype.card V) J + 1,
    s/J^2,RegularPoint.decay (Fintype.card V) J,hs.constants hp sz.deg,one_le_pow₀ reg.one,
    lt_of_lt_of_le (by norm_num) h₁,add_nonneg sz.Mpos zero_le_one,?_,?_,?_,?_⟩
  · intro i j hij
    have hb := (directed_bound ω m z i j).trans (hu.trans (envelope_one sz ha))
    linarith only [sz.edge z hz i j hij,hb,norm_sub_norm_le (Qedge ω z i j) (m.edge z i j)]
  · intro i j hij heq
    have hb := (directed_bound ω m z i j).trans (hu.trans (sz.close z hz))
    rw [heq, zero_sub, norm_neg] at hb
    linarith only [sz.cpos, sz.elo z hz i j hij, hb]
  · exact small_perturbation g.hL can.rle sz.Mpos sz.Cpos hu hv he.le hf
      (can.envelope_upper ha (sz.vertex z ha) sz.Mpos) cost.perturb
  intro n hn
  have hsmall := small_residue g.hL can.rle sz.Mpos hv he.le cost.residue
  exact (add_le_add hsmall (small_remote (m := m) can ha reg.one sz.Mpos cost hβ hn)).trans_eq
    (by ring)

end RandomLift.Local


namespace RandomLift.Green.Sites
open Local Sampling Scale

variable {V α κ ν : Type} [Fintype V] [LinearOrder V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {N : ℕ}
    {I : PosEdge H → Type} [∀ e, Fintype (I e)] [∀ e, DecidableEq (I e)]
    [Fintype α] [Fintype κ] [DecidableEq κ] [Fintype ν] [DecidableEq ν]
    {ω τ : Lift H N} {z : ℂ} {s : Slots I α N} {r : Groups I → Bool}
    {x y : Site V N} {m : Physical H}
    {G T : SimpleGraph (Site V N)} [DecidableRel G.Adj] [DecidableRel T.Adj]
    {E : Finset (Site V N)} {g : Regime N}
    {J c γ β δ : ℝ} {S : Finset ℝ} {B : Bands} {a b₀ : ℕ}

/-- The frozen return comparison with all numerical errors absorbed. -/
theorem frozen_return_le [NeZero N] (P : Sites κ ν ω s r x y)
    (hG : Realm τ G (24 * localRadius H.maxDegree N γ))
    (hT : Realm τ T (24 * localRadius H.maxDegree N γ))
    (remote : Remote G T x y E (localRadius H.maxDegree N γ))
    (chart : Trim G P.inside (Set.range P.core))
    (window : Trim T (restricted τ (localRadius H.maxDegree N γ) x y)
      (patch τ (localRadius H.maxDegree N γ) x y))
    (hcard : E.card ≤ 2)
    (reg : Local.Regular m S δ J c) (can : Canonical H.maxDegree γ β δ a b₀ S B g)
    (sz : CostSizes g m γ J c) (hz : g.d.Inside z)
    (hbad : (g.profile m (localRadius H.maxDegree N γ) ω).BadG g.L z)
    (cost : ReturnCost H.maxDegree (Fintype.card V) J β g.L)
    (hβ : RegularPoint.decay (Fintype.card V) J ≤ β) :
    ‖localEntry τ (localRadius H.maxDegree N γ) x y z (Qedge ω z) - (P.A z)⁻¹ P.u P.t‖ ≤
      g.eps m z / g.L / 16 := by
  obtain ⟨_,_,_,_,_,_,_,hreg,_,hb,hB,hq,had,hs,hc⟩ := return_estimates reg can sz hz hbad cost hβ
  exact (P.frozen_cut_return hG hT remote chart window (g.d.hb.trans_le hz.2.1)
    hreg hb hB hq had hs).trans (hc _ hcard)

end RandomLift.Green.Sites
end

