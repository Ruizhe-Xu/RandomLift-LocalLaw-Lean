import RandomLift.Paper.SlotBounds

/-! Uniform estimates for the two vectors and the boundary matrix.
The larger radius in the diameter estimate is paid for in the polynomial
constant in the cut bound. -/
noncomputable section
open Filter Finset RandomLift.Sampling
open scoped Classical
namespace RandomLift.Green
open Local Scale

variable {V α κ ν : Type} [Fintype V] [LinearOrder V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {N : ℕ} {g : Regime N}
    {m : Physical H} {J γ β δ c : ℝ} {a b₀ : ℕ} {S : Finset ℝ} {B : Bands}

def traceSize (n : ℕ) (J : ℝ) :=
  2 * Local.propagation (J^2) (K₀ n J) (RegularPoint.decay n J)

abbrev Wide (g : Regime N) (m : Physical H) (γ J c : ℝ) :=
  Sizes g m (M₀ (Fintype.card V) J) (A₀ (Fintype.card V) J)
    (pathLength (6*localRadius H.maxDegree N γ)) 0 c g.L

theorem wide_eventually (reg : Regular m S δ J c) (hd : 3 ≤ H.maxDegree)
    (deg : ∀ i, 3 ≤ H.degree i) :
    ∀ᶠ N : ℕ in atTop, ∀ {g : Regime N},
      Canonical H.maxDegree γ β δ a b₀ S B g → Wide g m γ J c := by
  have hh := const_order (Fintype.card V) reg.one
  have hm := zero_le_one.trans (reg.one.trans (hh.1.trans hh.2.1))
  filter_upwards [eventually_sizes hd hm hh.2.2 reg.pos (by norm_num : 0 ≤ (20000:ℝ))]
    with N h g can
  refine h can (reg.sizes deg can) ?_ ?_ le_rfl (by linarith [g.hL]) g.log_pos le_rfl
  · unfold pathLength edgeLength startingLength
    positivity
  · unfold pathLength edgeLength startingLength forestDiameter
    push_cast
    linarith only [g.hL,can.rle]

variable {D : PosEdge H → Type} [∀ e, Fintype (D e)] [∀ e, DecidableEq (D e)]
    [Fintype α] [Fintype κ] [DecidableEq κ] [Fintype ν] [DecidableEq ν]
    {ω : Lift H N} {s : Slots D α N} {r : Groups D → Bool} {x y : Site V N}
    {P : Sites κ ν ω s r x y} {z : ℂ} {K : ℝ} {ℓ : ℕ}

theorem trace_ready [NeZero N] (reg : Regular m S δ J c)
    (can : Canonical H.maxDegree γ β δ a b₀ S B g)
    (sz : Wide g m γ J c) (hz : g.d.Inside z)
    (ok : (g.profile m (localRadius H.maxDegree N γ) ω).Omega 1 z)
    (hβ : RegularPoint.decay (Fintype.card V) J ≤ β)
    (hdec : β^ℓ ≤ 1/g.L^3)
    (hk : M₀ (Fintype.card V) J ≤ K) (hk' : traceSize (Fintype.card V) J ≤ K)
    (h : P.Interior P.inside (6*localRadius H.maxDegree N γ) ℓ) :
    Traces P z K g.L := by
  have ha : g.d.All z := ⟨hz.1,hz.2.1⟩
  have ho : directed ω m z ≤ 1*g.envelope m z := ok.2.1
  obtain ⟨hE,hp,hm⟩ := can.inner hz
  obtain ⟨t,hreg⟩ := reg.point z hE hp hm
  have ht := size_test sz ha (by
    linarith [g.env_pos m ha] : directed ω m z ≤ 3*g.envelope m z)
  have hb : 0 < RegularPoint.decay (Fintype.card V) J := by
    linarith [(RegularPoint.decay_bounds (Fintype.card V) reg.one).1]
  obtain ⟨hu,hr,hc,hall,hx,hy⟩ := h.propagation hp (hreg.constants hp sz.deg) hb ht
  have hrow : traceSize (Fintype.card V) J * RegularPoint.decay (Fintype.card V) J ^ ℓ ≤
      rowSize K g.L := by
    have hp' := sz.Mpos.trans hk
    unfold rowSize
    rw [← mul_one_div]
    exact mul_le_mul hk' ((pow_le_pow_left₀ hb.le hβ ℓ).trans hdec) (by positivity) hp'
  exact ⟨hu, fun i => (hr i).trans hrow,fun i => (hc i).trans hrow,
    fun i => (hall i).trans hk,hx.trans hk,hy.trans hk⟩

end RandomLift.Green
