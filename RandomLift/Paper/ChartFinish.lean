import RandomLift.Paper.TraceReady
import RandomLift.Full.RemoteBudget

/-!
# Collecting the bounds on one switched array

The two budgets use half of the tolerance each. The set to which the
sample must return is always the original, fully labelled violation set.
-/
noncomputable section
open Filter Finset RandomLift.Sampling
open scoped Classical
namespace RandomLift.Green
open Local Scale Continuation

set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 1200

variable {V κ ν : Type} [Fintype V] [LinearOrder V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {N : ℕ} {g : Regime N}
    {m : Physical H} {J γ β δ c K : ℝ} {a b₀ q : ℕ} {S : Finset ℝ} {B : Bands}
    {z : ℂ} {x y : Site V N} {ω : Lift H N}

def freezeLevel (d n : ℕ) (J c : ℝ) :=
  freezeThreshold d (2*U₀ n J + 1) (1/c + 2*M₀ n J + 1) (M₀ n J)

theorem draw_modifications (d : StubCount H N) {F : Finset (Site V N)}
    {L : ℝ} (hL : 1 ≤ L) (hs : (F.card:ℝ) +
      2 * (Fintype.card (DonorIndex d.J (0 : Fin (donors d L+1))) : ℝ) ≤ L^a) :
    modifications d.J (Fin (donors d L+1)) ≤ 4*L^a := by
  apply freeze_size d hL
  have hn : Fintype.card (DonorIndex d.J (0 : Fin (donors d L+1))) =
      Fintype.card (Groups d.J) * donors d L := by
    unfold DonorIndex
    rw [Fintype.card_prod]
    simp
  rw [hn,Nat.cast_mul] at hs
  push_cast
  linarith only [hs,Nat.cast_nonneg (α:=ℝ) F.card]

theorem shell_growth [NeZero N] {n : ℝ} (can : Canonical H.maxDegree γ β δ a b₀ S B g)
    (sz : CostSizes g m γ J c) (hz : g.d.Inside z)
    (hk : 7+Real.sqrt (M₀ (Fintype.card V) J) ≤ K) (h : n ≤ g.L^a) :
    n * g.eps m z ≤ K / g.L^2 := by
  have ha : g.d.All z := ⟨hz.1,hz.2.1⟩
  have hp := g.log_pos
  have he := g.eps_pos m ha
  have hu := can.eps_upper ha (sz.vertex z ha) sz.Mpos
  have hk' : 0 ≤ K := by linarith only [hk,Real.sqrt_nonneg (M₀ (Fintype.card V) J)]
  calc
    _ ≤ g.L^a * g.eps m z := mul_le_mul_of_nonneg_right h he.le
    _ ≤ g.L^a * (K / g.L^(2*a)) := mul_le_mul_of_nonneg_left
      (hu.trans (div_le_div_of_nonneg_right hk (by positivity))) (by positivity)
    _ = K / g.L^a := by rw [two_mul,pow_add]; field_simp; ring
    _ ≤ _ := div_le_div_of_nonneg_left hk' (by positivity)
      (pow_le_pow_right₀ g.hL (by have := can.amin; omega))

theorem group_growth [NeZero N] (can : Canonical H.maxDegree γ β δ a b₀ S B g)
    (sz : CostSizes g m γ J c) (hz : g.d.Inside z)
    (hk : 7+Real.sqrt (M₀ (Fintype.card V) J) ≤ K)
    {n : ℝ} (hn : 1 ≤ n) (h : n^2 ≤ g.L^a) :
    n^3 * g.eps m z ≤ K/g.L^2 := by
  have ha : g.d.All z := ⟨hz.1,hz.2.1⟩
  have hp := g.log_pos
  exact growth_order g.hL (by have := can.amin; omega) hn h
    (g.eps_pos m ha) ((can.eps_upper ha (sz.vertex z ha) sz.Mpos).trans
      (div_le_div_of_nonneg_right hk (by positivity)))

/-- A fixed N only needs these scalar estimates in addition to the
asymptotic size conditions in the preliminary lemmas. -/
structure Ready (g : Regime N) (m : Physical H) (γ β J c K : ℝ) (q : ℕ) : Prop where
  size : CostSizes g m γ J c
  wide : Wide g m γ J c
  ret : ReturnCost H.maxDegree (Fintype.card V) J β g.L
  one : 1 ≤ K
  M : M₀ (Fintype.card V) J ≤ K
  C : traceSize (Fintype.card V) J ≤ K
  eps : 7+Real.sqrt (M₀ (Fintype.card V) J) ≤ K
  large : 16384*K^10 ≤ g.L
  freeze : freezeLevel H.maxDegree (Fintype.card V) J c ≤ g.L
  tail : ∀ e : ℝ, 0 < e → 4*Real.exp (-(e/g.L/16)^2/(4*rowVariance K g.L e)) +
    1/((fixedCut g.L).factorial:ℝ) ≤ markTail H N q

theorem ready (hd : 3 ≤ H.maxDegree) (deg : ∀ i, 3 ≤ H.degree i)
    (reg : Regular m S δ J c)
    (hK : 1 ≤ K) (hM : M₀ (Fintype.card V) J ≤ K)
    (hC : traceSize (Fintype.card V) J ≤ K)
    (he : 7+Real.sqrt (M₀ (Fintype.card V) J) ≤ K) (q : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ {g : Regime N},
      Canonical H.maxDegree γ β δ a b₀ S B g → Ready g m γ β J c K q := by
  have hg := lengthScale_growth hd
  filter_upwards [reg.eventually (γ:=γ) (β:=β) (a:=a) (b₀:=b₀) (B:=B) hd deg,
    wide_eventually (γ:=γ) (β:=β) (a:=a) (b₀:=b₀) (B:=B) reg hd deg,
    eventually_return_cost hd (Fintype.card V) J β,
    hg.eventually (eventually_ge_atTop (16384*K^10)),
    hg.eventually (eventually_ge_atTop (freezeLevel H.maxDegree (Fintype.card V) J c)),
    group_tail H.maxDegree (q+6+codeWidth H) hd (zero_lt_one.trans_le hK)]
    with N s w t l f b g can
  rw [← can.log] at t l f
  refine ⟨s can,w can,t,hK,hM,hC,he,l,f,?_⟩
  rw [can.log]
  exact b

variable [Fintype κ] [DecidableEq κ] [Fintype ν] [DecidableEq ν]

theorem Ready.finish [NeZero N] (h : Ready g m γ β J c K q)
    (hd : 3 ≤ H.maxDegree) (reg : Regular m S δ J c)
    (can : Canonical H.maxDegree γ β δ a b₀ S B g)
    (hz : g.d.Inside z) (hβ : RegularPoint.decay (Fintype.card V) J ≤ β)
    {ℓ : ℕ} (hdec : β^ℓ ≤ 1/g.L^3)
    {k : Mark H N (localRadius H.maxDegree N γ)}
    (hω : ω ∈ violation (goodSet H N γ) (localRadius H.maxDegree N γ) m g.B
      (g.eps m) g.L z (marked ℓ) x y k)
    {s : Slots k.2.J (Fin (donors k.2 g.L+1)) N}
    {P : Sites κ ν ω s k.2.dir x y}
    (hp : 1 ≤ (Fintype.card (Groups k.2.J):ℝ))
    (hg : (Fintype.card (Groups k.2.J):ℝ)^3 * g.eps m z ≤ K/g.L^2)
    (hm : modifications k.2.J (Fin (donors k.2 g.L+1)) ≤ 4*g.L^a)
    (hi : P.Interior P.inside (6*localRadius H.maxDegree N γ) ℓ)
    (o : Old P z K (g.eps m z) g.L)
    (hr : ∀ σ, let τ := orientedSwitch ω s k.2.dir σ
      τ ∈ violation (goodSet H N γ) (localRadius H.maxDegree N γ) m g.B
        (g.eps m) g.L z (marked ℓ) x y k →
      ‖localEntry τ (localRadius H.maxDegree N γ) x y z (Qedge ω z) - (P.A z)⁻¹ P.u P.t‖ ≤
        g.eps m z/g.L/16) :
    Nonempty (Sample ω s k.2.dir x y (localRadius H.maxDegree N γ) z (g.eps m z/max 8 g.L)
      (markTail H N q) (violation (goodSet H N γ) (localRadius H.maxDegree N γ) m g.B
        (g.eps m) g.L z (marked ℓ) x y k)) := by
  have ht := trace_ready reg can h.wide hz (mem_event.mp hω).2.1.1 hβ hdec h.M h.C hi
  have he := g.eps_pos m (z:=z) ⟨hz.1,hz.2.1⟩
  have hc : Fintype.card (Groups k.2.J) ≤ Fintype.card (Fin (donors k.2 g.L+1)) := by
    rw [Fintype.card_fin]
    have hn : (Fintype.card (Groups k.2.J):ℝ) ≤ donors k.2 g.L :=
      (le_max_left ..).trans (Nat.le_ceil _)
    exact Nat.le_succ_of_le (by exact_mod_cast hn)
  obtain ⟨b,hb⟩ := slot_bounds o ht h.one h.large he hp hg hc (h.tail _ he)
  have hf := freeze_ready reg hd h.size.deg can h.size hz hω
  refine ⟨hf.sample P o.sep b ?_ ?_⟩
  · rw [hb]
    exact hr
  · have hh := freeze_cost m can hz hf.M0 hf.B0 h.size.Mpos h.freeze hm
      (by unfold modifications; positivity)
    have hL : 8 ≤ g.L := by linarith only [h.large,one_le_pow₀ h.one (n:=10)]
    rw [max_eq_right hL]
    linarith only [hh, div_pos he g.log_pos]

end RandomLift.Green
