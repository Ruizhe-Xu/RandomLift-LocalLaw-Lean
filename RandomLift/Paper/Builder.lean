import RandomLift.Paper.ChartFinish
import RandomLift.Paper.Old
import RandomLift.Full.EnlargedComparison
import RandomLift.Full.CanonicalReturn

/-!
# Construction of all switching samples

We use the labelled walks both before and after switching. The equality
of their traces identifies the two collars. The estimate on the enlarged
collar is needed only at the original lift.
-/
noncomputable section
set_option maxHeartbeats 3000000
set_option synthInstance.maxSize 1500
set_option maxRecDepth 4000
open Finset Filter RandomLift.Sampling
open scoped Classical
namespace RandomLift.Green
open Local Scale Continuation Exposure

variable {V : Type} [Fintype V] [LinearOrder V] {H : SimpleGraph V}
    [DecidableRel H.Adj] {N : ℕ} {g : Regime N} {m : Physical H}
    {J c γ β δ Cℓ K : ℝ} {S : Finset ℝ} {B : Bands} {a b₀ q : ℕ}

def oldLevel (H : SimpleGraph V) [DecidableRel H.Adj] (b : Residual.UniformBounds)
    (J c : ℝ) :=
  oldSize H b (1/c+2*M₀ (Fintype.card V) J+1) 2 (2*H.maxDegree)

theorem Ready.build (h : Ready g m γ β J c K q) (hd : 3 ≤ H.maxDegree)
    (reg : Regular m S δ J c) (can : Canonical H.maxDegree γ β δ a b₀ S B g)
    (hβ : RegularPoint.decay (Fintype.card V) J ≤ β)
    (hk : oldLevel H reg.donorBounds J c ≤ K) :
    acceptedSamples g m γ β Cℓ a q reg.donorBounds := by
  letI : NeZero N := ⟨by exact_mod_cast (zero_lt_one.trans_le can.pos).ne'⟩
  let R := typicalRadius H.maxDegree N γ
  let r := localRadius H.maxDegree N γ
  let ℓ := collarRadius H.maxDegree g.L Cℓ
  have hR : 12*r ≤ R := by change 12*(R/50) ≤ R; omega
  intro z hz x y k _p _d _i _bad _φ ω hω s _u _hℓ hfit hdec hp hsq hsize hmany enc legal ctrl sep hφ hint hrow
  let p := Core.code x y ℓ k.1
  let d := k.2
  let i := (0 : Fin (donors d g.L+1))
  let F := shellFin p ω
  have ha : g.d.All z := ⟨hz.1,hz.2.1⟩
  have he := g.eps_pos m ha
  have hr : 8 ≤ r := can.rmin
  change 4*ℓ ≤ r at hfit
  have hr' : ℓ+1+2 ≤ r := by omega
  obtain ⟨home,ok,mark,_⟩ := mem_event.mp hω
  have enc' : Core.Enclosed ω r (ℓ+1) (p.traceSet ω) := mark.1.enclosed hR home hr'
  have hf : (F : Set (Site V N)) = collarSet ω (p.traceSet ω) (p.radius+1) :=
    Set.coe_toFinset _
  obtain ⟨hx,hy⟩ := Chart.centers ω x y ℓ k.1
  have hx' : x ∈ p.region ω := Core.sub_collar ω _ _ hx
  have hy' : y ∈ p.region ω := Core.sub_collar ω _ _ hy
  have uniq : Core.UniqueHeads ω (p.region ω) := enc.unique
  letI : DecidableEq (Chart.Outside d.J i) := fun a b => Classical.propDecidable (a=b)
  let P := Chart.chart legal hx' hy' uniq hf sep
  have part : P.Partition := Chart.partition legal hx' hy' uniq hf sep
  have core : Set.range P.core = p.region ω := Chart.core_range legal hx' hy' uniq hf sep
  have inside : P.Interior P.inside (6*r) ℓ :=
    Chart.interior legal hx' hy' uniq hf sep enc hx hy
  obtain ⟨f,hf'⟩ := Chart.enumerate legal hx' hy' uniq hf sep
  have aug : Set.range P.augment = collarSet ω (p.traceSet ω) (ℓ+1) :=
    (P.augment_range f hf').trans hf
  obtain ⟨inv,cmp⟩ :=
    P.canonical_enlarged enc' aug can.rsize home reg can h.size hz ok h.ret hβ
  have hp' : 1 ≤ (Fintype.card (Groups d.J) : ℝ) := by exact_mod_cast hp
  have hg := group_growth can h.size hz h.eps hp' hsq
  have hn : (Fintype.card (Groups d.J ⊕ Chart.Inside p ω) : ℝ) ≤ g.L^a := by
    rw [← Fintype.card_congr f,Fintype.card_coe]
    exact le_trans (le_add_of_nonneg_right (by positivity)) hsize
  have hmany' : g.L^8 ≤ (Fintype.card (Fin (donors d g.L+1)) : ℝ) := by
    rw [Fintype.card_fin]
    exact hmany.trans (Nat.cast_le.mpr (Nat.le_succ _))
  have hρ : residue ω z ≤ g.eps m z := by
    have hsum : residue ω z + discrepancy ω r z ≤ 1*g.eps m z := ok.1.2.2
    linarith only [hsum,show 0 ≤ discrepancy ω r z from max₀_nonneg ..]
  have hq := freeze_ready reg hd h.size.deg can h.size hz hω
  have hu : Core.UniqueHeads ω (Set.range P.core) := core.symm ▸ uniq
  have hin := can.inner hz
  let o : Old P z K (g.eps m z) g.L :=
    P.old part f hf' hin.2.1 hq.B0 (by norm_num : (0 : ℝ) ≤ 2) hin.2.2 hk he (by linarith only [h.large,show 0 ≤ K^10 by positivity])
      hp' hg (shell_growth can h.size hz h.eps hn) hmany' hρ hq.edge hu inv cmp ctrl sep
      hφ (can.phi_upper ha m) hint hrow
  have hmod := draw_modifications d (F:=F) g.hL hsize
  refine h.finish hd reg can hz hβ hdec hω hp' hg hmod inside o ?_
  intro σ τ hτ
  obtain ⟨hgood,_,mk,_⟩ := mem_event.mp hτ
  have internal : Internal ω τ (p.region ω) := legal.internal σ
  have real : Core.Realizes (liftGraph τ) x y r (p.traceSet ω) := by
    rw [← p.trace_eq internal]
    exact mk.1
  exact P.canonical_return hR hgood (by omega : ℓ+2 ≤ r) real core internal
    reg can h.size hz ok h.ret hβ

theorem constructed (hd : 3 ≤ H.maxDegree) (deg : ∀ i, 3 ≤ H.degree i)
    (reg : Regular m S δ J c)
    (hγ : 0 < γ) (hγ' : γ < 1) (hβ : 1/4 ≤ β) (hβ' : β < 1)
    (hdec : RegularPoint.decay (Fintype.card V) J ≤ β)
    (hκ : 2*decayExponent H.maxDegree γ β ≤ 1-γ)
    (hC : 3 / (-Real.logb ((H.maxDegree-1:ℕ):ℝ) β) ≤ Cℓ)
    (ha : 12 ≤ a) (ha' : 2*Cℓ+5 ≤ (a:ℝ)) (ha'' : Cℓ+12 ≤ (a:ℝ)) :
    CollarConstruction m γ β δ Cℓ a b₀ S B := by
  apply collar_of_accepted hd deg reg hγ hγ' hβ hβ' hκ hC ha ha' ha''
  let n := Fintype.card V
  let K := max (max 1 (M₀ n J)) (max (traceSize n J)
    (max (7+Real.sqrt (M₀ n J)) (oldLevel H reg.donorBounds J c)))
  have hK : max (max 1 (M₀ n J)) (max (traceSize n J)
      (max (7+Real.sqrt (M₀ n J)) (oldLevel H reg.donorBounds J c))) ≤ K := le_rfl
  simp only [max_le_iff] at hK
  obtain ⟨⟨h₁,hM⟩,hT,hE,hO⟩ := hK
  intro q
  filter_upwards [ready (γ:=γ) (β:=β) (B:=B) (a:=a) (b₀:=b₀) hd deg reg h₁ hM hT hE q]
    with N h g can
  exact (h can).build hd reg can hdec hO

end RandomLift.Green
