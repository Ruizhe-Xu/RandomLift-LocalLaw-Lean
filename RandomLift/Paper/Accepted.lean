import RandomLift.Paper.DrawSize
import RandomLift.Full.DrawBudget
import RandomLift.Full.Imaginary
import RandomLift.Paper.Blueprint

/-!
# Reduction to deterministic estimates for an accepted, labelled array

Both experiments are fixed here. The first uses independent labels,
tested on the given lift. The second permutes complete groups uniformly.
-/
noncomputable section
set_option synthInstance.maxSize 1000
set_option maxHeartbeats 900000
open scoped Classical
open Finset Filter
namespace RandomLift.Local
open Sampling Continuation Scale Exposure

variable {V : Type} [Fintype V] [LinearOrder V] {H : SimpleGraph V}
    [DecidableRel H.Adj] {N : ℕ} {g : Regime N} {m : Physical H}
    {J c γ β δ Cℓ : ℝ} {S : Finset ℝ} {B : Bands} {a b₀ : ℕ}

def Regular.donorBounds (reg : Regular m S δ J c) : Residual.UniformBounds :=
  ⟨2*U₀ (Fintype.card V) J+1,c,by linarith [(const_order (Fintype.card V) reg.one).1,
    reg.one],reg.pos⟩

def acceptedSamples (g : Regime N) (m : Physical H) (γ β Cℓ : ℝ) (a q : ℕ)
    (b : Residual.UniformBounds) : Prop :=
  let R := typicalRadius H.maxDegree N γ
  let ℓ := collarRadius H.maxDegree g.L Cℓ
  let r := localRadius H.maxDegree N γ
  ∀ z, g.d.Inside z → ∀ x y : Site V N, ∀ k : Mark H N r,
    let p := Core.code x y ℓ k.1
    let d := k.2
    let i := (0 : Fin (donors d g.L+1))
    let bad := Green.violation (goodSet H N γ) r m g.B (g.eps m) g.L z (marked ℓ) x y k
    let φ := phi g.L a (height m z) ((N:ℝ)*z.im) (g.eps m z) (g.envelope m z)
    ∀ ω ∈ bad, ∀ s : Slots d.J (Fin (donors d g.L+1)) N,
    let u := raw i (origin ω s d.dir)
    1 ≤ ℓ → 4*ℓ ≤ r → β^ℓ ≤ 1/g.L^3 →
    0 < Fintype.card (Groups d.J) → (Fintype.card (Groups d.J):ℝ)^2 ≤ g.L^a →
    ((shellFin p ω).card:ℝ) + 2 * (Fintype.card (DonorIndex d.J i):ℝ) ≤ g.L^a →
    g.L^8 ≤ (donors d g.L : ℝ) →
    Core.Enclosed ω r ℓ (p.traceSet ω) →
    Legal p i d.dir ω s →
    (∀ j l, H.Adj j l → Residual.DonorControl ω z j l (Residual.excludedLabels ω R j)
      b (g.eps m z) g.L) →
    Green.Separated ω R d.dir i (shellFin p ω) u →
    0 < φ → Green.energy ω z (shellFin p ω) d.dir i φ u ≤ 1 →
    (∀ j, ‖Green.rowValue ω z R d.dir i u j‖ ≤
      g.eps m z/g.L^3 + b.meanConstant * ((1/g.L)^3*g.eps m z)) →
    Nonempty (Green.Sample ω s d.dir x y r z (g.eps m z/max 8 g.L) (markTail H N q) bad)

theorem collar_of_accepted (hd : 3 ≤ H.maxDegree) (deg : ∀ i, 3 ≤ H.degree i)
    (reg : Regular m S δ J c)
    (hγ : 0 < γ) (hγ' : γ < 1) (hβ : 1/4 ≤ β) (hβ' : β < 1)
    (hκ : 2*decayExponent H.maxDegree γ β ≤ 1-γ)
    (hC : 3 / (-Real.logb ((H.maxDegree-1:ℕ):ℝ) β) ≤ Cℓ)
    (ha : 12 ≤ a) (ha' : 2*Cℓ+5 ≤ (a:ℝ)) (ha'' : Cℓ+12 ≤ (a:ℝ))
    (h : ∀ q : ℕ, ∀ᶠ N : ℕ in atTop, ∀ {g : Regime N},
      Canonical H.maxDegree γ β δ a b₀ S B g →
      acceptedSamples g m γ β Cℓ a q reg.donorBounds) :
    CollarConstruction m γ β δ Cℓ a b₀ S B := by
  intro q
  have hh := const_order (Fintype.card V) reg.one
  have hm := zero_le_one.trans (reg.one.trans (hh.1.trans hh.2.1))
  filter_upwards [collar_budget hd hγ hγ' (by linarith : 0 < β) hβ' hC
      (by positivity : 0 ≤ 204*((H.maxDegree:ℝ)+1)) ha ha' ha'',
    reg.eventually (γ:=γ) (β:=β) (a:=a) (b₀:=b₀) (B:=B) hd deg,
    eventually_donor_control hd γ β δ a b₀ S B m reg.donorBounds hm,
    Green.eventually_draw_budget hd hγ hγ' hm a reg.donorBounds,h q]
    with N hbudget hsz hc hb hs g can
  have hn := zero_lt_one.trans_le can.pos
  letI : NeZero N := ⟨by exact_mod_cast hn.ne'⟩
  have sz := hsz can
  rw [← can.log] at hbudget
  obtain ⟨hℓ,hℓ',hdec,_,hcount⟩ := hbudget
  let r := localRadius H.maxDegree N γ
  let R := typicalRadius H.maxDegree N γ
  let ℓ := collarRadius H.maxDegree g.L Cℓ
  have hr : 8 ≤ r := can.rmin
  have ht : 12*r ≤ R := by change 12*(R/50) ≤ R; omega
  have ht' : ℓ+2 ≤ r := by change 4*ℓ ≤ r at hℓ'; omega
  intro z hz x y k
  let p := Core.code x y ℓ k.1
  let d := k.2
  let i := (0 : Fin (donors d g.L+1))
  let bad := Green.violation (goodSet H N γ) r m g.B (g.eps m) g.L z (marked ℓ) x y k
  have enc (ω) (hω : ω ∈ bad) : Core.Enclosed ω r ℓ (p.traceSet ω) :=
    (mem_event.mp hω).2.2.1.1.enclosed ht (mem_event.mp hω).1 ht'
  have haux (ω) (hω : ω ∈ bad) :=
    draw_size hd deg (by omega : 1 ≤ r) (enc ω hω) (mem_event.mp hω).2.2.1.2 hcount
  have ctrl (ω) (hω : ω ∈ bad) : ∀ j l, H.Adj j l →
      Residual.DonorControl ω z j l (Residual.excludedLabels ω R j)
        reg.donorBounds (g.eps m z) g.L := by
    obtain ⟨h₁,ok,_,_⟩ := mem_event.mp hω
    obtain ⟨pa,hub⟩ := reg.comparisons hd deg can ω h₁
    refine hc can (by rwa [can.κeq]) sz z hz ω h₁ pa ?_ ok.1 ok.2.1
    intro u v
    simp only [Regular.donorBounds]
    linarith only [hub z hz u v]
  let P (ω) (hω : ω ∈ bad) := Green.canonicalDraw hb can p d.dir m ω (shellFin p ω)
      (shellFin_sub p ω) (z:=z) ⟨hz.1,hz.2.1⟩ (mem_event.mp hω).1
      (haux ω hω).2.2.2 (haux ω hω).2.1
      (reg.draw_im hd can sz (mem_event.mp hω).1 hz (mem_event.mp hω).2.1.1)
      (ctrl ω hω)
  refine ⟨⟨Groups d.J,fun ω hω => (P ω hω).tests, fun ω hω => (P ω hω).legal,?_⟩⟩
  intro t ht' ha
  obtain ⟨hleg,heq⟩ := legalSlots_spec t
  rw [← heq] at ha
  obtain ⟨h₁,h₂,h₃⟩ := (P t.1 ht').accept ha
  obtain ⟨hp,hsz,hsq,hk⟩ := haux t.1 ht'
  exact (hs can z hz x y k t.1 ht' _ hℓ hℓ' hdec hp hsq hsz hk (enc _ ht')
    hleg (ctrl _ ht') h₁ (P t.1 ht').cutoff h₂ h₃).some

end RandomLift.Local
