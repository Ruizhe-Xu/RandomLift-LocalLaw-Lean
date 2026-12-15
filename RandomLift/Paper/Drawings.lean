import RandomLift.Paper.Counting
import RandomLift.Full.CodeLaw
import RandomLift.Full.Core
import RandomLift.Full.StubCount
import RandomLift.Full.CollarSize

/-! The collar argument uses tests
and accepted sample data for a *fixed* pair, walk code and stub-count vector.
Codes, cardinalities, orientations, and erasure weights are fixed here. -/
noncomputable section
set_option synthInstance.maxSize 750
open scoped Classical
open Finset Filter
namespace RandomLift.Local
open Sampling Continuation Scale

variable {V : Type} [Fintype V] [LinearOrder V] {H : SimpleGraph V}
    [DecidableRel H.Adj] {N r : ℕ} {g : Regime N} {m : Physical H}
    {J γ β δ : ℝ} {S : Finset ℝ} {B : Bands} {a b₀ : ℕ}

abbrev Mark (H : SimpleGraph V) [DecidableRel H.Adj] (N r : ℕ) :=
  Core.Index H r × StubCount H N

def codeWidth (H : SimpleGraph V) [DecidableRel H.Adj] := Fintype.card (PosEdge H) * 2

def marked (ℓ : ℕ) (x y : Site V N) (k : Mark H N r) (ω : Lift H N) : Prop :=
  let code := Core.code x y ℓ k.1
  Core.Realizes (liftGraph ω) x y r (code.traceSet ω) ∧ code.counts ω = k.2

def markTail (H : SimpleGraph V) [DecidableRel H.Adj] (N q : ℕ) : ℝ :=
  1/(N:ℝ)^(q+6+codeWidth H)

def donors (d : StubCount H N) (L : ℝ) :=
  ⌈max (Fintype.card (Groups d.J) : ℝ) (L^8)⌉₊

/-- Data constructed by the collar argument. One sample
coordinate is distinguished, the other coordinates are the donors. -/
structure Drawing (p : Code H N (Bool × Bool)) (d : StubCount H N) (L : ℝ)
    (x y : Site V N) (r : ℕ) (z : ℂ) (tol δ : ℝ) (bad : Finset (Lift H N)) where
  Index : Type
  [fin : Fintype Index]
  tests : ∀ ω ∈ bad, CollarTests (DonorIndex d.J (0 : Fin (donors d L+1))) (Fin N) Index
  legal : ∀ ω (hω : ω ∈ bad), (tests ω hω).D =
    univ.filter (RawLegal p (0 : Fin (donors d L+1)) d.dir ω)
  sample : ∀ t : Green.Arrays (legalArrays p (0 : Fin (donors d L+1)) d.dir), ∀ ht : t.1 ∈ bad,
    raw 0 t.2.val ∈ (tests t.1 ht).A →
    Green.Sample t.1 (legalSlots p 0 d.dir t) d.dir x y r z tol δ bad

def drawings (g : Regime N) (m : Physical H) (γ Cℓ : ℝ) (q : ℕ) : Prop :=
  let ℓ := collarRadius H.maxDegree g.L Cℓ
  let r := localRadius H.maxDegree N γ
  ∀ z, g.d.Inside z → ∀ x y : Site V N, ∀ k : Mark H N r,
    Nonempty (Drawing (Core.code x y ℓ k.1) k.2 g.L x y r z (g.eps m z / max 8 g.L)
      (markTail H N q)
      (Green.violation (goodSet H N γ) r m g.B (g.eps m) g.L z (marked ℓ) x y k))

theorem mark_size (hd : 3 ≤ H.maxDegree) (hn : 1 ≤ (N:ℝ)) (hγ : 0 < γ) (hγ' : γ < 1) :
    Fintype.card (Mark H N (localRadius H.maxDegree N γ)) ≤ 4*N*(N+1)^(codeWidth H) := by
  unfold Mark
  rw [Fintype.card_prod,card_stubCount]
  exact Nat.mul_le_mul_right _ (Core.polynomial H hd hn hγ.le hγ'.le)

theorem green_ready (hd : 3 ≤ H.maxDegree) (hγ : 0 < γ) (hγ' : γ < 1)
    (can : Canonical H.maxDegree γ β δ a b₀ S B g)
    (hn : 8*(Fintype.card V)^2*2^(codeWidth H) ≤ N)
    {Cℓ : ℝ} {q : ℕ} (s : drawings g m γ Cℓ q) : greenTests g m γ q := by
  have hN : 1 ≤ N := by exact_mod_cast can.pos
  letI : NeZero N := ⟨by omega⟩
  let ℓ := collarRadius H.maxDegree g.L Cℓ
  let r := localRadius H.maxDegree N γ
  intro z hz
  refine ⟨{
    K := Mark H N r
    p := markTail H N q
    witness := marked ℓ
    cover := ?_
    nonneg := by unfold markTail; positivity
    law := ?_
    budget := count_cost hN hn (mark_size hd can.pos hγ hγ') }⟩
  · intro ω _ _ x y _
    have hr : 1 ≤ r := le_trans (by decide : 1 ≤ 8) can.rmin
    obtain ⟨k,hk⟩ := Core.code_exists ω x y ℓ hr
    exact ⟨(k,(Core.code x y ℓ k).counts ω),hk,rfl⟩
  intro x y k
  let e := (s z hz x y k).some
  letI := e.fin
  refine Green.ofCode (g.d.hb.trans_le hz.2.1) (Core.code x y ℓ k.1)
    (0 : Fin (donors k.2 g.L+1)) k.2 ?_ e.tests e.legal e.sample
  intro ω hω
  exact (mem_event.mp hω).2.2.1.2

end RandomLift.Local
