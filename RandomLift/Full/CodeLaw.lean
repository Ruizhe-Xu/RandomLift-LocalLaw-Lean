import RandomLift.Full.LegalChart
import RandomLift.Full.RawLegal
import RandomLift.Full.StubCount

/-!
# A prescribed collar code with fixed numbers of oriented stubs
-/
noncomputable section
open Finset RandomLift.Sampling
open scoped Classical
namespace RandomLift.Green
set_option synthInstance.maxSize 750

variable {V α C : Type} [Fintype V] [LinearOrder V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {N : ℕ} [NeZero N]
    [Fintype α] [DecidableEq α]

/-- The ordered law for a count stratum only needs the scalar raw-donor
legality tests. The label enumeration and erasure law are consequences. -/
def ofCode {x y : Local.Site V N} {R : ℕ} {z : ℂ} {tol δ : ℝ}
    {bad : Finset (Lift H N)} (hz : 0 < z.im)
    (p : Code H N C) (a : α) (d : StubCount H N)
    (hc : ∀ ω ∈ bad, p.counts ω = d)
    {γ : Type} [Fintype γ]
    (tests : ∀ ω ∈ bad, CollarTests (DonorIndex d.J a) (Fin N) γ)
    (legal : ∀ ω (hω : ω ∈ bad),
      (tests ω hω).D = univ.filter (RawLegal p a d.dir ω))
    (sample : ∀ t : Arrays (legalArrays p a d.dir), ∀ ht : t.1 ∈ bad,
      raw a t.2.val ∈ (tests t.1 ht).A →
      Sample t.1 (legalSlots p a d.dir t) d.dir x y R z tol δ bad) :
    Law bad (fun ω => green (adjacency ω) z x y)
      (fun ω => Local.localEntry ω R x y z (Qedge ω z)) tol δ :=
  legalLaw hz p a d.dir tests (fun ω hω =>
    (legal ω hω).trans (raw_legal_eq p a d.dir ω (p.has_labels (hc ω hω)))) sample

end RandomLift.Green
end
