import RandomLift.Full.Baseline

/-! The reference weight at the opposite end of an ordered group. -/
noncomputable section
open RandomLift.Sampling
namespace RandomLift.Green
variable {V : Type} [Fintype V] [LinearOrder V] {H : SimpleGraph V}
  [DecidableRel H.Adj] {N : ℕ} {J : PosEdge H → Type}

def reverseQ (ω : Lift H N) (z : ℂ) (r : Groups J → Bool) (i : Groups J) :=
  frozenQ ω z (fun j => !(r j)) i

end RandomLift.Green
end

