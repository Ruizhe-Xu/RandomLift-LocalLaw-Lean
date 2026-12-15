import RandomLift.Full.RawLegal

/-! The two positions of an independently drawn donor. -/
noncomputable section
namespace RandomLift.Sampling

variable {V α : Type} [LinearOrder V] {H : SimpleGraph V} {N : ℕ}
    {J : PosEdge H → Type}

def endpoint (ω : Lift H N) (r : Groups J → Bool) (a : α)
    (u : DonorIndex J a → Fin N) (z : DonorIndex J a × Bool) : V × Fin N :=
  if z.2 then rawNeighbor ω r z.1.1 (u z.1) else rawSite r z.1.1 (u z.1)

theorem endpoint_injective (ω : Lift H N) (r : Groups J → Bool) (i : Groups J) (b : Bool) :
    Function.Injective (fun x => if b then rawNeighbor ω r i x else rawSite r i x) := by
  intro x y he
  cases b <;> cases hr : r i <;> simpa [rawNeighbor,rawSite,hr] using he

theorem endpoint_distinct (ω : Lift H N) (r : Groups J → Bool) (i : Groups J) (x : Fin N) :
    rawSite r i x ≠ rawNeighbor ω r i x := by
  cases hr : r i
  · simp [rawSite,rawNeighbor,hr,i.1.2.1.ne]
  · simp [rawSite,rawNeighbor,hr,i.1.2.1.ne.symm]

theorem endpoint_slot (ω : Lift H N) (s : Slots J α N) (r : Groups J → Bool) (a : α)
    (i : Groups J) (k : {k : α // k ≠ a}) (b : Bool) :
    endpoint ω r a (raw a (origin ω s r)) ((i,k),b) =
      if b then target ω s r (i,k.val) else origin ω s r (i,k.val) := by
  simp [endpoint,raw,rawSite_origin,rawNeighbor_target]

end RandomLift.Sampling

