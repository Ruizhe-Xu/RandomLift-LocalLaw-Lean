import RandomLift.Full.SwitchChart
import RandomLift.Full.RawDraw

/-!
# Concrete collar sampling law

A code consists of prescribed base walks and starting sheets. The sample is
drawn from the legal slots for that code. A graph with no legal arrays has
zero sampling mass. This is allowed off the violating event. On that event
the tests for independent donor draws imply a lower bound for the accepted
mass. Erasure, its normalization and completion use the actual slot maps.
-/
noncomputable section
open Finset RandomLift.Sampling
open scoped Classical
namespace RandomLift.Green

private theorem atMostOne {Γ : Type} [Fintype Γ] [DecidableEq Γ]
    {I A : Γ → Type} (D : ∀ a, Finset (I a → A a)) (a : Γ) :
    ∑ x ∈ fiber Sigma.fst a (univ : Finset (Arrays D)), drawWeight D x ≤ 1 := by
  have h := ordered_mass D a univ (Finset.Subset.refl (D a)) (fun t => by simp [t.property])
  rw [← h]
  by_cases hz : (D a).card = 0
  · simp [hz]
  · rw [div_self (by exact_mod_cast hz : ((D a).card : ℝ) ≠ 0)]

variable {V α C : Type} [Fintype V] [LinearOrder V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {N : ℕ} [NeZero N]
    {J : PosEdge H → Type} [∀ e, Fintype (J e)] [∀ e, DecidableEq (J e)]
    [Fintype α] [DecidableEq α]

set_option synthInstance.maxSize 750
local instance (priority := 2200) recordsDecidable (J : PosEdge H → Type) (α : Type) (N : ℕ) :
    DecidableEq ((Groups J → Bool) × (Groups J × α → V × Fin N) × Finset (Lift H N)) :=
  fun a b => Classical.propDecidable (a = b)


set_option maxHeartbeats 350000 in
/-- General law allowing the legal array set to be empty off the
violating event and the raw sample alphabet to differ from the labels. -/
def countedLaw {x y : Local.Site V N} {R : ℕ} {z : ℂ} {tol δ : ℝ}
    {bad : Finset (Lift H N)} (hz : 0 < z.im)
    {I A : Lift H N → Type} [∀ b, Fintype (I b)] [∀ b, DecidableEq (I b)]
    [∀ b, Fintype (A b)] [∀ b, Nonempty (A b)]
    (D E : ∀ a, Finset (I a → A a)) (slots : Arrays D → Slots J α N)
    (rev : Arrays D → Groups J → Bool) (hr : Recovers D slots rev)
    (card : ∀ t u, arrayErase D slots rev t = arrayErase D slots rev u →
      (D t.1).card = (D u.1).card)
    (test : ∀ ω ∈ bad, Draw ((E ω).card / ((D ω).card : ℝ)))
    (sub : ∀ ω ∈ bad, E ω ⊆ D ω)
    (sample : ∀ t : Arrays D, t.1 ∈ bad → t.2.val ∈ E t.1 →
      Sample t.1 (slots t) (rev t) x y R z tol δ bad) :
    Law bad (fun ω => green (adjacency ω) z x y)
      (fun ω => Local.localEntry ω R x y z (Qedge ω z)) tol δ := by
  letI : Fintype ((Groups J → Bool) × (Groups J × α → V × Fin N) × Finset (Lift H N)) :=
    Fintype.ofFinite _
  refine {
    Ω := Arrays D
    Φ := (Groups J → Bool) × (Groups J × α → V × Fin N) × Finset (Lift H N)
    graph := Sigma.fst
    erase := arrayErase D slots rev
    C := valid bad D E
    w := drawWeight D
    nonneg := fun t => by unfold drawWeight; positivity
    normalized := atMostOne D
    invariant := fun t u h => by unfold drawWeight; rw [card t u h]
    accepted := fun _ ht => (mem_valid.mp ht).1
    draw := ?_
    completion := fun t ht _ => completeSample hz D E slots rev hr t
      (sample t (mem_valid.mp ht).1 (mem_valid.mp ht).2)
  }
  intro ω hω
  rw [← ordered_mass D ω _ (sub ω hω) (fun t => by simp [hω])]
  exact test ω hω


/-- G.improve input for a prescribed-walk witness. The acceptance rule
is exactly the one tested on raw donor sheets. There are no hypotheses
about erasure, transport, equal weights or probabilities of graph events. -/
def legalLaw {x y : Local.Site V N} {R : ℕ} {z : ℂ} {tol δ : ℝ}
    {bad : Finset (Lift H N)} (hz : 0 < z.im)
    (p : Code H N C) (a : α) (r : Groups J → Bool)
    {γ : Type} [Fintype γ]
    (tests : ∀ ω ∈ bad, CollarTests (DonorIndex J a) (Fin N) γ)
    (legal : ∀ ω (hω : ω ∈ bad),
      (tests ω hω).D = (legalArrays p a r ω).image (raw a))
    (sample : ∀ t : Arrays (legalArrays p a r), ∀ ht : t.1 ∈ bad,
      raw a t.2.val ∈ (tests t.1 ht).A →
      Sample t.1 (legalSlots p a r t) r x y R z tol δ bad) :
    Law bad (fun ω => green (adjacency ω) z x y)
      (fun ω => Local.localEntry ω R x y z (Qedge ω z)) tol δ := by
  letI : Nonempty (V × Fin N) := ⟨x⟩
  let D := legalArrays p a r
  let E := fun ω => if hω : ω ∈ bad then
      (D ω).filter (fun u => raw a u ∈ (tests ω hω).A) else ∅
  have sub (ω) (hω : ω ∈ bad) : E ω ⊆ D ω := by
    rw [show E ω = _ from dif_pos hω]
    exact filter_subset _ _
  have ha (ω) (hω : ω ∈ bad) (u) (hu : u ∈ D ω) :
      u ∈ E ω ↔ raw a u ∈ (tests ω hω).A := by
    simp [E,hω,hu]
  refine countedLaw (I := fun _ => Groups J × α) (A := fun _ => V × Fin N)
    hz D E (legalSlots p a r) (fun _ => r) (legal_recovers p a r)
    (fun t u he => legalArrays_card_eq t u he) ?_ sub ?_
  · intro ω hω
    exact {
      I := DonorIndex J a
      A := Fin N
      K := γ
      tests := tests ω hω
      law := Sampling.raw_ratio (a := a) (p := p) (r := r) (ω := ω) (E := E ω) (tests ω hω) (legal ω hω) (ha ω hω) (sub ω hω)
    }
  · intro t ht hu
    exact sample t ht ((ha _ ht t.2.val t.2.property).mp hu)

end RandomLift.Green
end
