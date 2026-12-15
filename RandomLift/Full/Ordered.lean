import RandomLift.Full.Green
import RandomLift.Full.Freeze

/-!
# Construct the collar probability law from ordered legal donor arrays

A sample space contains all legal ordered arrays for every graph, including
graphs outside the violation. Array sizes and legal sets may depend on the
graph. Invariance of the number of legal arrays under erasure is the only
counting identity needed for the change of measure.
-/
noncomputable section
open Finset RandomLift.Sampling
open scoped Classical
namespace RandomLift.Green

section Ordered
variable {Γ : Type} [Fintype Γ] [DecidableEq Γ]
  {I A K : Γ → Type} [∀ a, Fintype (I a)]

abbrev Arrays (D : ∀ a, Finset (I a → A a)) := Σ a, ↥(D a)

def valid (J : Finset Γ) (D E : ∀ a, Finset (I a → A a)) : Finset (Arrays D) := by
  classical
  exact univ.filter fun x => x.1 ∈ J ∧ x.2.val ∈ E x.1

@[simp] theorem mem_valid {J : Finset Γ} {D E : ∀ a, Finset (I a → A a)}
    {x : Arrays D} : x ∈ valid J D E ↔ x.1 ∈ J ∧ x.2.val ∈ E x.1 := by
  classical
  simp [valid]

def drawWeight (D : ∀ a, Finset (I a → A a)) (x : Arrays D) :=
  ((D x.1).card : ℝ)⁻¹

omit [Fintype Γ] [∀ a, Fintype (I a)] in
/-- Count a fibre of ordered arrays by projection. -/
theorem ordered_mass (D : ∀ a, Finset (I a → A a)) (a : Γ)
    (C : Finset (Arrays D)) {S : Finset (I a → A a)}
    (hs : S ⊆ D a)
    (h : ∀ t : ↥(D a), (⟨a,t⟩ : Arrays D) ∈ C ↔ t.val ∈ S) :
    (S.card : ℝ) / (D a).card = ∑ x ∈ fiber Sigma.fst a C, drawWeight D x := by
  have hc : S.card = (fiber Sigma.fst a C).card := by
    apply card_bij (fun y hy => (⟨a, ⟨y,hs hy⟩⟩ : Arrays D))
    · intro y hy
      exact mem_fiber.mpr ⟨(h _).mpr hy, rfl⟩
    · intro y hy z hz he
      exact congrArg Subtype.val (eq_of_heq (Sigma.mk.inj_iff.mp he).2)
    · rintro ⟨b,t⟩ ht
      obtain ⟨hu, hb⟩ := mem_fiber.mp ht
      change b = a at hb
      subst b
      exact ⟨t.val, (h t).mp hu, rfl⟩
  rw [hc, div_eq_mul_inv, ← nsmul_eq_mul, ← sum_const]
  apply sum_congr rfl
  intro x hx
  unfold drawWeight
  rw [(mem_fiber.mp hx).2]

omit [∀ a, Fintype (I a)] in
/-- The law assigns total mass one in every graph, even when the graph
does not belong to the bad event. -/
theorem draw_normalized (D : ∀ a, Finset (I a → A a)) (a : Γ) (hD : (D a).Nonempty) :
    ∑ x ∈ fiber Sigma.fst a (univ : Finset (Arrays D)), drawWeight D x = 1 := by
  have h := ordered_mass D a univ (Finset.Subset.refl (D a)) (fun t => by simp [t.property])
  rw [← h, div_self (by exact_mod_cast (card_pos.mpr hD).ne')]

/-- Construct all the probability fields of Law. No bounds on the size
of J, the accepted mass or conditional return probabilities are inputs.
The completion charts may be provided independently for each legal sample. -/
def orderedLaw [∀ a, DecidableEq (I a)] [∀ a, Fintype (A a)]
    [∀ a, Nonempty (A a)] [∀ a, Fintype (K a)] {Φ : Type} [Fintype Φ] [DecidableEq Φ]
    {J : Finset Γ} {v u : Γ → ℂ} {tol δ : ℝ}
    (D E : ∀ a, Finset (I a → A a)) (erase : Arrays D → Φ)
    (pool : ∀ a, (D a).Nonempty)
    (preserve : ∀ x y, erase x = erase y → (D x.1).card = (D y.1).card)
    (tests : ∀ a ∈ J, CollarTests (I a) (A a) (K a))
    (legal : ∀ a (ha : a ∈ J), (tests a ha).D = D a)
    (accept : ∀ a (ha : a ∈ J), (tests a ha).A = E a)
    (complete : ∀ x : Arrays D, x.1 ∈ J → x.2.val ∈ E x.1 →
      Completion (fiber erase (erase x) univ) (valid J D E)
        (v ∘ Sigma.fst) (u ∘ Sigma.fst) tol δ) :
    Law J v u tol δ := by
  classical
  refine {
    Ω := Arrays D
    Φ := Φ
    graph := Sigma.fst
    erase := erase
    C := valid J D E
    w := drawWeight D
    nonneg := fun x => by unfold drawWeight; positivity
    normalized := fun a => (draw_normalized D a (pool a)).le
    invariant := fun x y hxy => by unfold drawWeight; rw [preserve x y hxy]
    accepted := fun x hx => (mem_valid.mp hx).1
    draw := ?_
    completion := fun x hx _ => complete x (mem_valid.mp hx).1 (mem_valid.mp hx).2
  }
  intro a ha
  refine { I := I a, A := A a, K := K a, tests := tests a ha, law := ?_ }
  have hs := (tests a ha).legal
  rw [legal a ha, accept a ha] at hs ⊢
  exact ordered_mass D a _ hs (fun t => by simp [ha])

end Ordered

section Lift
open Local
variable {V : Type*} [Fintype V] [LinearOrder V] {H : SimpleGraph V}
    [DecidableRel H.Adj] {N : ℕ} [NeZero N] {z : ℂ}
    {I A κ ν Ω : Type} [DecidableEq Ω]
    [Fintype I] [Fintype A] [Fintype κ] [Fintype ν]
    [DecidableEq I] [DecidableEq A] [DecidableEq κ] [DecidableEq ν]

/-- Construct the comparison on the return event. Only the collar
comparison at the frozen weights is used as input. Changes in the weights
are obtained from the number of changed incidences, the Ward identity
and square-mass bounds on the two local models. -/
def frozenCompletion (ω : Lift H N) (graph : Ω → Lift H N)
    (R C : Finset Ω) (e : Perms I A ≃ ↥R) (r : ℕ) (x y : Site V N)
    {tol tol₀ δ M B m K : ℝ}
    (p : Chart I A κ ν
      (fun σ => green (adjacency (graph (e σ))) z x y)
      (fun σ => localEntry (graph (e σ)) r x y z (Qedge ω z))
      (univ.filter fun σ => (e σ : Ω) ∈ C) tol₀ δ)
    (hz : 0 < z.im) (hM : 0 ≤ M) (hB : 0 ≤ B)
    (hω : Residual.EntryBound ω z M) (hq : ∀ i j, ‖Qedge ω z i j‖ ≤ B)
    (data : ∀ s ∈ R, s ∈ C →
      let τ := graph s
      Residual.EntryBound τ z M ∧
      (∀ i, ‖(Qvertex τ z i)⁻¹‖ ≤ B) ∧ editMass (adjacency ω) (adjacency τ) ≤ m ∧
      IsUnit (Local.ext τ r x y z (Qedge τ z)) ∧
      IsUnit (Local.ext τ r x y z (Qedge ω z)) ∧
      Mass τ r x y z (Qedge τ z) K ∧ Mass τ r x y z (Qedge ω z) K)
    (ht : tol₀ + freezeCost N M m B z * K ≤ tol) :
    Completion R C (fun s => green (adjacency (graph s)) z x y)
      (fun s => localEntry (graph s) r x y z (Qedge (graph s) z)) tol δ := by
  refine {
    I := I
    A := A
    K := κ
    E := ν
    perm := e
    chart := { p with
      r := freezeCost N M m B z * K + p.r
      compare := ?_
      errorBudget := ?_ } }
  · intro σ hσ
    obtain ⟨hτ,hv,hm,hp,hu,mp,mu⟩ := data (e σ) (e σ).property (mem_filter.mp hσ).2
    exact return_comparison hz hM hB hω hτ hq hv hm hp hu mp mu (p.compare σ hσ)
  · linarith only [p.errorBudget, ht]

end Lift
end RandomLift.Green
end
