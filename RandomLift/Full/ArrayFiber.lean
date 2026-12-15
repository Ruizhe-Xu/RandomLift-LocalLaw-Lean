import RandomLift.Full.Ordered
import RandomLift.Full.SlotUpdate

/-!
# Completion charts on ordered arrays

Retain the initial endpoints in the prescribed orientations, their order,
and the completion class of the lift. In particular, a reversed group does
not force the positive initial sheets to keep their old order.
-/

noncomputable section
open Finset RandomLift.Sampling
open scoped Classical

namespace RandomLift.Green

variable {V K : Type} [LinearOrder V] [Fintype V] {H : SimpleGraph V} [DecidableRel H.Adj]
  {N : ℕ} {J : PosEdge H → Type} {I A : Lift H N → Type}

def arrayErase (D : ∀ ω, Finset (I ω → A ω)) (slots : Arrays D → Slots J K N)
    (r : Arrays D → Groups J → Bool) (x : Arrays D) :=
  (r x,origin x.1 (slots x) (r x),erased (slots x) x.1)

variable (D : ∀ ω, Finset (I ω → A ω)) (slots : Arrays D → Slots J K N)
    (r : Arrays D → Groups J → Bool)

/-- Recovery of a legal donor array from a restored graph and the retained
data. This condition makes no probabilistic assertion. -/
def Recovers : Prop :=
  ∀ (x : Arrays D) τ, Restores x.1 (slots x) τ →
    ∃! y : Arrays D, y.1 = τ ∧ arrayErase D slots r y = arrayErase D slots r x

private def orientation (v : Groups J → Bool) :
    Perms (Groups J) K ≃ Perms (Groups J) K where
  toFun := fun σ i => if v i then (σ i).symm else σ i
  invFun := fun σ i => if v i then (σ i).symm else σ i
  left_inv := by intro σ; funext i; cases h : v i <;> simp [h]
  right_inv := by intro σ; funext i; cases h : v i <;> simp [h]

private def graphFiber (restore : Recovers D slots r) (x : Arrays D) :
    ↥(fiber (arrayErase D slots r) (arrayErase D slots r x) univ) ≃
      {τ : Lift H N // Restores x.1 (slots x) τ} := by
  have hr (y : ↥(fiber (arrayErase D slots r) (arrayErase D slots r x) univ)) :
      Restores x.1 (slots x) y.val.1 := by
    have he : erased (slots y.val) y.val.1 = erased (slots x) x.1 :=
      congrArg (fun t => t.2.2) (mem_fiber.mp y.property).2
    apply mem_erased.mp
    rw [← he]
    exact mem_erased.mpr (Restores.refl _ _)
  refine Equiv.ofBijective (fun y => ⟨y.val.1,hr y⟩) ⟨?_,?_⟩
  · intro y z he
    have he' : y.val.1 = z.val.1 := congrArg Subtype.val he
    apply Subtype.ext
    exact (restore x _ (hr z)).unique ⟨he',(mem_fiber.mp y.property).2⟩
      ⟨rfl,(mem_fiber.mp z.property).2⟩
  · rintro ⟨τ,hτ⟩
    obtain ⟨y,⟨hy,he⟩,_⟩ := restore x τ hτ
    exact ⟨⟨y,mem_fiber.mpr ⟨mem_univ _,he⟩⟩,Subtype.ext hy⟩

/-- The independent permutation law parameterizes the entire ordered
array fibre. -/
def arrayFiber [Finite K] (restore : Recovers D slots r) (x : Arrays D) :
    Perms (Groups J) K ≃ ↥(fiber (arrayErase D slots r) (arrayErase D slots r x) univ) :=
  (orientation (K := K) (r x)).trans <|
    (Equiv.piCurry (fun e (_ : J e) => Equiv.Perm K)).trans <|
      (completionEquiv x.1 (slots x)).trans (graphFiber D slots r restore x).symm

theorem arrayFiber_apply [Finite K] (restore : Recovers D slots r) (x : Arrays D)
    (σ : Perms (Groups J) K) :
    (arrayFiber D slots r restore x σ).val.1 = orientedSwitch x.1 (slots x) (r x) σ := by
  let g := graphFiber D slots r restore x
  let π := fun e j => if r x ⟨e,j⟩ then (σ ⟨e,j⟩).symm else σ ⟨e,j⟩
  exact congrArg Subtype.val (g.apply_symm_apply (completionEquiv x.1 (slots x) π))

end RandomLift.Green

