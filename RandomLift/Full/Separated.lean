import RandomLift.Full.Endpoints
import RandomLift.Full.DonorSlots

/-!
# Geometric separation in the independent collar experiment

The forbidden set at a coordinate can be chosen to contain all other
positions, since the coordinates are independent. This also bounds
collisions between groups with opposite orientations.
-/

noncomputable section
open Finset RandomLift.Sampling RandomLift.Residual
open scoped Classical

namespace RandomLift.Green

variable {V α C : Type} [Fintype V] [LinearOrder V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {N : ℕ}
    {J : PosEdge H → Type} {ω : Lift H N} {R : ℕ} {r : Groups J → Bool} {a : α}
    {F : Finset (V × Fin N)} {u : DonorIndex J a → Fin N}

/-- The first test from G.sample. F is the core and all original exterior roots. -/
structure Separated (ω : Lift H N) (R : ℕ) (r : Groups J → Bool) (a : α)
    (F : Finset (V × Fin N)) (u : DonorIndex J a → Fin N) : Prop where
  good : retained ω R r a u
  outside : ∀ z, endpoint ω r a u z ∉ F
  distinct : Function.Injective (endpoint ω r a u)

/-- The first test implies legality without a separate rejection error. -/
theorem Separated.legal (h : Separated ω R r a F u) {p : Code H N C}
    (hp : p.region ω ⊆ ↑F) : RawLegal p a r ω u := by
  constructor
  · intro i hi
    exact h.outside (i,false) (hp hi)
  · intro i hi
    exact h.outside (i,true) (hp hi)
  · intro e
    let f : J e × {k : α // k ≠ a} → DonorIndex J a × Bool := fun z =>
      ((⟨e,z.1⟩,z.2), r ⟨e,z.1⟩)
    have he (z : J e × {k : α // k ≠ a}) :
        endpoint ω r a u (f z) = (e.1.1,donorSheet ω r u e z) := by
      cases hz : r ⟨e,z.1⟩ <;>
        simp [endpoint,f,donorSheet,positiveSheet,rawSite,rawNeighbor,hz]
    intro x y heq
    have hx : f x = f y := h.distinct (by rw [he,he,heq])
    simpa [f,Prod.ext_iff] using (Prod.mk.inj hx).1

variable [∀ e, Fintype (J e)] [∀ e, DecidableEq (J e)] [Fintype α] [DecidableEq α]

def geometricFailure (ω : Lift H N) (R : ℕ) (r : Groups J → Bool) (a : α)
    (F : Finset (V × Fin N)) :=
  univ.filter (fun u => ¬ Separated ω R r a F u)

theorem avoids_failure :
    u ∉ geometricFailure ω R r a F ↔ Separated ω R r a F u := by
  simp [geometricFailure]

/-- G.draw, finite bound for the actual independent slots. -/
theorem separated_probability [NeZero N] {c : ℝ} (hω : ω ∈ barOmega H N R c)
    (r : Groups J → Bool) (a : α) (F : Finset (V × Fin N)) :
    prob (geometricFailure ω R r a F) ≤
      (Fintype.card (DonorIndex J a) : ℝ) *
      (((N : ℝ)^c + 2 * (F.card + 2 * (Fintype.card (DonorIndex J a) : ℝ))) / N) := by
  let I := DonorIndex J a
  let η := ⌊(N : ℝ)^c⌋₊
  let M := F.card + 2 * Fintype.card I
  let bad := fun i : I => excludedLabels ω R (donorTail r i.1)
  let other := fun i : I => (univ : Finset (I × Bool)).filter fun z => z.1 ≠ i
  let forbid := fun i (x : I → Fin N) => F ∪ (other i).image (endpoint ω r a x)
  have hb (i : I) : (bad i).card ≤ η := Nat.le_floor (excluded_card hω _)
  have hc (i : I) (x : I → Fin N) : (forbid i x).card ≤ M := by
    have h := (card_union_le F ((other i).image (endpoint ω r a x))).trans
      (Nat.add_le_add_left (card_image_le.trans (card_le_univ _)) _)
    simpa [M,I,forbid,Fintype.card_prod,mul_comm] using h
  have hind (i : I) (x : I → Fin N) (b : Fin N) :
      forbid i (Function.update x i b) = forbid i x := by
    unfold forbid
    congr 1
    apply image_congr
    intro z hz
    have he := (mem_filter.mp hz).2
    simp [endpoint,Function.update_of_ne he]
  have hcover (x : I → Fin N) (hx : x ∈ geometricFailure ω R r a F) :
      ∃ i, x i ∈ bad i ∨ rawSite r i.1 (x i) ∈ forbid i x ∨
        rawNeighbor ω r i.1 (x i) ∈ forbid i x := by
    apply Classical.byContradiction; intro h; push_neg at h
    have avoid (z : I × Bool) : endpoint ω r a x z ∉ forbid z.1 x := by
      unfold endpoint
      split
      · exact (h z.1).2.2
      · exact (h z.1).2.1
    apply (mem_filter.mp hx).2
    refine ⟨fun j => (h j).1,fun z hz => avoid z (mem_union_left _ hz),?_⟩
    intro z y he
    by_cases hzy : y.1 = z.1
    · obtain ⟨j,b⟩ := z
      obtain ⟨k,d⟩ := y
      change k = j at hzy
      subst k
      cases b <;> cases d
      · rfl
      · exact False.elim (endpoint_distinct ω r j.1 (x j) he)
      · exact False.elim (endpoint_distinct ω r j.1 (x j) he.symm)
      · rfl
    · exact False.elim (avoid z (mem_union_right _
        (mem_image.mpr ⟨y,mem_filter.mpr ⟨mem_univ _,hzy⟩,he.symm⟩)))
  have hi (i : I) : Function.Injective (rawSite (N := N) r i.1) ∧
      Function.Injective (rawNeighbor ω r i.1) :=
    ⟨endpoint_injective ω r i.1 false,endpoint_injective ω r i.1 true⟩
  refine (draw_failure _ _ _ _ _ hb hi hc hind hcover).trans ?_
  rw [Fintype.card_fin]
  have hh : (η : ℝ) ≤ (N : ℝ)^c := Nat.floor_le (by positivity)
  unfold M I
  push_cast
  exact mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (add_le_add hh le_rfl) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)

end RandomLift.Green

