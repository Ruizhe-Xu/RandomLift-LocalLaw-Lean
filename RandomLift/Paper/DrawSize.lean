import RandomLift.Paper.Drawings
import RandomLift.Full.BoundaryHeads
import RandomLift.Full.StubPositive

/-!
# Position counts for a realized witness

The additional layer is exactly the set of distinct original exterior
heads. Using the shell, rather than just the region, in the size bound
pays for all fixed and all sampled positions.
-/

noncomputable section
open Finset RandomLift.Sampling
open scoped Classical
namespace RandomLift.Local

variable {V C : Type} [Fintype V] [LinearOrder V] {H : SimpleGraph V}
  [DecidableRel H.Adj] {N r ℓ a : ℕ} {L : ℝ} {k : Core.Index H r}
  {ω : Lift H N} {d : StubCount H N} {x y : Site V N}

def shellFin (p : Code H N C) (ω : Lift H N) : Finset (Site V N) :=
  (collarSet ω (p.traceSet ω) (p.radius+1)).toFinset

theorem shellFin_sub (p : Code H N C) (ω : Lift H N) : p.region ω ⊆ ↑(shellFin p ω) := by
  rw [shellFin,Set.coe_toFinset]
  exact Core.collar_mono (Nat.le_succ _)

theorem draw_size (hd : 3 ≤ H.maxDegree) (deg : ∀ i, 3 ≤ H.degree i) (hr : 1 ≤ r)
    (h : Core.Enclosed ω r ℓ ((Core.code x y ℓ k).traceSet ω))
    (hc : (Core.code x y ℓ k).counts ω = d)
    (hb : ∀ m μ : ℕ, ((m+μ:ℕ):ℝ) ≤
      (204*((H.maxDegree:ℝ)+1))*r*((H.maxDegree-1:ℕ):ℝ)^(ℓ+1) →
      ((m+2*μ*⌈max (μ:ℝ) (L^8)⌉₊:ℕ):ℝ) ≤ L^a) :
    0 < Fintype.card (Groups d.J) ∧
    ((shellFin (Core.code x y ℓ k) ω).card:ℝ) +
      2 * (Fintype.card (DonorIndex d.J (0 : Fin (donors d L+1))) : ℝ) ≤ L^a ∧
    (Fintype.card (Groups d.J) : ℝ)^2 ≤ L^a ∧ L^8 ≤ (donors d L : ℝ) := by
  let p := Core.code x y ℓ k
  let μ := Fintype.card (Groups d.J)
  let m := (shellFin p ω).card
  have hp : 0 < μ := by
    unfold μ
    rw [← hc]
    exact Core.count_pos _ h deg
  have he : m = (p.region ω).ncard + μ := by
    have hh : (p.region ω).ncard + (outgoing ω (p.region ω)).ncard =
        (collarSet ω (p.traceSet ω) (p.radius+1)).ncard := h.size
    rw [p.card_outgoing,show p.counts ω = d from hc,Set.ncard_eq_toFinset_card'
      (collarSet ω (p.traceSet ω) (p.radius+1))] at hh
    exact hh.symm
  have hm : m ≤ (100*r+2)*((H.maxDegree+1)*(H.maxDegree-1)^(ℓ+1)) := by
    rw [he]
    unfold μ
    rw [← hc]
    exact Core.code_size h hd
  have hs : m + μ ≤ 204*(H.maxDegree+1)*r*(H.maxDegree-1)^(ℓ+1) := by
    calc
      _ ≤ 2*(100*r+2)*((H.maxDegree+1)*(H.maxDegree-1)^(ℓ+1)) := by
        rw [mul_assoc 2]
        omega
      _ ≤ (204*r)*((H.maxDegree+1)*(H.maxDegree-1)^(ℓ+1)) :=
        Nat.mul_le_mul_right _ (by omega)
      _ = _ := by ring
  have hbudget := hb m μ (by exact_mod_cast hs)
  have hu : (μ : ℝ) ≤ donors d L := (le_max_left ..).trans (Nat.le_ceil _)
  have hn : Fintype.card (DonorIndex d.J (0 : Fin (donors d L+1))) = μ * donors d L := by
    unfold DonorIndex
    rw [Fintype.card_prod]
    simp [μ]
  change ((m+2*μ*donors d L : ℕ):ℝ) ≤ L^a at hbudget
  push_cast at hbudget
  refine ⟨hp,?_,?_,(le_max_right ..).trans (Nat.le_ceil _)⟩
  · rw [hn,Nat.cast_mul,← mul_assoc]
    exact hbudget
  · change (μ:ℝ)^2 ≤ L^a
    nlinarith only [hbudget, mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg μ),
      Nat.cast_nonneg (α := ℝ) m,sq_nonneg (μ:ℝ)]

end RandomLift.Local

