import RandomLift.Paper.OldCost
import RandomLift.Full.PairData
import RandomLift.Full.OriginalShell
import RandomLift.Paper.SlotBounds

/-! Construct the pre-switch controls of an accepted sample from the
enlarged-collar comparison and the empirical donor bounds. -/
noncomputable section
open Matrix Finset RandomLift.Sampling
open scoped Matrix.L2OpNorm Classical
namespace RandomLift.Green
open Local Residual
set_option maxHeartbeats 750000

variable {V α κ ν : Type} [Fintype V] [LinearOrder V] {H : SimpleGraph V}
    [DecidableRel H.Adj] {N : ℕ} {J : PosEdge H → Type}
    [∀ e, Fintype (J e)] [∀ e, DecidableEq (J e)]
    [Fintype α] [DecidableEq α] [Fintype κ] [DecidableEq κ] [Fintype ν] [DecidableEq ν]
    {ω : Lift H N} {z : ℂ} {s : Slots J α N} {r : Groups J → Bool}
    {x y : Site V N} {b : UniformBounds} {R : ℕ}
    {B C Z K e L φ : ℝ}

/-- A uniform deterministic choice of common constant. The real Z
bounds the norm of the spectral argument throughout the region. -/
def oldSize (H : SimpleGraph V) [DecidableRel H.Adj] (b : UniformBounds)
    (B C Z : ℝ) : ℝ :=
  let D := H.maxDegree + (Z + (Fintype.card V * B + H.maxDegree * B))
  max (max (max (max 1 b.idealConstant) (max B C)) (2*D + 2*(b.U/b.d)))
    (max (max (2*D^2*C + 1 + 2*b.pairConstant) (2*B^2*(2*D^2*C+1)))
      (max b.radiusConstant (2*(1+b.meanConstant))))

omit [LinearOrder V] in
theorem oldSize_spec (hB : 0 ≤ B) (hC : 0 ≤ C) (hZ : ‖z‖ ≤ Z)
    (hk : oldSize H b B C Z ≤ K) :
    OldConstants K b.idealConstant B C (Sites.shellRow H z B) (b.U/b.d) b.pairConstant ∧
    b.radiusConstant ≤ K ∧ 1+b.meanConstant ≤ K/2 := by
  let D : ℝ := H.maxDegree + (Z + (Fintype.card V * B + H.maxDegree * B))
  have hd : Sites.shellRow H z B ≤ D := by unfold Sites.shellRow D; gcongr
  have hd' : 0 ≤ Sites.shellRow H z B := by unfold Sites.shellRow; positivity
  simp only [oldSize,max_le_iff] at hk
  obtain ⟨⟨⟨⟨ho,ha⟩,hb,hc⟩,hp⟩,⟨h₁,h₂⟩,h₃,h₄⟩ := hk
  refine ⟨⟨ho,ha,hb,hc,?_,?_,?_⟩,h₃,by linarith⟩
  · apply le_trans _ hp
    gcongr
  · apply le_trans _ h₁
    gcongr
  · apply le_trans _ h₂
    gcongr

def Sites.old [NeZero N] (P : Sites κ ν ω s r x y)
    (p : P.Partition) {F : Finset (V × Fin N)}
    (f : ↥F ≃ Groups J ⊕ κ) (hf : ∀ i, P.f (P.shell (f i)) = i.val)
    (hz : 0 < z.im) (hB : 0 ≤ B) (hC : 0 ≤ C) (hZ : ‖z‖ ≤ Z)
    (hk : oldSize H b B C Z ≤ K) (he : 0 < e) (hl : 1024*K^10 ≤ L)
    (hm : 1 ≤ (Fintype.card (Groups J):ℝ))
    (hg : (Fintype.card (Groups J):ℝ)^3*e ≤ K/L^2)
    (hn : (Fintype.card (Groups J ⊕ κ):ℝ)*e ≤ K/L^2)
    (ha : L^8 ≤ (Fintype.card α:ℝ))
    (hr : residue ω z ≤ e)
    (hq : ∀ i j, ‖Qedge ω z i j‖ ≤ B)
    (hu : Core.UniqueHeads ω (Set.range P.core))
    (hi : IsUnit (frozen P.enlarged (Qedge ω z) z))
    (hc : ∀ u ∈ Set.range P.augment, ∀ v ∈ Set.range P.augment,
      ‖green (adjacency ω) z u v - (frozen P.enlarged (Qedge ω z) z)⁻¹ u v‖ ≤ C*e)
    (hctrl : ∀ i j, H.Adj i j → DonorControl ω z i j (excludedLabels ω R i) b e L)
    (hs : Separated ω R r P.a F (raw P.a (origin ω s r)))
    (hφ : 0 < φ) (hφ' : φ ≤ 4*e/L^5)
    (hint : energy ω z F r P.a φ (raw P.a (origin ω s r)) ≤ 1)
    (hrow : ∀ i, ‖rowValue ω z R r P.a (raw P.a (origin ω s r)) i‖ ≤
      e/L^3 + b.meanConstant * ((1/L)^3*e)) :
    Old P z K e L := by
  obtain ⟨hh,hb,hm'⟩ := oldSize_spec hB hC hZ hk
  have hd : 0 ≤ shellRow H z B := by unfold shellRow; positivity
  have ht : 0 ≤ b.U/b.d := div_nonneg b.hu b.d0.le
  have hr₀ : 0 ≤ residue ω z := max₀_nonneg _ _
  have hv := b.pair_nonneg
  have hL : 2 ≤ L := by linarith only [hl,one_le_pow₀ hh.one (n:=10)]
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := old_cost hh b.ideal_nonneg hB hC hd ht hv he
    hr₀ hr hl hm (Nat.cast_nonneg (Fintype.card (Groups J ⊕ κ))) hg hn hφ.le hφ'
  have had (i j : V) (hij : H.Adj i j) : Qedge ω z i j ≠ 0 :=
    norm_pos_iff.mp (b.hc.trans_le (hctrl i j hij).edgeLower)
  obtain ⟨hcore,hcerr,herr⟩ := P.original_shell hu hz hi hc hB (by positivity) had hq h₁ h₂
  obtain ⟨hpair,hperr⟩ := P.pair_bounds hz hs.good hctrl
  have hdiag (i) : ‖P.oldH z i i - frozenQ ω z r i‖ ≤ K*e := by
    simpa only [if_pos rfl] using (herr i i).trans h₃
  obtain ⟨hcent,hsign⟩ := P.centered_signed hs.good hctrl hdiag hrow hh.one hb hm' he hL ha
  have hcheck : ScalarChecks P z (reverseQ ω z r) b.idealConstant
      (2*(shellRow H z B)^2*(C*e)+residue ω z) (b.pairConstant*e)
      φ (2*shellRow H z B) (b.U/b.d) :=
    ⟨by positivity,ht,by positivity,by positivity,hcore,hpair,pairData hz hctrl r,
      hcerr,hperr,h₅,h₇⟩
  refine ⟨hcheck.separation p hz f hf hφ hint,b.ideal_nonneg,hh.ideal,h₄,h₆,?_,hcent,hsign⟩
  intro i j hij
  simpa only [if_neg hij,sub_zero] using (herr i j).trans h₃

end RandomLift.Green
end

