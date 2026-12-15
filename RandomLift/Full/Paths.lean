import RandomLift.Full.Padding
import RandomLift.Full.Total

/-!
# Construction of comparison kernels on actual two-point patches

The input is the combinatorial one-cycle event and the physical regularity
bounds. The construction is uniform over the two centres and over isolated
vertices in the padded matrix. Both square sums use the same majorant.
-/

noncomputable section
open Finset Matrix SimpleGraph
open scoped Classical
namespace RandomLift.Local

variable {V : Type*} [LinearOrder V] [Fintype V] {H : SimpleGraph V} [DecidableRel H.Adj]
    {N : ℕ} (ω : Lift H N) (r : ℕ) (x y : Site V N) (m : Physical H)
    {z : ℂ} {c L M C β K : ℝ}

def restricted : SimpleGraph (Site V N) where
  Adj i j := i ∈ patch ω r x y ∧ j ∈ patch ω r x y ∧ (liftGraph ω).Adj i j
  symm := fun _ _ h => ⟨h.2.1,h.1,h.2.2.symm⟩
  loopless := fun _ h => h.2.2.ne rfl

omit [Fintype V] in
theorem restricted_adj (i j : Site V N) :
    (restricted ω r x y).Adj i j ↔
      i ∈ patch ω r x y ∧ j ∈ patch ω r x y ∧ (liftGraph ω).Adj i j := Iff.rfl

def combined (i : Site V N) :=
  ((slots ω r x y i).card : ℝ) + (startingLength r)⁻¹

theorem starting_pos : 0 < startingLength r := by unfold startingLength; positivity

theorem combined_nonneg (i : Site V N) : 0 ≤ combined ω r x y i :=
  add_nonneg (Nat.cast_nonneg _) (inv_nonneg.mpr (starting_pos r).le)

def base (hz : 0 < z.im) (reg : Constants m z c L M C β K) :
    BaseFrame m z (restricted ω r x y) (combined ω r x y)
      (forestDiameter r) L (M+L^2) C := by
  intro F inst hF ht hd
  have hsub : F ≤ liftGraph ω := fun _ _ h => (hF h).2.2
  have f := filled_forest m hz hsub ht
  have hdiam (i j : Site V N) : (F.dist i j : ℝ) + 1 ≤ startingLength r :=
    add_le_add (Nat.cast_le.mpr (hd i j)) le_rfl
  have ha : (F.adjMatrix ℂ).IsHermitian := by
    apply Matrix.IsHermitian.ext
    intro i j
    simp only [adjMatrix_apply, F.adj_comm]
    split <;> simp
  let b := fun i => ((slots ω r x y i).card : ℝ)
  let d := fun i => -1 / m.vertex z i.1 - ∑ j ∈ F.neighborFinset i, m.edge z i.1 j.1
  have hb (i : Site V N) : c*b i ≤ (d i).im := by
    refine le_trans ?_ (fill_lower m hz hsub reg.edge i)
    apply mul_le_mul_of_nonneg_left _ reg.cpos.le
    refine (slot_calc ω r x y m (z := z) (restricted_adj ω r x y) i).1.trans ?_
    apply sub_le_sub_left
    rw [← card_neighborFinset_eq_degree,← card_neighborFinset_eq_degree]
    apply Nat.cast_le.mpr
    apply card_le_card
    intro j hj
    exact ((restricted ω r x y).mem_neighborFinset _ _).mpr (hF ((F.mem_neighborFinset _ _).mp hj))
  let p := f.frame reg hdiam (mass := b) (Adj := F.adjMatrix ℂ) (d := d) rfl ha hb
  refine ⟨p.W,p.major,p.symm,p.bounded,?_,p.cuts⟩
  intro i
  simp only [combined,add_mul,Finset.sum_add_distrib, ← Finset.mul_sum]
  apply add_le_add (p.rows i)
  have h : ∑ j, p.W i j ^ 2 ≤ startingLength r * L^2 := f.total reg hd i
  exact (mul_le_mul_of_nonneg_left h (inv_nonneg.mpr (starting_pos r).le)).trans_eq
    (inv_mul_cancel_left₀ (starting_pos r).ne' _)

abbrev ResultFrame (L M C K : ℝ) (z : ℂ) :=
  Tree.Frame (fill m z (restricted ω r x y)) (combined ω r x y)
    (pathBound L K) (edgeMass (edgeBound L K) (edgeMass L (M+L^2) K) K)
    (edgeCut (edgeCut C K) K) (edgeLength (edgeLength (startingLength r)))

theorem frames (hz : 0 < z.im) (reg : Constants m z c L M C β K)
    {R : ℕ} (hr : 3*r+1 ≤ R)
    (hg : ∀ a, AtMostOneCycle ((liftGraph ω).induce (ball (liftGraph ω) a R))) :
    Nonempty (ResultFrame ω r x y m L M C K z) := by
  obtain ⟨hd,hc⟩ := global_pairBall hr hg (restricted_adj ω r x y)
  exact assemble (G := restricted ω r x y) (ω := ω) hz reg (fun _ _ h => h.2.2) (combined_nonneg ω r x y)
    (base ω r x y m hz reg) hd hc

/-- Padding can be arbitrarily large for small z. The extra component is
purely diagonal and never enters a weighted row sum. -/
def padded (W : Site V N → Site V N → ℝ) (z : ℂ) (i j : Site V N) : ℝ :=
  W i j + if i=j ∧ j ∉ patch ω r x y then 1 + ‖(-1 : ℂ)/z‖ else 0

variable {ω r x y m}

omit [Fintype V] in
theorem padded_ge (W : Site V N → Site V N → ℝ) (z : ℂ) (i j : Site V N) :
    W i j ≤ padded ω r x y W z i j := by
  apply le_add_of_nonneg_right
  split <;> positivity

omit [Fintype V] in
theorem padded_eq (W : Site V N → Site V N → ℝ) (z : ℂ) {i j : Site V N}
    (h : i ∈ patch ω r x y ∨ j ∈ patch ω r x y) :
    padded ω r x y W z i j = W i j := by
  have hn : ¬ (i=j ∧ j ∉ patch ω r x y) := fun hs =>
    hs.2 (h.elim (fun hi => hs.1 ▸ hi) id)
  rw [padded,if_neg hn,add_zero]

theorem padded_cut (p : ResultFrame ω r x y m L M C K z) (hc : 0 ≤ C) (hk : 0 ≤ K) :
    Tree.CutEnvelope (padded ω r x y p.W z) (pathCut C K) (pathLength r) := by
  intro i j
  obtain ⟨s,hs,he⟩ := p.cuts i j
  let t := insert i (insert j s)
  let W := padded ω r x y p.W z
  have hw (u v : Site V N) : 0 ≤ W u v :=
    (p.nonneg u v).trans (padded_ge p.W z u v)
  have hC : 1 ≤ pathCut C K := by unfold pathCut edgeCut; linarith
  have hC' : 0 ≤ pathCut C K := zero_le_one.trans hC
  have hc' : (t.card : ℝ) ≤ pathLength r := by
    have ht : t.card ≤ s.card+1+1 :=
      (card_insert_le _ _).trans (Nat.add_le_add_right (card_insert_le _ _) _)
    have ht' := (Nat.cast_le (α := ℝ)).mpr ht
    push_cast at ht'
    unfold pathLength
    linarith only [ht',hs]
  refine ⟨t,hc',?_⟩
  intro u hpos
  change 0 < W i u * W u j at hpos
  by_cases h : (i=u ∧ u ∉ patch ω r x y) ∨ (u=j ∧ j ∉ patch ω r x y)
  · have hu : u ∉ patch ω r x y := h.elim And.right (fun h => h.1.symm ▸ h.2)
    have hmem : u ∈ t := by rcases h with ⟨rfl,_⟩|⟨rfl,_⟩ <;> simp [t]
    have h₁ : 1 ≤ W u u := by
      simp only [W,padded,hu,not_false_eq_true,and_self,if_true]
      linarith [p.nonneg u u, norm_nonneg ((-1:ℂ)/z)]
    refine ⟨u,hmem,?_⟩
    change W i u * W u j ≤ pathCut C K * W i j * W u u ^ 2
    have heq : W i u * W u j = W i j * W u u := by
      rcases h with ⟨rfl,_⟩|⟨rfl,_⟩
      · ring
      · rfl
    rw [heq, mul_assoc]
    exact (le_mul_of_one_le_left (mul_nonneg (hw i j) (hw u u)) hC).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (le_self_pow₀ h₁ (by decide : 2 ≠ 0)) (hw i j)) hC')
  · have h₁ : W i u = p.W i u := by rw [show W = padded ω r x y p.W z from rfl,padded,if_neg (not_or.mp h).1,add_zero]
    have h₂ : W u j = p.W u j := by rw [show W = padded ω r x y p.W z from rfl,padded,if_neg (not_or.mp h).2,add_zero]
    rw [h₁,h₂] at hpos
    obtain ⟨a,ha,hx⟩ := he u hpos
    refine ⟨a,by simp [t,ha],?_⟩
    change W i u * W u j ≤ pathCut C K * W i j * W a u ^ 2
    rw [h₁,h₂]
    refine hx.trans ?_
    have hle : edgeCut (edgeCut C K) K ≤ pathCut C K := le_add_of_nonneg_right zero_le_one
    exact mul_le_mul (mul_le_mul hle (padded_ge _ _ _ _) (p.nonneg _ _) hC')
      (pow_le_pow_left₀ (p.nonneg _ _) (padded_ge _ _ _ _) _) (sq_nonneg _)
      (mul_nonneg hC' (hw _ _))


theorem padded_rows (p : ResultFrame ω r x y m L M C K z) (a : Site V N) :
    ∑ u, ((slots ω r x y u).card : ℝ) * (padded ω r x y p.W z a u)^2 ≤ pathMass L M K / 4 := by
  refine le_trans ?_ ((p.rows a).trans ?_)
  · refine Finset.sum_le_sum fun u _ => ?_
    by_cases hu : u ∈ patch ω r x y
    · rw [padded_eq _ _ (Or.inr hu)]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right
        (inv_nonneg.mpr (starting_pos r).le)) (sq_nonneg _)
    · have hs : slots ω r x y u = ∅ := by simp [slots,hu]
      rw [hs,card_empty,Nat.cast_zero,zero_mul]
      exact mul_nonneg (combined_nonneg ω r x y u) (sq_nonneg _)
  · rw [le_div_iff₀ (by norm_num : (0:ℝ)<4),mul_comm]
    exact le_max_right _ _

theorem padded_total (p : ResultFrame ω r x y m L M C K z) (a : Site V N)
    (ha : a ∈ patch ω r x y) :
    4 * ∑ u, (padded ω r x y p.W z a u)^2 ≤ pathTotal r L M K := by
  have hp := starting_pos r
  have he : (startingLength r)⁻¹ * ∑ u, (padded ω r x y p.W z a u)^2 ≤
      edgeMass (edgeBound L K) (edgeMass L (M+L^2) K) K := by
    rw [Finset.mul_sum]
    refine le_trans (Finset.sum_le_sum fun u _ => ?_) (p.rows a)
    rw [padded_eq _ _ (Or.inl ha)]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (Nat.cast_nonneg _)) (sq_nonneg _)
  rw [inv_mul_le_iff₀ hp] at he
  refine (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 4)).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (le_max_right _ _) hp.le

/-- T.bound, T.moments and T.convolution on the actual induced two-point
patch, from the component one-cycle event and per-type regularity bounds. -/
theorem buildPaths (ω : Lift H N) (r : ℕ) (m : Physical H) {z : ℂ}
    (hz : 0 < z.im) (reg : Constants m z c L M C β K)
    {R : ℕ} (hr : 3*r+1 ≤ R)
    (hg : ∀ a, AtMostOneCycle ((liftGraph ω).induce (ball (liftGraph ω) a R))) :
    ∃ p : PathData ω r m z (pathMass L M K) (pathCut C K) (pathLength r),
      (∀ x y, p.W x y x y ≤ pathBound L K) ∧
      ∀ x y a, a ∈ patch ω r x y → 4 * ∑ u, p.W x y a u ^ 2 ≤ pathTotal r L M K := by
  let f := fun x y => Classical.choice (frames ω r x y m hz reg hr hg)
  let W := fun x y => padded ω r x y (f x y).W z
  have bound (x y i j : Site V N) : ‖(ext ω r x y z (m.edge z))⁻¹ i j‖ ≤ W x y i j := by
    rw [fill_ext ω r x y m (restricted_adj ω r x y) hz]
    split
    · rename_i h
      simp only [W,padded,if_pos h]
      linarith only [(f x y).nonneg i j]
    · exact ((f x y).major i j).trans (padded_ge _ _ _ _)
  have special (x y : Site V N) : W x y x y ≤ pathBound L K := by
    unfold W
    rw [padded_eq _ _ (Or.inl (show x ∈ patch ω r x y from left_mem_pairBall ..))]
    exact (f x y).bounded x y
  let p : PathData ω r m z (pathMass L M K) (pathCut C K) (pathLength r) :=
    ⟨W,bound,fun x => (special x x).trans (le_max_left _ _),
      fun x y => padded_rows (f x y), fun x y => padded_cut (f x y) reg.Cn reg.Kn⟩
  exact ⟨p,special,fun x y => padded_total (f x y)⟩

end RandomLift.Local

