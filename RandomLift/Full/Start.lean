import RandomLift.Full.Initial
import RandomLift.Local

/-!
# Large-modulus start of the three tests

Each missing neighbour contributes exactly one diagonal slot. At large
modulus, a maximum principle thus controls even the empirically weighted
matrix directly. The input from the cover is given by geometric embeddings
and exact identifications of entries on tree extensions.
-/
noncomputable section
open Finset SimpleGraph Matrix
open scoped Classical
namespace RandomLift.Local
open WalkSeries
variable {V X : Type*} [LinearOrder V] [Fintype V] {H : SimpleGraph V} [DecidableRel H.Adj]
  {N R r : ℕ} {ω : Lift H N} {z : ℂ} {D c β : ℝ} {m : Physical H}
  {x y : Site V N} {q p : Weight V}

theorem slot_count (ω : Lift H N) (r : ℕ) (x y u : Site V N) :
    (slots ω r x y u).card ≤ H.degree u.1 := by
  rw [← card_neighborFinset_eq_degree]
  apply card_le_card_of_injOn Prod.snd
  · exact fun e he => (H.mem_neighborFinset _ _).mpr (mem_filter.mp he).2.2.1
  · intro a ha b hb he
    exact Prod.ext ((mem_filter.mp ha).2.1.trans (mem_filter.mp hb).2.1.symm) he

theorem extension_row (ω : Lift H N) (r : ℕ) (x y : Site V N)
    (z : ℂ) (q : Weight V) (v : Site V N → ℂ) (u : Site V N) :
    (ext ω r x y z q *ᵥ v) u + z * v u =
      if u ∈ patch ω r x y then
        ∑ j ∈ H.neighborFinset u.1,
          if (j,edgePerm ω u.1 j u.2) ∈ patch ω r x y then v (j,edgePerm ω u.1 j u.2)
          else -q u.1 j * v u
      else 0 := by
  rw [ext, Tree.extension, Matrix.sub_mulVec, Pi.sub_apply, Matrix.mulVec_diagonal,
    add_mul]
  have ha : (cutMatrix ω r x y *ᵥ v) u =
      ∑ j : V, if u ∈ patch ω r x y ∧ H.Adj u.1 j ∧
        (j, edgePerm ω u.1 j u.2) ∈ patch ω r x y then v (j, edgePerm ω u.1 j u.2) else 0 := by
    rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    apply sum_congr rfl
    intro j _
    rw [sum_eq_single (edgePerm ω u.1 j u.2)]
    · simp only [cutMatrix, Matrix.of_apply, adjacency, adjMatrix_apply, liftGraph_adj]
      split_ifs <;> simp_all
    · intro b _ hb
      simp [cutMatrix, adjacency, liftGraph_adj, Ne.symm hb]
    · simp
  rw [ha]
  have hh : (∑ e ∈ slots ω r x y u, Function.uncurry q e) =
      ∑ j : V, if H.Adj u.1 j ∧ u ∈ patch ω r x y ∧
        (j, edgePerm ω u.1 j u.2) ∉ patch ω r x y then q u.1 j else 0 := by
    rw [slots, Finset.sum_filter, Fintype.sum_prod_type, sum_eq_single u.1]
    · simp only [true_and, Function.uncurry_apply_pair]
    · intro i _ hi
      simp [hi]
    · simp
  rw [hh, show ∀ a b c : ℂ, a - (b + c) + b = a - c by intros; ring, sum_mul]
  by_cases hu : u ∈ patch ω r x y
  · rw [if_pos hu, ← sum_sub_distrib, neighborFinset_eq_filter, Finset.sum_filter]
    apply sum_congr rfl
    intro j _
    by_cases hj : H.Adj u.1 j
    · split_ifs <;> simp_all
    · simp [hj]
  · simp [hu]


theorem extension_maximum (h : High H z D)
    (hq : ∀ i j, ‖q i j‖ ≤ 1) {v : Site V N → ℂ} {M : ℝ}
    (hb : ∀ u, ‖(ext ω r x y z q *ᵥ v) u‖ ≤ M) (u : Site V N) :
    ‖v u‖ ≤ 2 * M / ‖z‖ := by
  obtain ⟨a,_,ha⟩ := exists_max_image (univ : Finset (Site V N))
    (fun i => ‖v i‖) ⟨u,mem_univ u⟩
  have he : ‖(ext ω r x y z q *ᵥ v) a + z * v a‖ ≤ D * ‖v a‖ := by
    rw [extension_row]
    split
    · apply (norm_sum_le _ _).trans
      apply le_trans _ (mul_le_mul_of_nonneg_right (h.degree a.1) (norm_nonneg _))
      rw [← card_neighborFinset_eq_degree, ← nsmul_eq_mul, ← sum_const]
      apply sum_le_sum
      intro b _
      split
      · exact ha _ (mem_univ _)
      · rw [norm_mul, norm_neg]
        exact mul_le_of_le_one_left (norm_nonneg _) (hq _ _)
    · rw [norm_zero]
      exact mul_nonneg h.positive.le (norm_nonneg _)
  have h₀ := norm_sub_le ((ext ω r x y z q *ᵥ v) a + z * v a) ((ext ω r x y z q *ᵥ v) a)
  rw [add_sub_cancel_left, norm_mul] at h₀
  apply (ha _ (mem_univ _)).trans
  apply (le_div_iff₀ h.zpos).mpr
  linarith only [h₀, he, hb a, mul_le_mul_of_nonneg_right h.large (norm_nonneg (v a))]

theorem extension_unit (h : High H z D) (hq : ∀ i j, ‖q i j‖ ≤ 1) :
    IsUnit (ext ω r x y z q) := by
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro v w hv
  apply sub_eq_zero.mp
  funext u
  apply norm_le_zero_iff.mp
  simpa only [mul_zero, zero_div] using extension_maximum (ω := ω) (x := x) (y := y)
    (r := r) (v := v-w) (M := 0) h hq (fun i => by simp [Matrix.mulVec_sub,hv]) u

theorem extension_entry (h : High H z D) (hq : ∀ i j, ‖q i j‖ ≤ 1) (a b : Site V N) :
    ‖(ext ω r x y z q)⁻¹ a b‖ ≤ 2 / ‖z‖ := by
  let A := ext ω r x y z q
  have hu : IsUnit A := extension_unit h hq
  have hs (i : Site V N) : ‖(A *ᵥ (A⁻¹ *ᵥ Pi.single b 1)) i‖ ≤ 1 := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hu),
      Matrix.one_mulVec]
    by_cases hi : i = b
    · rw [hi, Pi.single_eq_same, norm_one]
    · rw [Pi.single_eq_of_ne hi,norm_zero]; exact zero_le_one
  simpa only [mul_one, Matrix.mulVec_single_one, Matrix.transpose_apply] using
    extension_maximum h hq hs a


/-- Large-modulus perturbation of the two-centre extension. -/
theorem extension_change (h : High H z D) (hz : 2 ≤ ‖z‖)
    (hq : ∀ i j, ‖q i j‖ ≤ 1) (hp : ∀ i j, ‖p i j‖ ≤ 1)
    {b : ℝ} (hb : 0 ≤ b) (he : ∀ i j, ‖q i j - p i j‖ ≤ b) :
    ‖localEntry ω r x y z q - localEntry ω r x y z p‖ ≤ b := by
  let A := ext ω r x y z q
  let B := ext ω r x y z p
  have ha : IsUnit A := extension_unit h hq
  have hB : IsUnit B := extension_unit h hp
  have hm : A * (A⁻¹ - B⁻¹) = (B - A) * B⁻¹ := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_nonsing_inv _
      ((Matrix.isUnit_iff_isUnit_det _).mp ha), Matrix.mul_nonsing_inv _
      ((Matrix.isUnit_iff_isUnit_det _).mp hB)]
  have hs (u : Site V N) : ‖(A *ᵥ ((A⁻¹ - B⁻¹) *ᵥ Pi.single y 1)) u‖ ≤ b := by
    have hd := Tree.slotVariation (slots ω r x y) (q := Function.uncurry q)
      (p := Function.uncurry p) (fun e => he e.1 e.2) z z u
    rw [sub_self, norm_zero, add_zero] at hd
    rw [Matrix.mulVec_mulVec, hm, Matrix.mulVec_single_one, Matrix.transpose_apply]
    have hr := Tree.extensionDifference (cutMatrix ω r x y) (slots ω r x y)
      (Function.uncurry q) (Function.uncurry p) z z
    change B - A = _ at hr
    rw [hr, Matrix.diagonal_mul, norm_mul, sub_self]
    have hc := (Nat.cast_le.mpr (slot_count ω r x y u)).trans (h.degree u.1)
    apply (mul_le_mul (hd.trans (mul_le_mul_of_nonneg_right hc hb))
      (extension_entry h hp u y) (norm_nonneg _) (mul_nonneg h.positive.le hb)).trans
    rw [← mul_div_assoc, div_le_iff₀ h.zpos]
    linarith only [mul_le_mul_of_nonneg_right h.large hb]
  have hh := extension_maximum h hq hs x
  rw [Matrix.mulVec_single_one, Matrix.transpose_apply, Matrix.sub_apply] at hh
  exact hh.trans ((div_le_iff₀ h.zpos).mpr
    (by linarith only [mul_le_mul_of_nonneg_right hz hb]))

omit [LinearOrder V] in
/-- Changing at most one outgoing coordinate per neighbour. -/
theorem sum_erase_bound [DecidableEq V] (v : V → ℂ) (i : V) {b : ℝ} (hb : 0 ≤ b)
    (hv : ∀ j, ‖v j‖ ≤ b) : ‖∑ j ∈ univ.erase i, v j‖ ≤ Fintype.card V * b := by
  apply (norm_sum_le _ _).trans
  apply (sum_le_sum (fun j _ => hv j)).trans
  rw [sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_univ _)) hb

omit [DecidableRel H.Adj] in
theorem physical_lower (hz : 0 < z.im) (hz' : 0 < ‖z‖)
    (hp : ∀ i j, ‖m.edge z i j‖ ≤ 1) {i j : V} (hij : H.Adj i j) :
    1 / (‖z‖ + Fintype.card V) ≤ ‖m.edge z i j‖ := by
  have h₀ := (m.epos z hz i j hij).trans_le (Complex.im_le_norm _)
  have he := congrArg norm (m.edyson z hz i j hij)
  rw [norm_div, norm_neg, norm_one] at he
  have hh : 1 / ‖m.edge z i j‖ ≤ ‖z‖ + Fintype.card V := by
    rw [he]
    apply (norm_add_le _ _).trans
    simpa only [mul_one, outgoingExcept] using add_le_add_left
      (sum_erase_bound _ i zero_le_one (hp j)) ‖z‖
  rw [div_le_iff₀ h₀] at hh
  rw [div_le_iff₀ (by positivity), mul_comm]
  exact hh

theorem residual_control (ω : Lift H N) (hz : 0 < z.im)
    {δ b : ℝ} (hδ : 0 < δ) (hb : 0 ≤ b) (hsmall : b ≤ δ / 2)
    (hm : ∀ i j, H.Adj i j → δ ≤ ‖m.edge z i j‖)
    (hq : ∀ i j, ‖Qedge ω z i j - m.edge z i j‖ ≤ b) :
    (∀ i j, H.Adj i j → Qedge ω z i j ≠ 0) ∧
    residue ω z ≤ b / ((δ / 2) * δ) + Fintype.card V * b := by
  have hs (i j) (hij : H.Adj i j) : δ/2 ≤ ‖Qedge ω z i j‖ := by
    have h := norm_sub_norm_le (m.edge z i j) (Qedge ω z i j)
    rw [norm_sub_rev] at h
    linarith only [hq i j, hsmall, h, hm i j hij]
  have hn (i j) (hij : H.Adj i j) : Qedge ω z i j ≠ 0 :=
    norm_pos_iff.mp ((half_pos hδ).trans_le (hs i j hij))
  refine ⟨hn, max₀_le (by positivity) ?_⟩
  rintro ⟨i,j⟩ -
  split
  · next hij =>
      have hmn := norm_pos_iff.mp (hδ.trans_le (hm i j hij))
      have he : Algebra.residual (m.edge z i j) z (outgoingExcept (m.edge z) i j) = 0 := by
        rw [Algebra.residual, m.edyson z hz i j hij, add_sub_cancel_left, sub_self]
      rw [Residual.edgeR, ← sub_zero (Algebra.residual _ _ _), ← he,
        Algebra.residual_diff (hn i j hij) hmn]
      apply (norm_sub_le _ _).trans
      rw [norm_div, norm_mul, outgoingExcept, outgoingExcept, ← sum_sub_distrib]
      refine add_le_add ?_ (sum_erase_bound _ i hb (hq j))
      exact (div_le_div_of_nonneg_right (hq i j) (by positivity)).trans
        (div_le_div_of_nonneg_left hb (by positivity)
          (mul_le_mul (hs i j hij) (hm i j hij) hδ.le (norm_nonneg _)))
  · positivity

/-- T.cover data for C.startQ. A single ambient type can be used for
all countable locally finite covers by adding unused isolated vertices. -/
def CoverData (X : Type*) [DecidableEq X] (ω : Lift H N) (R : ℕ)
    (m : Physical H) (z : ℂ) (D : ℝ) : Prop :=
  ∀ i j, H.Adj i j → ∃ (T : SimpleGraph X) (_ : LocallyFinite T) (o t : X),
    High T z D ∧ T.Adj o t ∧ kernel T z o o = m.vertex z i ∧
    kernel T z o t = -m.vertex z i * m.edge z i j ∧
    ∀ a : Fin N, ((liftGraph ω).induce (ball (liftGraph ω) (i,a) R)).IsAcyclic →
      CopiesBall (liftGraph ω) T (i,a) (j,edgePerm ω i j a) o t R

/-- Exact realization on the tree extension, before any comparison with
the full Green function. -/
def CompletionData (X : Type*) [DecidableEq X] (ω : Lift H N) (r : ℕ)
    (m : Physical H) (z : ℂ) (D : ℝ) : Prop :=
  ∀ x y, ∃ (T : SimpleGraph X) (_ : LocallyFinite T)
    (e : (liftGraph ω).induce (patch ω r x y) ↪g T) (u v : patch ω r x y),
      High T z D ∧ u.val = x ∧ v.val = y ∧ pairBall T (e u) (e v) r ⊆ Set.range e ∧
      kernel T z (e u) (e v) = localGreen ω r x y m z

variable [DecidableEq X]

theorem CompletionData.bound (h : CompletionData X ω r m z D) (hH : High H z D)
    (x y : Site V N) :
    ‖green (adjacency ω) z x y - localGreen ω r x y m z‖ ≤
      4 * D^2 * (1/4:ℝ)^r / ‖z‖^3 := by
  obtain ⟨T,ht,e,u,v,hT,hu,hv,he,hk⟩ := h x y
  let f : (liftGraph ω).induce (patch ω r x y) ↪g liftGraph ω :=
    SimpleGraph.Embedding.induce _
  have hf : pairBall (liftGraph ω) (f u) (f v) r ⊆ Set.range f := by
    change pairBall (liftGraph ω) u.val v.val r ⊆ _
    rw [hu,hv]
    exact fun a ha => ⟨⟨a,ha⟩,rfl⟩
  have hh := compare_extensions (Initial.high_lift ω hH) hT f e u v hf he
  rw [show f u = x from hu, show f v = y from hv, hk] at hh
  rw [adjacency, green_eq_kernel (Initial.high_lift ω hH)]
  exact hh

/-- The finite error for one directed edge after averaging. -/
def edgeError (D : ℝ) (z : ℂ) (β : ℝ) (r : ℕ) := 80 * D^2 * β^r / ‖z‖^2

variable [NeZero N]

theorem CoverData.bound (h : CoverData X ω R m z D) (hH : High H z D)
    (hω : ω ∈ barOmega H N R c) (hr : r + 1 ≤ R)
    (hβ : (1/4:ℝ)^r ≤ β^r) (hc : (N:ℝ)^c ≤ (N:ℝ) * β^r) (i j : V) :
    ‖Qedge ω z i j - m.edge z i j‖ ≤ edgeError D z β r := by
  by_cases hij : H.Adj i j
  · obtain ⟨T,ht,o,t,hT,hot,hm,he,hcopy⟩ := h i j hij
    exact (Initial.startQ hω hH hT hij hot hr hβ hc hm he hcopy).2
  · rw [m.off z i j hij, Qedge_of_nonedge ω z hij, sub_zero, norm_zero]
    have hh : 0 ≤ β^r := (by positivity : 0 ≤ (1/4:ℝ)^r).trans hβ
    unfold edgeError
    positivity

omit [LinearOrder V] [Fintype V] [DecidableRel H.Adj] [NeZero N] in
theorem offdiag_kernel {T : SimpleGraph X} [LocallyFinite T] (h : High T z D)
    {o t : X} (hot : T.Adj o t) : ‖kernel T z o t‖ ≤ 2 / ‖z‖^2 := by
  have hc (n : ℕ) (x : X) : ‖count T (n+1) x t‖ ≤ D^n := by
    induction n generalizing x with
    | zero => rw [count_one]; split <;> simp
    | succ n ih =>
      rw [count_succ]
      apply (norm_sum_le _ _).trans
      apply (sum_le_sum (fun u _ => ih u)).trans
      rw [sum_const, nsmul_eq_mul, card_neighborFinset_eq_degree, pow_succ']
      exact mul_le_mul_of_nonneg_right (h.degree x) (pow_nonneg h.positive.le _)
  have ht (n : ℕ) : ‖term T z o t (n+1)‖ ≤ (1/2:ℝ)^n * (1/‖z‖^2) := by
    rw [term, norm_div, norm_neg, norm_pow, Nat.add_assoc, pow_add, ← div_div]
    apply (div_le_div_of_nonneg_right
      (div_le_div_of_nonneg_right (hc n o) (by positivity)) (by positivity)).trans
    rw [← div_pow, ← mul_div_assoc, mul_one]
    exact div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (div_pos h.positive h.zpos).le h.ratio n) (sq_nonneg _)
  have hs := ((summable_nat_add_iff 1).mpr (summable_term h o t)).norm
  have hg := summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  rw [kernel, (summable_term h o t).tsum_eq_zero_add,
    show term T z o t 0 = 0 by simp [term, count_zero, hot.ne], zero_add]
  apply (norm_tsum_le_tsum_norm hs).trans
  apply (hs.tsum_le_tsum ht (hg.mul_right _)).trans
  rw [tsum_mul_right, tsum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)]
  exact le_of_eq (by ring)

omit [NeZero N] in
theorem CoverData.edge_small (h : CoverData X ω R m z D) (hD : 3 ≤ D) (i j : V) :
    ‖m.edge z i j‖ ≤ 2/3 := by
  by_cases hij : H.Adj i j
  · obtain ⟨T,ht,o,t,hT,hot,hm,he,_⟩ := h i j hij
    have hz := hT.zpos
    have hv : 1 / (2 * ‖z‖) ≤ ‖m.vertex z i‖ := by
      rw [← hm]
      exact modulus_lower (diagonal_bound hT o)
    apply le_of_mul_le_mul_left _ (show 0 < 1 / (2 * ‖z‖) by positivity)
    apply (mul_le_mul_of_nonneg_right hv (norm_nonneg _)).trans
    rw [← norm_neg (m.vertex z i), ← norm_mul, ← he]
    apply (offdiag_kernel hT hot).trans
    rw [div_mul_div_comm,one_mul]
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    nlinarith [hT.large]
  · rw [m.off z i j hij, norm_zero]
    norm_num

/-- Only scalar comparisons appear here. They are independent of the sample. -/
structure StartSize (n : ℕ) (D β : ℝ) (r : ℕ) (z : ℂ) (L ε : ℝ) : Prop where
  small : edgeError D z β r ≤ (1 / (‖z‖ + n)) / 2
  residual : edgeError D z β r / (((1 / (‖z‖ + n)) / 2) * (1 / (‖z‖ + n))) +
    n * edgeError D z β r ≤ (1/L)^3 * ε / 2
  localBound : 4 * D^2 * (1/4:ℝ)^r / ‖z‖^3 + edgeError D z β r ≤ ε / 8

omit [LinearOrder V] [Fintype V] [DecidableRel H.Adj] [DecidableEq X] [NeZero N] in
/-- Modulus-independent conditions for all three initial budgets. The first
bound uses the tree tail. The other two only require absorption of fixed
constants by powers of L. -/
theorem StartSize.of_scale {n a : ℕ} {L ε : ℝ}
    (hz : 1 ≤ ‖z‖) (hβ : (1/4:ℝ)^r ≤ β^r) (hL : 0 < L)
    (he : L^(3*a) * β^r ≤ ε)
    (hs : 2 * (1+n) * (80 * D^2) * β^r ≤ (1:ℝ))
    (hres : 2 * L^3 * (2*(1+n:ℝ)^2 + n) * (80*D^2) ≤ L^(3*a))
    (hloc : 16 * (80*D^2) ≤ L^(3*a)) :
    StartSize n D β r z L ε := by
  let A := 80 * D^2
  let b := edgeError D z β r
  have hz₀ : 0 < ‖z‖ := by linarith
  have ht : 0 ≤ β^r := (by positivity : 0 ≤ (1/4:ℝ)^r).trans hβ
  have hb : 0 ≤ b := by unfold b edgeError; positivity
  have hA : 0 ≤ A := by unfold A; positivity
  have hsq : b * ‖z‖^2 = A * β^r := div_mul_cancel₀ _ (by positivity)
  have hu : b ≤ A * β^r := by
    rw [← hsq]
    exact le_mul_of_one_le_right hb (one_le_pow₀ hz)
  have hn : ‖z‖ + n ≤ (1+n:ℝ) * ‖z‖ := by
    linarith [mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg (α := ℝ) n)]
  constructor
  · change b ≤ _
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2), le_div_iff₀ (by positivity)]
    calc
      _ ≤ b * 2 * ((1+n:ℝ) * ‖z‖^2) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact hn.trans (mul_le_mul_of_nonneg_left (by nlinarith) (by positivity))
      _ = 2 * (1+n:ℝ) * A * β^r := by
        rw [mul_assoc (2 * (1+n:ℝ)), ← hsq]
        ring
      _ ≤ _ := hs
  · have hd : b * (‖z‖ + n)^2 ≤ (1+n:ℝ)^2 * (A * β^r) := by
      rw [← hsq]
      apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hn 2) hb).trans
      exact le_of_eq (by ring)
    have hi : b / (((1 / (‖z‖ + n)) / 2) * (1 / (‖z‖ + n))) =
        2 * (b * (‖z‖ + n)^2) := by simp only [div_eq_mul_inv,mul_inv,inv_inv]; ring
    change b / _ + n * b ≤ _
    rw [hi]
    calc
      _ ≤ (2*(1+n:ℝ)^2 + n) * A * β^r := by
        linarith only [hd, mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α := ℝ) n)]
      _ ≤ _ := by
        rw [div_pow, one_pow, div_mul_eq_mul_div, one_mul, le_div_iff₀ (by norm_num : (0:ℝ) < 2),
          le_div_iff₀ (by positivity)]
        unfold A
        linarith only [he, mul_le_mul_of_nonneg_right hres ht]
  · have hp : 4 * D^2 * (1/4:ℝ)^r / ‖z‖^3 ≤ A * β^r := by
      apply (div_le_self (by positivity) (one_le_pow₀ hz)).trans
      apply mul_le_mul _ hβ (by positivity) hA
      unfold A
      nlinarith [sq_nonneg D]
    change _ + b ≤ _
    unfold A at hp hu
    linarith only [hu,hp,he,mul_le_mul_of_nonneg_right hloc ht]

/-- C.start for the actual three finite tests. The numerical tolerances
are separate from the two exact geometric realizations. -/
theorem start {Y : Type*} [DecidableEq Y] {B : Scale.Bands} {ε : ℂ → ℝ} {L : ℝ}
    (hz : 0 < z.im) (hD : 3 ≤ D) (hH : High H z D)
    (hω : ω ∈ barOmega H N R c) (hr : r + 1 ≤ R)
    (hβ : (1/4:ℝ)^r ≤ β^r) (hc : (N:ℝ)^c ≤ (N:ℝ) * β^r)
    (hcover : CoverData X ω R m z D) (hext : CompletionData Y ω r m z D)
    (hsize : StartSize (Fintype.card V) D β r z L (ε z)) :
    (tests ω r m B ε).Tight L z := by
  have hz₀ := hH.zpos
  have hz' : 6 ≤ ‖z‖ := by linarith [hH.large]
  have hb : 0 ≤ edgeError D z β r := by
    have hh : 0 ≤ β^r := (by positivity : 0 ≤ (1/4:ℝ)^r).trans hβ
    unfold edgeError
    positivity
  have hm (i j) : ‖m.edge z i j‖ ≤ 1 :=
    (hcover.edge_small hD i j).trans (by norm_num)
  have he := hcover.bound hH hω hr hβ hc
  have hq (i j) : ‖Qedge ω z i j‖ ≤ 1 := by
    have hs : 1 / (‖z‖ + Fintype.card V) ≤ 1/2 :=
      (div_le_iff₀ (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card V)])
    linarith only [norm_sub_norm_le (Qedge ω z i j) (m.edge z i j), he i j,
      hsize.small, hs, hcover.edge_small hD i j]
  have hd := residual_control ω hz (by positivity) hb hsize.small
    (fun _ _ => physical_lower hz hz₀ hm) he
  have ht : 0 ≤ 4 * D^2 * (1/4:ℝ)^r / ‖z‖^3 := by positivity
  refine ⟨⟨hd.1, fun _ _ => extension_unit hH hq⟩, ?_, hd.2.trans hsize.residual, ?_⟩
  · change directed ω m z ≤ Scale.star B z (ε z) / 8
    refine (gap_le hb he).trans ?_
    linarith only [ht, hsize.localBound, Scale.star_lower B z (ε z)]
  · apply le_trans _ hsize.localBound
    apply max₀_le (add_nonneg ht hb)
    rintro ⟨x,y⟩ -
    apply (norm_sub_le_norm_sub_add_norm_sub _ (localGreen ω r x y m z) _).trans
    refine add_le_add (hext.bound hH x y) ?_
    rw [norm_sub_rev]
    exact extension_change hH (by linarith) hq hm hb he

end RandomLift.Local
end
