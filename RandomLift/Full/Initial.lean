import RandomLift.Empirical
import RandomLift.Walk

/-!
# Averaging at large modulus

Use the embedding of a good rooted ball in the cover as a geometric
hypothesis. No pointwise or averaged error bound is assumed. On an
exceptional sheet only the terms of degrees zero and one are matched.
-/

noncomputable section
open Finset SimpleGraph Matrix
namespace RandomLift.WalkSeries
variable {X Y : Type*} {G : SimpleGraph X} {T : SimpleGraph Y}
  {z : ℂ} {D : ℝ} {R r : ℕ}

/-- An induced rooted ball with a marked vertex, as it occurs on a cover. -/
def CopiesBall (G : SimpleGraph X) (T : SimpleGraph Y) (x y : X) (o t : Y) (R : ℕ) : Prop :=
  ∃ (e : G.induce (ball G x R) ↪g T) (u v : ball G x R),
    u.val = x ∧ v.val = y ∧ e u = o ∧ e v = t ∧ ball T o R ⊆ Set.range e

variable {x y : X} {o t : Y}

theorem CopiesBall.diag (h : CopiesBall G T x y o t R) : CopiesBall G T x x o o R := by
  obtain ⟨e,u,_,hu,_,he,_,hr⟩ := h
  exact ⟨e,u,u,hu,hu,he,he,hr⟩

theorem pair_subset (hxy : x = y ∨ G.Adj x y) (hr : r+1 ≤ R) :
    pairBall G x y r ⊆ ball G x R := by
  have h : y ∈ ball G x 1 := by
    rcases hxy with rfl | h
    · exact center_mem_ball ..
    · exact mem_ball_iff_walk.mpr ⟨.cons h .nil, le_rfl⟩
  rintro v (hv | hv)
  · exact ball_mono G x (by omega : r ≤ R) hv
  · exact ball_mono G x (by omega : 1 + r ≤ R) (ball_trans h hv)

def baseError (D : ℝ) (z : ℂ) := 4 * D^2 / ‖z‖^3

theorem baseError_nonneg : 0 ≤ baseError D z := by unfold baseError; positivity

variable [DecidableEq X] [LocallyFinite G] [DecidableEq Y] [LocallyFinite T]

theorem count_one (G : SimpleGraph X) [LocallyFinite G] (x y : X) [Decidable (G.Adj x y)] :
    count G 1 x y = if G.Adj x y then 1 else 0 := by
  rw [count_succ G 0]
  simp [count_zero, mem_neighborFinset]

/-- Fallback estimate for a single exceptional centre. -/
theorem compare_coarse (hG : High G z D) (hT : High T z D)
    (heq : x = y ↔ o = t) (hadj : G.Adj x y ↔ T.Adj o t) :
    ‖kernel G z x y - kernel T z o t‖ ≤ baseError D z := by
  classical
  have hc : ∀ n < 2, count G n x y = count T n o t := by
    intro n hn
    interval_cases n
    · simp only [count_zero, heq]
    · simp only [count_one, hadj]
  apply (compare hG hT 2 hc).trans
  exact le_of_eq (by unfold baseError; ring)

/-- The first two terms of a diagonal inverse are fixed by looplessness. -/
theorem diagonal_bound (hG : High G z D) (x : X) :
    ‖kernel G z x x - (-1 / z)‖ ≤ 1 / (2 * ‖z‖) := by
  classical
  rw [kernel, ← (summable_term hG x x).sum_add_tsum_nat_add 2]
  have hs : ∑ n ∈ range 2, term G z x x n = -1 / z := by
    simp [sum_range_succ, term, count_zero, count_one]
  rw [hs, add_sub_cancel_left]
  apply (tail_bound hG x x 2).trans
  have hh := pow_le_pow_left₀ (div_pos hG.positive hG.zpos).le hG.ratio 2
  apply (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hh hG.zpos.le)
    (by norm_num : (0:ℝ) ≤ 2)).trans
  exact le_of_eq (by ring)


theorem compare_good [Finite X] (hG : High G z D) (hT : High T z D)
    (hxy : x = y ∨ G.Adj x y) (hot : o = t ∨ T.Adj o t)
    (hr : r+1 ≤ R) (h : CopiesBall G T x y o t R) :
    ‖kernel G z x y - kernel T z o t‖ ≤ baseError D z * (1/4 : ℝ)^r := by
  classical
  letI := Fintype.ofFinite (ball G x R)
  obtain ⟨e,u,v,hu,hv,hu',hv',he⟩ := h
  let f : G.induce (ball G x R) ↪g G := SimpleGraph.Embedding.induce _
  have hf : pairBall G (f u) (f v) r ⊆ Set.range f := by
    change pairBall G u.val v.val r ⊆ _
    rw [hu,hv]
    intro a ha
    exact ⟨⟨a,pair_subset hxy hr ha⟩,rfl⟩
  have ht : pairBall T (e u) (e v) r ⊆ Set.range e := by
    rw [hu',hv']
    exact (pair_subset hot hr).trans he
  have hh := compare_extensions hG hT f e u v hf ht
  rw [show f u = x from hu, show f v = y from hv, hu', hv'] at hh
  exact hh.trans_eq (by unfold baseError; ring)

theorem modulus_lower {w : ℂ} (hw : ‖w - (-1 / z)‖ ≤ 1 / (2 * ‖z‖)) :
    1 / (2 * ‖z‖) ≤ ‖w‖ := by
  have hi := norm_sub_le w (w - (-1 / z))
  rw [sub_sub_cancel, norm_div, norm_neg, norm_one] at hi
  have he : 1 / ‖z‖ = 2 * (1 / (2 * ‖z‖)) := by ring
  linarith

end RandomLift.WalkSeries

namespace RandomLift.Initial
open WalkSeries
variable {V X : Type*} [LinearOrder V] [Fintype V] {H : SimpleGraph V} [DecidableRel H.Adj]
   {N R r : ℕ} {ω : Lift H N} {z : ℂ} {D c : ℝ} {i j : V}

theorem high_lift (ω : Lift H N) (h : High H z D) : High (liftGraph ω) z D := by
  refine ⟨h.positive, ?_, h.large⟩
  rintro ⟨i,a⟩
  apply le_trans _ (h.degree i)
  apply Nat.cast_le.mpr
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  apply card_le_card_of_injOn Prod.fst
  · intro y hy
    exact (H.mem_neighborFinset i _).mpr (((liftGraph ω).mem_neighborFinset _ _).mp hy).1
  · rintro ⟨j,b⟩ hb ⟨k,d⟩ hd h
    change j = k at h
    subst k
    have h₁ : edgePerm ω i j a = b := (((liftGraph ω).mem_neighborFinset _ _).mp hb).2
    have h₂ : edgePerm ω i j a = d := (((liftGraph ω).mem_neighborFinset _ _).mp hd).2
    rw [← h₁, ← h₂]

def badSheets (ω : Lift H N) (i : V) (R : ℕ) : Finset (Fin N) :=
  univ.filter fun a => (i,a) ∈ badCenters (liftGraph ω) R

theorem badSheets_le (hω : ω ∈ barOmega H N R c) (i : V) :
    ((badSheets ω i R).card : ℝ) ≤ (N : ℝ) ^ c := by
  apply le_trans _ (card_badCenters_le hω)
  apply Nat.cast_le.mpr
  apply card_le_card_of_injOn (fun a => (i,a))
  · exact fun _ ha => (mem_filter.mp ha).2
  · exact fun _ _ _ _ h => congrArg Prod.snd h


variable [NeZero N]

theorem average_sub_le (f : Fin N → ℂ) (m : ℂ) :
    ‖(∑ a, f a) / (N : ℂ) - m‖ ≤ (∑ a, ‖f a - m‖) / (N : ℝ) := by
  have hn : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have h : (∑ a, f a) / (N : ℂ) - m = (∑ a, (f a - m)) / (N : ℂ) := by
    rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  rw [h, norm_div, Complex.norm_natCast]
  exact div_le_div_of_nonneg_right (norm_sum_le _ _) (by positivity)

theorem average_error {t B : ℝ} (f : Fin N → ℂ) (m : ℂ) (s : Finset (Fin N))
    (hb : 0 ≤ B) (ht : 0 ≤ t) (hs : (s.card : ℝ) ≤ N * t)
    (hc : ∀ a, ‖f a - m‖ ≤ B) (hg : ∀ a ∉ s, ‖f a - m‖ ≤ B * t) :
    ‖(∑ a, f a) / (N : ℂ) - m‖ ≤ 2 * B * t := by
  have hn : 0 < (N : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  apply (average_sub_le _ _).trans
  apply (div_le_iff₀ hn).mpr
  have ha (a : Fin N) : ‖f a - m‖ ≤ B * t + if a ∈ s then B else 0 := by
    split
    · exact (hc a).trans (le_add_of_nonneg_left (mul_nonneg hb ht))
    · next h => simpa using hg a h
  apply (sum_le_sum (fun a _ => ha a)).trans
  rw [sum_add_distrib, ← sum_filter, filter_mem_eq_inter, univ_inter,
    sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, card_univ, Fintype.card_fin]
  linarith only [mul_le_mul_of_nonneg_right hs hb]

theorem vertex_lower (ω : Lift H N) (h : High H z D) (i : V) :
    1 / (2 * ‖z‖) ≤ ‖Qvertex ω z i‖ := by
  apply modulus_lower
  apply (average_sub_le _ _).trans
  have hn : 0 < (N : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  apply (div_le_iff₀ hn).mpr
  have hb (a : Fin N) :
      ‖green (adjacency ω) z (i,a) (i,a) - (-1 / z)‖ ≤ 1 / (2 * ‖z‖) := by
    rw [adjacency, green_eq_kernel (high_lift ω h)]
    exact diagonal_bound (high_lift ω h) (i,a)
  apply (sum_le_sum (fun a _ => hb a)).trans
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]

variable [DecidableEq X] {T : SimpleGraph X} [LocallyFinite T] {o t : X} {m e : ℂ} {β : ℝ}

/-- C.startQ. Average both entries before taking the directed ratio.
The hypothesis on copies of balls is needed only on tree centres. -/
theorem startQ (hω : ω ∈ barOmega H N R c) (hH : High H z D) (hT : High T z D)
    (hij : H.Adj i j) (hot : T.Adj o t) (hr : r + 1 ≤ R)
    (hβ : (1/4 : ℝ)^r ≤ β^r) (hc : (N : ℝ)^c ≤ (N : ℝ) * β^r)
    (hm : kernel T z o o = m) (he : kernel T z o t = -m * e)
    (hcopy : ∀ a : Fin N, ((liftGraph ω).induce (ball (liftGraph ω) (i,a) R)).IsAcyclic →
      CopiesBall (liftGraph ω) T (i,a) (j,edgePerm ω i j a) o t R) :
    ‖Qvertex ω z i - m‖ + ‖pairAvg ω z i j + m * e‖ ≤ 16 * D^2 * β^r / ‖z‖^3 ∧
    ‖Qedge ω z i j - e‖ ≤ 80 * D^2 * β^r / ‖z‖^2 := by
  have hG := high_lift ω hH
  have ha (a : Fin N) : (liftGraph ω).Adj (i,a) (j,edgePerm ω i j a) := ⟨hij,rfl⟩
  have hs := (badSheets_le hω i).trans hc
  have hb : 0 ≤ β^r := (by positivity : (0:ℝ) ≤ (1/4 : ℝ)^r).trans hβ
  have hg (a : Fin N) (h : a ∉ badSheets ω i R) :
      CopiesBall (liftGraph ω) T (i,a) (j,edgePerm ω i j a) o t R := by
    apply hcopy a
    simpa [badSheets] using h
  have hβ' := mul_le_mul_of_nonneg_left hβ (baseError_nonneg (D := D) (z := z))
  let B := 2 * baseError D z * β^r
  have hv : ‖Qvertex ω z i - m‖ ≤ B := by
    simp only [Qvertex, adjacency, green_eq_kernel hG, ← hm]
    apply average_error _ _ _ baseError_nonneg hb hs
    · intro a
      exact compare_coarse hG hT (by simp) (by simp)
    · intro a h
      exact (compare_good hG hT (Or.inl rfl) (Or.inl rfl) hr (hg a h).diag).trans hβ'
  have hp : ‖pairAvg ω z i j + m * e‖ ≤ B := by
    rw [← sub_neg_eq_add, ← neg_mul, ← he]
    simp only [pairAvg, hij, if_true, adjacency, green_eq_kernel hG]
    apply average_error _ _ _ baseError_nonneg hb hs
    · intro a
      exact compare_coarse hG hT (iff_of_false (ha a).ne hot.ne) (iff_of_true (ha a) hot)
    · intro a h
      exact (compare_good hG hT (Or.inr (ha a)) (Or.inr hot) hr (hg a h)).trans hβ'
  constructor
  · exact (add_le_add hv hp).trans_eq (by unfold B baseError; ring)
  have hz := hH.zpos
  have hm' : 1 / (2 * ‖z‖) ≤ ‖m‖ := by rw [← hm]; exact modulus_lower (diagonal_bound hT o)
  have he' : ‖e‖ ≤ 4 := by
    apply le_of_mul_le_mul_left _ (show 0 < 1 / (2 * ‖z‖) by positivity)
    apply (mul_le_mul_of_nonneg_right hm' (norm_nonneg e)).trans
    rw [← norm_neg m, ← norm_mul, ← he]
    exact (kernel_bound hT o t).trans_eq (by ring)
  have hq := vertex_lower ω hH i
  have hqp : 0 < ‖Qvertex ω z i‖ := (by positivity : 0 < 1 / (2 * ‖z‖)).trans_le hq
  have hratio : Qedge ω z i j - e =
      -((pairAvg ω z i j + m * e) + (Qvertex ω z i - m) * e) / Qvertex ω z i := by
    unfold Qedge
    have hn := norm_pos_iff.mp hqp
    field_simp
    ring
  rw [hratio, norm_div, norm_neg]
  have hn := norm_add_le (pairAvg ω z i j + m * e) ((Qvertex ω z i - m) * e)
  rw [norm_mul] at hn
  have hb' := (norm_nonneg _).trans hv
  apply (div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) hq).trans
  apply (div_le_div_of_nonneg_right
    (hn.trans (add_le_add hp (mul_le_mul hv he' (norm_nonneg _) hb'))) (by positivity)).trans
  unfold B baseError
  exact le_of_eq (by field_simp; ring)

end RandomLift.Initial
end
