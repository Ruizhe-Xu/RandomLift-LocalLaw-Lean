import RandomLift.Full.ForestFrame

/-!
# Uniform constants from the physical regularity input

One positive comparison scale s may depend on the spectral parameter and
may approach zero. The bounds entering the finite argument are independent
of s. In particular the contraction factor is strictly less than one
uniformly up to the edges and cusps.
-/

noncomputable section
open Finset SimpleGraph
namespace RandomLift.Local
variable {V : Type*} [LinearOrder V] [Fintype V] {H : SimpleGraph V} [DecidableRel H.Adj]
  {m : Physical H} {z : ℂ} {B s : ℝ}

/-- The bounded-domain portion of T.regularity. The comparison scale is
chosen below all edge imaginary parts. The upper modulus bounds and the
reciprocal vertex bound use one common constant. -/
structure RegularPoint (m : Physical H) (z : ℂ) (B s : ℝ) : Prop where
  one : 1 ≤ B
  positive : 0 < s
  vertex : ∀ i, ‖m.vertex z i‖ ≤ B
  reciprocal : ∀ i, 1 ≤ B * ‖m.vertex z i‖
  vertexIm : ∀ i, (m.vertex z i).im ≤ B * s
  edge : ∀ i j, H.Adj i j → ‖m.edge z i j‖ ≤ B
  edgeLo : ∀ i j, H.Adj i j → s ≤ (m.edge z i j).im
  edgeHi : ∀ i j, H.Adj i j → (m.edge z i j).im ≤ B * s

namespace RegularPoint

def decay (n : ℕ) (B : ℝ) : ℝ := Real.sqrt (1 - 1 / ((n + 2 : ℝ) * B))

def cycleCost (n : ℕ) (B : ℝ) : ℝ := 2 * (1 + B^2) / (1 - decay n B)

theorem decay_bounds (n : ℕ) (hB : 1 ≤ B) :
    1/4 ≤ decay n B ∧ decay n B < 1 := by
  have hb : 0 < B := by linarith
  have hd : 2 ≤ (n+2 : ℝ) * B := by
    nlinarith only [hB, mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hb.le]
  have ht : 1 / ((n+2:ℝ) * B) ≤ 1/2 :=
    (div_le_iff₀ (by positivity)).mpr (by linarith)
  unfold decay
  constructor
  · exact Real.le_sqrt_of_sq_le (by linarith)
  · exact (Real.sqrt_lt' (by norm_num : (0:ℝ) < 1)).mpr
      (by linarith [one_div_pos.mpr (by positivity : 0 < (n+2:ℝ)*B)])

theorem cycleCost_pos (n : ℕ) (hB : 1 ≤ B) : 0 < cycleCost n B :=
  div_pos (by positivity) (sub_pos.mpr (decay_bounds n hB).2)

omit [DecidableRel H.Adj] in
theorem potential (h : RegularPoint m z B s) (hz : 0 < z.im)
    {i j : V} (hij : H.Adj i j) :
    s / B^2 ≤ (m.edge z i j).im / ‖m.edge z i j‖^2 := by
  have hn := (m.epos z hz i j hij).trans_le (Complex.im_le_norm _)
  apply (div_le_div_of_nonneg_left h.positive.le (sq_pos_of_pos hn)
    (pow_le_pow_left₀ hn.le (h.edge i j hij) 2)).trans
  exact div_le_div_of_nonneg_right (h.edgeLo i j hij) (sq_nonneg _)

theorem transition (h : RegularPoint m z B s) (hz : 0 < z.im) (hd : ∀ i, 3 ≤ H.degree i)
    (e f : H.Dart) (hf : f ∈ Physical.successors e) :
    1 - (decay (Fintype.card V) B)^2 ≤
      Tree.probability Physical.successors (m.onDarts z) e f := by
  let d := (Fintype.card V : ℝ) + 2
  have hd' : 1 ≤ d := by unfold d; linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card V)]
  have hd₀ : 0 < d := by linarith
  have hb : 0 < B := by linarith [h.one]
  have ht : 1 - (decay (Fintype.card V) B)^2 = 1 / (d * B) := by
    unfold decay
    have hh : 1 ≤ d * B := one_le_mul_of_one_le_of_one_le hd' h.one
    rw [Real.sq_sqrt (sub_nonneg.mpr (one_div_le_one_div_of_le zero_lt_one hh |>.trans_eq
      (one_div_one))), sub_sub_cancel]
  rw [ht]
  apply (m.branch hd hz).prob_lower _ hf
  intro a b g _ _
  have hc : ((Physical.successors a).card : ℝ) ≤ d := by
    apply le_trans _ (show (Fintype.card V : ℝ) ≤ d by unfold d; linarith)
    apply Nat.cast_le.mpr
    exact (card_le_card (erase_subset _ _)).trans
      ((Physical.card_starts _ _).le.trans (H.degree_lt_card_verts _).le)
  apply le_trans _ (h.edgeLo b.fst b.snd b.adj)
  apply (mul_le_mul hc (mul_le_mul_of_nonneg_left (h.edgeHi g.fst g.snd g.adj)
    (by positivity : 0 ≤ 1 / (d*B)))
    (mul_nonneg (by positivity) (m.epos z hz _ _ g.adj).le) hd₀.le).trans
  exact le_of_eq (by field_simp; ring)

theorem constants (h : RegularPoint m z B s) (hz : 0 < z.im) (hd : ∀ i, 3 ≤ H.degree i) :
    Constants m z (s/B^2) (B^2) (B^3) B
      (decay (Fintype.card V) B) (cycleCost (Fintype.card V) B) := by
  have hb : 0 < B := by linarith [h.one]
  have hs := h.positive
  have hl := decay_bounds (Fintype.card V) h.one
  have he : s/B^2 * B^3 = B*s := by field_simp; ring
  refine ⟨hd, by positivity, sq_nonneg _, by positivity, hb.le, (cycleCost_pos _ h.one).le,
    (by linarith only [hl.1]), hl.2, ?_, h.reciprocal, ?_, ?_, ?_,
    fun _ _ hij => h.potential hz hij, h.transition hz hd, ?_⟩
  · intro i
    exact (h.vertex i).trans (by nlinarith [h.one])
  · intro i
    rw [he]
    exact h.vertexIm i
  · intro i
    apply (h.vertexIm i).trans
    rw [← he, ← pow_mul]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h.one (by decide : 3 ≤ 2*2)) (by positivity)
  · intro i j hij
    apply le_trans _ (h.edgeLo i j hij)
    exact div_le_self hs.le (one_le_pow₀ h.one)
  · intro i j hij
    rw [cycleCost, div_mul_cancel₀ _ (sub_pos.mpr hl.2).ne']
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply (norm_sub_le _ _).trans
    rw [norm_one,norm_mul,sq]
    exact add_le_add le_rfl (mul_le_mul (h.edge i j hij) (h.edge j i hij.symm)
      (norm_nonneg _) hb.le)

end RegularPoint

/-- On a regular domain the row and cycle constants are uniform. Only the
normalization in the imaginary-part identity depends on z. -/
theorem constants_on_domain {S : Set ℂ} (hp : ∀ w ∈ S, 0 < Complex.im w)
    (hd : ∀ i, 3 ≤ H.degree i) (hB : 1 ≤ B)
    (h : ∀ w ∈ S, ∃ t, RegularPoint m w B t) :
    ∃ L M C β K : ℝ, 1/4 ≤ β ∧ β < 1 ∧
      ∀ w ∈ S, ∃ c : ℝ, Constants m w c L M C β K := by
  have hh := RegularPoint.decay_bounds (Fintype.card V) hB
  refine ⟨B^2,B^3,B,RegularPoint.decay (Fintype.card V) B,
    RegularPoint.cycleCost (Fintype.card V) B,hh.1,hh.2,?_⟩
  intro w hw
  obtain ⟨t,ht⟩ := h w hw
  exact ⟨_,ht.constants (hp w hw) hd⟩

end RandomLift.Local
end
