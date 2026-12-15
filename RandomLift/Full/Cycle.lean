import RandomLift.Full.Kernel

/-!
# The two-endpoint correction on closing a cycle

Adding an edge removes its two cavity fillings. The resulting inverse
is determined by one scalar denominator. A nonnegative symmetric
majorant can be enlarged at the same time, preserving weighted masses
and a finite collection of cut points.
-/
noncomputable section
open Finset Matrix
namespace RandomLift.Tree
variable {ι : Type*}

section Algebra

variable [Fintype ι] [DecidableEq ι] {A B : Matrix ι ι ℂ} {u v : ι} {a b d s : ℂ}

/-- A is the forest extension, B reattaches the edge u–v. The oriented
weight from u to v is b and the weight from v to u is a. -/
structure Closure (A B : Matrix ι ι ℂ) (u v : ι) (a b d s : ℂ) : Prop where
  unit : IsUnit A
  action : ∀ (f : ι → ℂ) i, (B *ᵥ f) i = (A *ᵥ f) i +
    (if i = u then b * f u + f v else 0) + (if i = v then a * f v + f u else 0)
  denom : (1-a*b)*d = 1
  uu : A⁻¹ u u = a*d
  vv : A⁻¹ v v = b*d
  uv : A⁻¹ u v = s
  vu : A⁻¹ v u = s

namespace Closure
variable (h : Closure A B u v a b d s)
include h

theorem equation (f : ι → ℂ) (i : ι) :
    (A⁻¹ *ᵥ (B *ᵥ f)) i = f i + A⁻¹ i u * (b*f u + f v) + A⁻¹ i v * (a*f v + f u) := by
  have he : ∑ x, A⁻¹ i x * (A *ᵥ f) x = f i := by
    change (A⁻¹ *ᵥ (A *ᵥ f)) i = f i
    rw [Matrix.mulVec_mulVec, A.nonsing_inv_mul ((Matrix.isUnit_iff_isUnit_det _).mp h.unit),
      Matrix.one_mulVec]
  change ∑ x, A⁻¹ i x * (B *ᵥ f) x = _
  simp only [h.action, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, he]
  simp

theorem solve (hds : d+s ≠ 0) (f : ι → ℂ) (i : ι) :
    f i = (A⁻¹ *ᵥ (B *ᵥ f)) i -
      (A⁻¹ i u * (A⁻¹ *ᵥ (B *ᵥ f)) v + A⁻¹ i v * (A⁻¹ *ᵥ (B *ᵥ f)) u) / (d+s) := by
  have he : (A⁻¹ *ᵥ (B *ᵥ f)) u = (d+s) * (a*f v + f u) := by
    rw [h.equation, h.uu, h.uv]
    linear_combination -f u * h.denom
  have hf : (A⁻¹ *ᵥ (B *ᵥ f)) v = (d+s) * (b*f u + f v) := by
    rw [h.equation, h.vu, h.vv]
    linear_combination -f v * h.denom
  rw [he,hf,h.equation]
  field_simp
  ring

theorem isUnit (hds : d+s ≠ 0) : IsUnit B := by
  rw [← Matrix.mulVec_injective_iff_isUnit]
  intro f g hfg
  funext i
  rw [h.solve hds f, h.solve hds g, hfg]

theorem inverse (hds : d+s ≠ 0) (i j : ι) :
    B⁻¹ i j = A⁻¹ i j - (A⁻¹ i u * A⁻¹ v j + A⁻¹ i v * A⁻¹ u j) / (d+s) := by
  have hj : B *ᵥ (fun x => B⁻¹ x j) = (fun x => (1 : Matrix ι ι ℂ) x j) := by
    funext x
    change (B * B⁻¹) x j = _
    rw [B.mul_nonsing_inv ((Matrix.isUnit_iff_isUnit_det _).mp (h.isUnit hds))]
  have hf : A⁻¹ *ᵥ (B *ᵥ (fun x => B⁻¹ x j)) = (fun x => A⁻¹ x j) := by
    rw [hj]
    funext x
    change (A⁻¹ * (1 : Matrix ι ι ℂ)) x j = _
    rw [mul_one]
  simpa only [hf] using h.solve hds (fun x => B⁻¹ x j) i

end Closure
end Algebra

/-- Compare the two cycle orientations by the larger endpoint value. -/
def leg (W : ι → ι → ℝ) (u v i : ι) := max (W i u) (W i v)
def close (W : ι → ι → ℝ) (u v : ι) (K : ℝ) (i j : ι) :=
  W i j + K * leg W u v i * leg W u v j

variable {W : ι → ι → ℝ} {K M C D L : ℝ} {u v : ι}

theorem leg_nonneg (hw : ∀ i j, 0 ≤ W i j) (u v i : ι) : 0 ≤ leg W u v i :=
  (hw i u).trans (le_max_left _ _)

theorem close_ge (hw : ∀ i j, 0 ≤ W i j) (hk : 0 ≤ K) (u v i j : ι) :
    W i j ≤ close W u v K i j :=
  le_add_of_nonneg_right (mul_nonneg (mul_nonneg hk (leg_nonneg hw _ _ _)) (leg_nonneg hw _ _ _))

theorem Closure.major [Fintype ι] [DecidableEq ι] {A B : Matrix ι ι ℂ} {a b d s : ℂ}
    (h : Closure A B u v a b d s) (hds : d+s ≠ 0)
    (hk : 2 / ‖d+s‖ ≤ K) (hp : ∀ i j, ‖A⁻¹ i j‖ ≤ W i j)
    (hs : ∀ i j, W i j = W j i) (i j : ι) :
    ‖B⁻¹ i j‖ ≤ close W u v K i j := by
  have hw (i j : ι) : 0 ≤ W i j := (norm_nonneg _).trans (hp i j)
  have hu (i : ι) : ‖A⁻¹ i u‖ ≤ leg W u v i := (hp i u).trans (le_max_left _ _)
  have hv (i : ι) : ‖A⁻¹ i v‖ ≤ leg W u v i := (hp i v).trans (le_max_right _ _)
  have hu' (i : ι) : ‖A⁻¹ u i‖ ≤ leg W u v i :=
    (hp u i).trans ((hs _ _).le.trans (le_max_left _ _))
  have hv' (i : ι) : ‖A⁻¹ v i‖ ≤ leg W u v i :=
    (hp v i).trans ((hs _ _).le.trans (le_max_right _ _))
  rw [h.inverse hds]
  refine (norm_sub_le _ _).trans (add_le_add (hp i j) ?_)
  rw [norm_div]
  have hnum : ‖A⁻¹ i u * A⁻¹ v j + A⁻¹ i v * A⁻¹ u j‖ ≤
      leg W u v i * leg W u v j + leg W u v i * leg W u v j := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_mul]
    exact add_le_add (mul_le_mul (hu i) (hv' j) (norm_nonneg _) (leg_nonneg hw _ _ _))
      (mul_le_mul (hv i) (hu' j) (norm_nonneg _) (leg_nonneg hw _ _ _))
  refine (div_le_div_of_nonneg_right hnum (norm_nonneg _)).trans ?_
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hk (leg_nonneg hw u v i)) (leg_nonneg hw u v j))


private theorem leg_choice (W : ι → ι → ℝ) (u v i : ι) :
    ∃ w, (w = u ∨ w = v) ∧ leg W u v i = W i w := by
  rcases le_total (W i u) (W i v) with h|h
  · exact ⟨v,Or.inr rfl,max_eq_right h⟩
  · exact ⟨u,Or.inl rfl,max_eq_left h⟩

/-- A single extra cycle costs at most five old path sets and two endpoints.
The proof does not require an infinite enumeration of turns. -/
theorem CutEnvelope.close (hcut : CutEnvelope W C D)
    (hw : ∀ i j, 0 ≤ W i j) (hs : ∀ i j, W i j = W j i)
    (hk : 0 ≤ K) (hc : 0 ≤ C) (u v : ι) :
    CutEnvelope (Tree.close W u v K) (4 * (C+K)) (5*D+2) := by
  classical
  intro i j
  obtain ⟨s₀,h₀,p₀⟩ := hcut i j
  obtain ⟨s₁,h₁,p₁⟩ := hcut i u
  obtain ⟨s₂,h₂,p₂⟩ := hcut i v
  obtain ⟨s₃,h₃,p₃⟩ := hcut j u
  obtain ⟨s₄,h₄,p₄⟩ := hcut j v
  let s := (((((s₀ ∪ s₁) ∪ s₂) ∪ s₃) ∪ s₄) ∪ {u}) ∪ {v}
  have hsize : (s.card : ℝ) ≤ 5*D+2 := by
    have h : s.card ≤ s₀.card + s₁.card + s₂.card + s₃.card + s₄.card + 1 + 1 := by
      have hadd (a b : Finset ι) {c d : ℕ} (ha : a.card ≤ c) (hb : b.card ≤ d) :
          (a ∪ b).card ≤ c + d := (Finset.card_union_le a b).trans (Nat.add_le_add ha hb)
      exact hadd _ _ (hadd _ _ (hadd _ _ (hadd _ _ (hadd _ _ (hadd _ _ le_rfl le_rfl)
        le_rfl) le_rfl) le_rfl) (by simp)) (by simp)
    have hr := Nat.cast_le (α := ℝ) |>.mpr h
    push_cast at hr
    linarith only [hr,h₀,h₁,h₂,h₃,h₄]
  refine ⟨s,hsize,?_⟩
  intro x _
  obtain ⟨a,ha,hmax⟩ := Finset.exists_max_image s (fun z => (W z x)^2) ⟨u,by simp [s]⟩
  let T := (W a x)^2
  have ht : 0 ≤ T := sq_nonneg _
  have point (l r : ι) (t : Finset ι) (hts : t ⊆ s)
      (hp : ∀ x, 0 < W l x * W x r → ∃ a ∈ t, W l x * W x r ≤ C * W l r * W a x ^ 2) :
      W l x * W x r ≤ C * W l r * T := by
    by_cases h : 0 < W l x * W x r
    · obtain ⟨b,hb,he⟩ := hp x h
      exact he.trans (mul_le_mul_of_nonneg_left (hmax b (hts hb)) (mul_nonneg hc (hw _ _)))
    · exact (le_of_not_gt h).trans (mul_nonneg (mul_nonneg hc (hw _ _)) ht)
  obtain ⟨w,hw',hleg⟩ := leg_choice W u v x
  have hwu : w ∈ s := by rcases hw' with rfl|rfl <;> simp [s]
  have hx : leg W u v x ^ 2 ≤ T := by rw [hleg,hs]; exact hmax w hwu
  have hij := point i j s₀ (by intro b hb; simp [s,hb]) p₀
  have hix : W i x * leg W u v x ≤ C * leg W u v i * T := by
    rw [hleg]
    rcases hw' with rfl|rfl
    · exact (point i w s₁ (by intro b hb; simp [s,hb]) p₁).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_left _ _) hc) ht)
    · exact (point i w s₂ (by intro b hb; simp [s,hb]) p₂).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_right _ _) hc) ht)
  have hjx : W x j * leg W u v x ≤ C * leg W u v j * T := by
    rw [hleg,hs x j]
    rcases hw' with rfl|rfl
    · exact (point j w s₃ (by intro b hb; simp [s,hb]) p₃).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_left _ _) hc) ht)
    · exact (point j w s₄ (by intro b hb; simp [s,hb]) p₄).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_right _ _) hc) ht)
  have hni := leg_nonneg hw u v i
  have hnj := leg_nonneg hw u v j
  refine ⟨a,ha,?_⟩
  have hb := close_ge hw hk u v i j
  have hbt := pow_le_pow_left₀ (hw a x) (close_ge hw hk u v a x) 2
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hbt (mul_nonneg (by positivity)
      ((hw i j).trans hb)))
  change _ ≤ 4 * (C+K) * Tree.close W u v K i j * T
  have hh : 0 ≤ K * leg W u v i * leg W u v j * T :=
    mul_nonneg (mul_nonneg (mul_nonneg hk hni) hnj) ht
  have hh' := mul_nonneg (hw i j) ht
  unfold Tree.close
  linarith only [hij, mul_le_mul_of_nonneg_left hix (mul_nonneg hk hnj),
    mul_le_mul_of_nonneg_left hjx (mul_nonneg hk hni),
    mul_le_mul_of_nonneg_left hx (mul_nonneg hk (mul_nonneg (mul_nonneg hk hni) hnj)),
    mul_nonneg hc hh, mul_nonneg hk hh, mul_nonneg hc hh', mul_nonneg hk hh']


section Frame
variable [Fintype ι] [DecidableEq ι] {A B : Matrix ι ι ℂ} {a b d s : ℂ}
    {mass : ι → ℝ}

structure Frame (A : Matrix ι ι ℂ) (mass : ι → ℝ) (L M C D : ℝ) where
  W : ι → ι → ℝ
  major : ∀ i j, ‖A⁻¹ i j‖ ≤ W i j
  symm : ∀ i j, W i j = W j i
  bounded : ∀ i j, W i j ≤ L
  rows : ∀ i, ∑ x, mass x * (W i x)^2 ≤ M
  cuts : CutEnvelope W C D

namespace Frame

variable (p : Frame A mass L M C D)

theorem nonneg (i j : ι) : 0 ≤ p.W i j := (norm_nonneg _).trans (p.major i j)

theorem leg_le (u v i : ι) : leg p.W u v i ≤ L :=
  max_le (p.bounded i u) (p.bounded i v)

theorem leg_mass (hn : ∀ x, 0 ≤ mass x) (u v : ι) :
    ∑ x, mass x * (leg p.W u v x)^2 ≤ 2 * M := by
  calc
    _ ≤ ∑ x, (mass x * (p.W u x)^2 + mass x * (p.W v x)^2) := by
      refine Finset.sum_le_sum fun x _ => ?_
      rw [← mul_add]
      apply mul_le_mul_of_nonneg_left _ (hn x)
      obtain ⟨w,hw,he⟩ := leg_choice p.W u v x
      rw [he, p.symm x w]
      rcases hw with rfl|rfl
      · exact le_add_of_nonneg_right (sq_nonneg _)
      · exact le_add_of_nonneg_left (sq_nonneg _)
    _ ≤ _ := by
      rw [Finset.sum_add_distrib,two_mul]
      exact add_le_add (p.rows u) (p.rows v)

theorem close_mass (hn : ∀ x, 0 ≤ mass x) (hk : 0 ≤ K) (u v i : ι) :
    ∑ x, mass x * (close p.W u v K i x)^2 ≤ 2*M + 4*(K*L)^2*M := by
  calc
    _ ≤ ∑ x, (2*(mass x * p.W i x ^ 2) +
        (2*(K*L)^2) * (mass x * leg p.W u v x ^ 2)) := by
      refine Finset.sum_le_sum fun x _ => ?_
      have h : close p.W u v K i x ≤ p.W i x + K*L*leg p.W u v x :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (p.leg_le u v i) hk) (leg_nonneg p.nonneg u v x))
      have h' := pow_le_pow_left₀ ((p.nonneg i x).trans (close_ge p.nonneg hk u v i x)) h 2
      refine (mul_le_mul_of_nonneg_left h' (hn x)).trans ?_
      linarith only [mul_nonneg (hn x) (sq_nonneg (p.W i x - K*L*leg p.W u v x))]
    _ ≤ _ := by
      rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
      exact (add_le_add (mul_le_mul_of_nonneg_left (p.rows i) (by norm_num : (0:ℝ) ≤ 2))
        (mul_le_mul_of_nonneg_left (p.leg_mass hn u v)
          (show 0 ≤ 2*(K*L)^2 by positivity))).trans_eq (by ring)

/-- T.bound and T.convolution after closing one edge. The dependence of
each output constant on the old constants is explicit. -/
def attach (h : Closure A B u v a b d s) (hds : d+s ≠ 0)
    (hk : 2 / ‖d+s‖ ≤ K) (hn : ∀ x, 0 ≤ mass x) (hc : 0 ≤ C) :
    Frame B mass (L+K*L*L) (2*M+4*(K*L)^2*M) (4*(C+K)) (5*D+2) where
  W := close p.W u v K
  major := h.major hds hk p.major p.symm
  symm i j := by rw [close, close, p.symm i j]; ring
  bounded i j := by
    have hk' : 0 ≤ K := (by positivity : 0 ≤ 2 / ‖d+s‖).trans hk
    have hl := (p.nonneg u v).trans (p.bounded u v)
    exact add_le_add (p.bounded i j) (mul_le_mul (mul_le_mul_of_nonneg_left
      (p.leg_le u v i) hk') (p.leg_le u v j) (leg_nonneg p.nonneg u v j) (mul_nonneg hk' hl))
  rows := p.close_mass hn ((by positivity : 0 ≤ 2 / ‖d+s‖).trans hk) u v
  cuts := p.cuts.close p.nonneg p.symm ((by positivity : 0 ≤ 2 / ‖d+s‖).trans hk) hc u v

end Frame
end Frame
end RandomLift.Tree

