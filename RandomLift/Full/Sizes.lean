import RandomLift.Full.Parameters
import RandomLift.Full.Transport

/-!
# The deterministic short-step budget

All numerical smallness and transport estimates are obtained from the
canonical parameter choice. Only the physical bounds and the base degree
hypothesis are retained in PhysicalSizes.
-/

noncomputable section
open Filter Finset

namespace RandomLift.Local
open Scale

variable {V : Type*} [LinearOrder V] [Fintype V] {H : SimpleGraph V}
  [DecidableRel H.Adj] {N : ℕ} {g : Regime N} {m : Physical H} {M C D R c L A : ℝ}
  {γ β δ : ℝ} {a b₀ : ℕ} {S : Finset ℝ} {B : Bands}

structure PhysicalSizes (g : Regime N) (m : Physical H) (M c : ℝ) : Prop where
  deg : ∀ i, 3 ≤ H.degree i
  vertex : ∀ z, g.d.All z → ∀ i, ‖m.vertex z i‖ ≤ M
  edge : ∀ z, g.d.Inside z → ∀ i j, H.Adj i j → ‖m.edge z i j‖ ≤ M
  vlo : ∀ z, g.d.Inside z → ∀ i, 3*c ≤ ‖m.vertex z i‖
  elo : ∀ z, g.d.Inside z → ∀ i j, H.Adj i j → 3*c ≤ ‖m.edge z i j‖

def vertexFactor (M : ℝ) := 12*(2*M+1)

def edgeFactor (M c : ℝ) := (vertexFactor M + vertexFactor M*(M+1))/c

/-- All right hand sides depend only on fixed constants. -/
structure ShortBudget (s M c A D h : ℝ) : Prop where
  min : 30 ≤ s
  vertex : vertexFactor M ≤ s*c
  edge : edgeFactor M c ≤ s*c
  drift : 4*(edgeFactor M c + 6*M) ≤ s
  residual : 4*(edgeFactor M c/c^2 + 6*D + h*edgeFactor M c) ≤ s
  kernel : 8*(vertexFactor M + edgeFactor M c*M + 6*D*A) ≤ s

theorem Canonical.mesh {d : ℕ} (h : Canonical d γ β δ a b₀ S B g)
    (hL : 30 ≤ g.L) : 30*g.d.step ≤ g.d.bottom := by
  rw [h.step,g.bottom,← mul_div_assoc,mul_one]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have ha := h.amin
  have hb := g.bmin
  rw [h.aeq] at hb
  exact hL.trans (le_self_pow₀ g.hL (by omega))

private theorem local_steps {d : ℕ} (h : Canonical d γ β δ a b₀ S B g) (hM : 0 ≤ M)
    (hc : 0 < c) (hL : 30 ≤ g.L) {z w : ℂ}
    (hz : g.d.Inside z) (hw : g.d.Inside w) (hd : ‖z-w‖ ≤ 3*g.d.step) :
    let u := 1 / ((N:ℝ)*w.im)
    fullCost M z w ≤ vertexFactor M*u ∧ edgeCost M c z w ≤ edgeFactor M c*u ∧
    driftCost M z w ≤ 6*M*u ∧ ‖z-w‖ ≤ 6*d*u := by
  let u := 1 / ((N:ℝ)*w.im)
  have hn := zero_lt_one.trans_le h.pos
  have hz' := g.d.hb.trans_le hz.2.1
  have hw' := g.d.hb.trans_le hw.2.1
  have hu : 0 < u := by unfold u; positivity
  have hwi : w.im ≤ z.im + ‖z-w‖ := by
    have h₁ := Complex.im_le_norm (w-z)
    rw [Complex.sub_im,norm_sub_rev] at h₁
    linarith only [h₁]
  have hmin : w.im ≤ 2 * min z.im w.im := by
    rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2)]
    exact le_min (by linarith only [hwi,hd,h.mesh hL,hz.2.1,g.d.hd]) (by linarith)
  have hstep : ‖z-w‖ ≤ (3*u)*w.im := by
    rw [h.step] at hd
    apply hd.trans
    unfold u
    exact le_of_eq (by field_simp; ring)
  have hmin' : ‖z-w‖ ≤ 6*u*min z.im w.im :=
    hstep.trans ((mul_le_mul_of_nonneg_left hmin (by positivity : 0 ≤ 3*u)).trans
      (le_of_eq (by ring)))
  have hf : fullCost M z w ≤ vertexFactor M*u := by
    rw [fullCost,← mul_div_assoc,div_le_iff₀ hz']
    have hd' := hmin'.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity))
    apply (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hd' (by norm_num : (0:ℝ) ≤ 2)) (by positivity : 0 ≤ 2*M+1)).trans
    exact le_of_eq (by unfold vertexFactor; ring)
  refine ⟨hf,?_,?_,?_⟩
  · unfold edgeCost edgeFactor
    apply (div_le_div_of_nonneg_right
      (add_le_add hf (mul_le_mul_of_nonneg_right hf (by positivity : 0 ≤ M+1))) hc.le).trans
    exact le_of_eq (by ring)
  · apply (mul_le_mul_of_nonneg_right ((div_le_iff₀ (lt_min hz' hw')).mpr hmin') hM).trans
    exact le_of_eq (by ring)
  · have hwD := hw.2.2.trans (g.d.rangeTop _ hw.1).2
    rw [h.degree] at hwD
    exact hstep.trans ((mul_le_mul_of_nonneg_left hwD (by positivity : 0 ≤ 3*u)).trans
      (le_of_eq (by ring)))

/-- The five losses in C.transport, with the mesh fixed at one over N. -/
theorem Canonical.losses (h : Canonical H.maxDegree γ β δ a b₀ S B g) (m : Physical H)
    (hM : 0 ≤ M) (hc : 0 < c)
    (hs : ShortBudget g.L M c A H.maxDegree (Fintype.card V))
    (hR : 0 ≤ R) (hR' : R ≤ A*g.L) (hL : 0 < L) (hL' : L ≤ g.L)
    (z w : ℂ) (hz : g.d.Inside z) (hw : g.d.Inside w) (hd : ‖z-w‖ ≤ 3*g.d.step) :
    fullCost M z w ≤ c ∧ edgeCost M c z w ≤ c ∧
    edgeCost M c z w + driftCost M z w ≤ g.envelope m w / 4 ∧
    edgeCost M c z w/c^2 + ‖z-w‖ + Fintype.card V * edgeCost M c z w ≤
      (1/L)^3 * g.eps m w / 4 ∧
    fullCost M z w + (edgeCost M c z w*M + ‖z-w‖ * R) ≤ g.eps m w/8 := by
  let u := 1 / ((N:ℝ)*w.im)
  have hn := zero_lt_one.trans_le h.pos
  haveI : NeZero N := ⟨by exact_mod_cast hn.ne'⟩
  have hw' := g.d.hb.trans_le hw.2.1
  have hu : 0 < u := by unfold u; positivity
  have hp := g.log_pos
  have hb := g.bmin
  rw [h.aeq] at hb
  have ha := h.amin
  have hu1 : g.L*u ≤ 1 := by
    unfold u
    rw [← mul_div_assoc,mul_one]
    exact div_le_one_of_le₀ ((le_self_pow₀ g.hL (by omega : g.b ≠ 0)).trans
      (g.n_lower ⟨hw.1,hw.2.1⟩)) (by positivity)
  have he (k : ℕ) (hk : k ≤ 3*a) : g.L^k*u ≤ g.eps m w :=
    le_trans (mul_le_mul (pow_le_pow_right₀ g.hL hk)
      (le_add_of_nonneg_left g.ht) hu.le (by positivity)) (h.eps_lower m w)
  have he1 : g.L*u ≤ g.eps m w := by simpa using he 1 (by omega)
  have h4 : g.L^4*u ≤ g.eps m w := he 4 (by omega)
  obtain ⟨hf,hq,hd',hz'⟩ := local_steps h hM hc hs.min hz hw hd
  have hsc : g.L*c*u ≤ c := by
    linarith only [mul_le_mul_of_nonneg_left hu1 hc.le]
  refine ⟨hf.trans ((mul_le_mul_of_nonneg_right hs.vertex hu.le).trans hsc),
    hq.trans ((mul_le_mul_of_nonneg_right hs.edge hu.le).trans hsc),?_,?_,?_⟩
  · apply (add_le_add hq hd').trans
    have henv : g.eps m w ≤ g.envelope m w := star_lower ..
    linarith only [mul_le_mul_of_nonneg_right hs.drift hu.le,he1,henv]
  · apply (add_le_add (add_le_add (div_le_div_of_nonneg_right hq (sq_nonneg c)) hz')
      (mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg _))).trans
    have hcoef := mul_le_mul_of_nonneg_right hs.residual hu.le
    have hcost : edgeFactor M c*u / c^2 + 6*H.maxDegree*u +
        Fintype.card V * (edgeFactor M c*u) ≤ g.L*u/4 := by
      simp only [div_eq_mul_inv] at hcoef ⊢
      linarith only [hcoef]
    apply hcost.trans
    rw [div_pow,one_pow,div_mul_eq_mul_div,one_mul]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    apply (le_div_iff₀ (by positivity : 0 < L^3)).mpr
    apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL.le hL' 3) (by positivity : 0 ≤ g.L*u)).trans
    exact (le_of_eq (by ring : g.L*u*g.L^3 = g.L^4*u)).trans h4
  · apply (add_le_add hf (add_le_add (mul_le_mul_of_nonneg_right hq hM)
      (mul_le_mul hz' hR' hR (by positivity)))).trans
    have hv : 0 ≤ vertexFactor M := by unfold vertexFactor; positivity
    have he' : 0 ≤ edgeFactor M c := by unfold edgeFactor; positivity
    have hinc := mul_le_mul_of_nonneg_left g.hL
      (by positivity : 0 ≤ (vertexFactor M + edgeFactor M c*M)*u)
    linarith only [mul_le_mul_of_nonneg_right hs.kernel (by positivity : 0 ≤ g.L*u),
      hinc, he 2 (by omega)]

omit [LinearOrder V] in
private theorem short_eventually (hd : 3 ≤ H.maxDegree) (M A : ℝ) (hc : 0 < c) :
    ∀ᶠ N : ℕ in atTop, ShortBudget (lengthScale H.maxDegree N) M c A H.maxDegree
      (Fintype.card V) := by
  have h (b : ℝ) := (lengthScale_growth hd).eventually (eventually_ge_atTop b)
  filter_upwards [h 30,h (vertexFactor M/c),h (edgeFactor M c/c),
    h (4*(edgeFactor M c + 6*M)),
    h (4*(edgeFactor M c/c^2 + 6*H.maxDegree + Fintype.card V*edgeFactor M c)),
    h (8*(vertexFactor M + edgeFactor M c*M + 6*H.maxDegree*A))] with N h₁ h₂ h₃ h₄ h₅ h₆
  exact ⟨h₁,(div_le_iff₀ hc).mp h₂,(div_le_iff₀ hc).mp h₃,h₄,h₅,h₆⟩

/-- Uniform absorption of one factor growing at most logarithmically. -/
private theorem absorb_envelope {X K b s e : ℝ} (hs : 1 ≤ s)
    (hx : 0 ≤ X) (hb : 0 < b) (he : e ≤ K/s^8) (hk : X*K/b ≤ s) :
    X*s*e ≤ b := by
  have hp := zero_lt_one.trans_le hs
  apply (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ X*s)).trans
  rw [← mul_div_assoc,div_le_iff₀ (by positivity : 0 < s^8)]
  calc
    _ = X*K*s := by ring
    _ ≤ s*b*s := mul_le_mul_of_nonneg_right ((div_le_iff₀ hb).mp hk) hp.le
    _ = b*s^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hs (by norm_num)) hb.le

/-- Deterministic numerical hypotheses of C.transport, eventually uniform
over all choices of D and R within a fixed multiple of the logarithm.
Only the physical estimates are needed as inputs. -/
theorem eventually_sizes (hd : 3 ≤ H.maxDegree) (hM : 0 ≤ M) (hC : 0 ≤ C)
    (hc : 0 < c) (hA : 0 ≤ A) :
    ∀ᶠ N : ℕ in atTop, ∀ {γ β δ : ℝ} {a b₀ : ℕ} {S : Finset ℝ} {B : Bands}
      {g : Regime N} {m : Physical H} {D R L : ℝ},
      Canonical H.maxDegree γ β δ a b₀ S B g → PhysicalSizes g m M c →
      0 ≤ D → D ≤ A*g.L → 0 ≤ R → R ≤ A*g.L → 0 < L → L ≤ g.L →
      Sizes g m M C D R c L := by
  let K := 3*(7+Real.sqrt M)
  let h := (Fintype.card V : ℝ)
  have growth (b : ℝ) := (lengthScale_growth hd).eventually (eventually_ge_atTop b)
  filter_upwards [short_eventually hd M A hc,
    growth (M*h*K/(1/2)),growth ((1+M)*K/1),growth ((3*A*C*(M/4))*K/(1/2)),
    growth (1*K/c),growth (2*M^2*h*K/c)] with N hs h₁ h₂ h₃ h₄ h₅
  intro γ β δ a b₀ S B g m D R L hg hp hD hD' hR hR' hL hL'
  rw [← hg.log] at hs h₁ h₂ h₃ h₄ h₅
  haveI : NeZero N := ⟨by exact_mod_cast (zero_lt_one.trans_le hg.pos).ne'⟩
  have he (z : ℂ) (hz : g.d.All z) : g.envelope m z ≤ K/g.L^8 :=
    hg.envelope_upper hz (hp.vertex z hz) hM
  have he' {z : ℂ} (hz : g.d.All z) {X b : ℝ} (hx : 0 ≤ X) (hb : 0 < b)
      (hk : X*K/b ≤ g.L) : X*g.envelope m z ≤ b :=
    (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hx g.hL) (g.env_pos m hz).le).trans
      (absorb_envelope g.hL hx hb (he _ hz) hk)
  refine ⟨hM,hC,hD,hR,hc,hp.deg,hp.vertex,hp.edge,hp.vlo,hp.elo,?_,?_,?_,?_,?_,
    hg.mesh hs.min,hg.losses m hM hc hs hR hR' hL hL'⟩
  · intro z hz
    rw [← mul_assoc]
    exact he' hz (by positivity) (by norm_num) h₁
  · exact fun z hz => he' hz (by positivity) zero_lt_one h₂
  · intro z hz
    have hb := absorb_envelope g.hL (by positivity : 0 ≤ 3*A*C*(M/4))
      (by norm_num : (0:ℝ) < 1/2) (he _ hz) h₃
    have hinc := mul_le_mul_of_nonneg_right hD'
      (by have := g.env_pos m hz; positivity : 0 ≤ 3*g.envelope m z*C*(M/4))
    linarith only [hinc,hb]
  · intro z hz
    simpa only [one_mul] using he' (z := z) ⟨hz.1,hz.2.1⟩ zero_le_one hc h₄
  · intro z hz
    exact he' ⟨hz.1,hz.2.1⟩ (by positivity) hc h₅

end RandomLift.Local
