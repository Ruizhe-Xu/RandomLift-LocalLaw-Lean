import RandomLift.Grid

/-! Deterministic part of C.transport through C.uniform. All constants are explicit.
The profile is specialised to the actual finite matrices in Local. -/
noncomputable section
open Finset
namespace RandomLift.Continuation
open Scale

structure Tests where
  B : Bands
  ε : ℂ → ℝ
  U : ℂ → ℝ
  ρ : ℂ → ℝ
  Λ : ℂ → ℝ
  guard : ℂ → Prop

namespace Tests
variable (p : Tests) (L : ℝ)
def envelope (z : ℂ) := star p.B z (p.ε z)
def Omega (a : ℝ) (z : ℂ) :=
  p.guard z ∧ p.U z ≤ a * p.envelope z ∧ p.ρ z + p.Λ z ≤ a * p.ε z
def Tight (z : ℂ) :=
  p.guard z ∧ p.U z ≤ p.envelope z / 8 ∧
  p.ρ z ≤ (1/L)^3 * p.ε z / 2 ∧ p.Λ z ≤ p.ε z / 8
def Safe (z : ℂ) := p.Omega (1/2) z ∧ p.ρ z ≤ (1/L)^3 * p.ε z
def BadR (z : ℂ) := p.Omega 1 z ∧ (1/L)^3 * p.ε z / 2 < p.ρ z
def BadG (z : ℂ) := p.Omega 1 z ∧ p.ρ z ≤ (1/L)^3 * p.ε z / 2 ∧ p.ε z / max 8 L < p.Λ z
def Fail (z : ℂ) := p.BadR L z ∨ p.BadG L z

variable {p L} {d : Domain} {z w : ℂ}

theorem env_pos (h : 0 < p.ε z) : 0 < p.envelope z :=
  h.trans_le (star_lower ..)

theorem gain_small (h : 2 ≤ L) : (1/L)^3 ≤ (1/8:ℝ) := by
  have hl : 0 < L := by linarith
  have hu : 1/L ≤ 1/2 := by rw [div_le_iff₀ hl]; linarith
  exact (pow_le_pow_left₀ (by positivity) hu 3).trans (by norm_num)

theorem tight_safe (h : p.Tight L z) (hL : 2 ≤ L) (he : 0 < p.ε z) : p.Safe L z := by
  obtain ⟨hg,hu,hr,ha⟩ := h
  have hl : 0 < L := by linarith
  have hn : 0 ≤ (1/L)^3*p.ε z := by positivity
  exact ⟨⟨hg, by linarith [env_pos he], by linarith [mul_le_mul_of_nonneg_right (gain_small hL) he.le]⟩, by linarith⟩

theorem weaken (h : p.Omega (1/2) z) (he : 0 < p.ε z) : p.Omega 1 z := by
  exact ⟨h.1, by linarith [h.2.1, env_pos he], by linarith [h.2.2]⟩

/-- The unnormalised short-step error budgets are separate from stability. -/
structure Variation (p : Tests) (L : ℝ) (z w : ℂ) : Prop where
  admissible : p.guard w
  sizes : p.ε z ≤ 3 * p.ε w / 2
  stars : p.envelope z ≤ 2 * p.envelope w
  directed : p.U w ≤ p.U z + p.envelope w / 4
  residual : p.ρ w ≤ p.ρ z + (1/L)^3 * p.ε w / 4
  localError : p.Λ w ≤ p.Λ z + p.ε w / 8

theorem transport (h : p.Tight L z) (hL : 2 ≤ L) (he : 0 < p.ε w)
    (v : p.Variation L z w) : p.Safe L w := by
  have hl : 0 < L := by linarith
  have hr : p.ρ w ≤ (1/L)^3 * p.ε w := by
    linarith only [v.residual, h.2.2.1, mul_le_mul_of_nonneg_left v.sizes
      (show 0 ≤ (1/L)^3 by positivity)]
  refine ⟨⟨v.admissible, by linarith only [v.directed,h.2.1,v.stars], ?_⟩,hr⟩
  linarith only [v.localError,h.2.2.2,v.sizes,hr,he,
    mul_le_mul_of_nonneg_right (gain_small hL) he.le]

/-- Numerical C.stable. The 1/3 exponent is forced by the cusp. -/
theorem stable {C : ℝ} (hL : 2 ≤ L) (he : 0 < p.ε z)
    (hc : 0 ≤ C) (hc' : 8*C ≤ L)
    (h : p.U z ≤ C * star p.B z ((1/L)^3 * p.ε z)) :
    p.U z ≤ p.envelope z / 8 := by
  have hl : 0 < L := by linarith
  have hs := star_gain p.B z he (show 0 < (1/L)^3 by positivity)
    ((gain_small hL).trans (by norm_num))
  rw [cube_gain hl] at hs
  refine (h.trans (mul_le_mul_of_nonneg_left hs hc)).trans ?_
  rw [← mul_assoc]
  have h' : C * (1/L) ≤ 1/8 := by rw [← mul_div_assoc, div_le_iff₀ hl]; linarith
  exact (mul_le_mul_of_nonneg_right h' (env_pos he).le).trans (by unfold envelope; linarith)

/-- Hypotheses consumed by the induction. The stability implication is needed only
on a path where all denominator tests pass at *every real height*. -/
structure Estimates (d : Domain) (p : Tests) (L C : ℝ) : Prop where
  hL : 2 ≤ L
  hC : 0 ≤ C
  size : 8*C ≤ L
  pos : ∀ z, d.All z → 0 < p.ε z
  order : ∀ E ∈ d.I, ∀ t s, d.bottom ≤ t → t ≤ s → s ≤ d.top E →
    p.ε (point E s) ≤ p.ε (point E t)
  start : ∀ z, d.All z → d.top z.re ≤ z.im → p.Tight L z
  move : ∀ z w, d.Inside z → d.Inside w → ‖z-w‖ ≤ 3*d.step →
    p.Omega 1 z → p.Variation L z w
  dyson : ∀ E ∈ d.I, ∀ t, d.bottom ≤ t → t ≤ d.top E →
    (∀ s, t ≤ s → s ≤ d.top E →
      p.guard (point E s) ∧ p.U (point E s) ≤ p.envelope (point E s) ∧
        p.ρ (point E s) ≤ (1/L)^3 * p.ε (point E t)) →
    p.U (point E t) ≤ C * star p.B (point E t) ((1/L)^3 * p.ε (point E t))

variable {C : ℝ} (a : Estimates d p L C)
include a

theorem short (hz : d.Inside z) (hw : d.Inside w) (hr : ‖z-w‖ ≤ 3*d.step)
    (h : p.Tight L z) : p.Safe L w :=
  transport h a.hL (a.pos _ ⟨hw.1,hw.2.1⟩)
    (a.move z w hz hw hr (weaken (tight_safe h a.hL (a.pos _ ⟨hz.1,hz.2.1⟩)).1
      (a.pos _ ⟨hz.1,hz.2.1⟩)))

theorem close_node {E t : ℝ} (hE : E ∈ d.I) (ht : d.bottom ≤ t) (hu : t ≤ d.top E)
    (path : ∀ s, t ≤ s → s ≤ d.top E → p.Safe L (point E s))
    (ok : ¬ p.Fail L (point E t)) : p.Tight L (point E t) := by
  have hp (s : ℝ) (hs : t ≤ s) : 0 < p.ε (point E s) :=
    a.pos _ (by simp only [Domain.All,point_im,point_re]; exact ⟨hE,ht.trans hs⟩)
  have h := weaken (path t le_rfl hu).1 (hp t le_rfl)
  have hr := le_of_not_gt (fun he => ok (Or.inl ⟨h,he⟩))
  refine ⟨h.1, stable a.hL (hp t le_rfl) a.hC a.size (a.dyson E hE t ht hu ?_),
    hr, le_trans (le_of_not_gt (fun he => ok (Or.inr ⟨h,hr,he⟩)))
      (div_le_div_of_nonneg_left (hp t le_rfl).le (by norm_num) (le_max_left _ _))⟩
  intro s hs hs'
  obtain ⟨hg,hr'⟩ := path s hs hs'
  have hl : 0 < L := by linarith [a.hL]
  exact ⟨hg.1, by simpa using (weaken hg (hp s hs)).2.1,
    hr'.trans (mul_le_mul_of_nonneg_left (a.order E hE t s ht hs hs') (by positivity))⟩

theorem vertical {E : ℝ} (he : E ∈ d.I) (k : ℕ)
    (ok : ∀ j ≤ k, ¬ p.Fail L (point E (d.level E j))) :
    p.Tight L (point E (d.level E k)) ∧
    ∀ s, d.level E k ≤ s → s ≤ d.top E → p.Safe L (point E s) := by
  have hz (j : ℕ) := d.level_inside he j
  have hb (j : ℕ) : d.bottom ≤ d.level E j := le_max_left ..
  induction k with
  | zero =>
    rw [d.first he]
    have ha : d.All (point E (d.top E)) := by
      simpa [Domain.All] using And.intro he (d.rangeTop E he).1
    have h := a.start _ ha (by simp)
    refine ⟨h, fun s hs hs' => ?_⟩
    rw [le_antisymm hs' hs]
    exact tight_safe h a.hL (a.pos _ ha)
  | succ k ih =>
    obtain ⟨hi,old⟩ := ih (fun j hj => ok j (Nat.le_succ_of_le hj))
    have hpath (s : ℝ) (hs : d.level E (k+1) ≤ s) (hu : s ≤ d.top E) :
        p.Safe L (point E s) := by
      by_cases h : d.level E k ≤ s
      · exact old s h hu
      have hx : d.Inside (point E s) := by
        simp only [Domain.Inside,point_re,point_im]
        exact ⟨he,(hb _).trans hs,hu⟩
      apply short a (hz k) hx _ hi
      refine (point_dist ..).trans ?_
      rw [sub_self,abs_zero,zero_add,abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge h))]
      linarith [(d.gap E k).2,d.hd]
    have htop : d.level E (k+1) ≤ d.top E := by simpa using (hz (k+1)).2.2
    exact ⟨close_node a he (hb _) htop hpath (ok _ le_rfl),hpath⟩

theorem continuum {S : Finset ℝ} (hs : ∀ F ∈ S, F ∈ d.I)
    (net : ∀ E ∈ d.I, ∃ F ∈ S, |E-F| ≤ d.step)
    (ok : ∀ F ∈ S, ∀ j ≤ d.K, ¬ p.Fail L (point F (d.level F j))) :
    ∀ z, d.All z → p.Omega (1/2) z := by
  intro z hz
  by_cases ht : d.top z.re ≤ z.im
  · exact (tight_safe (a.start _ hz ht) a.hL (a.pos _ hz)).1
  have inside : d.Inside z := ⟨hz.1,hz.2,le_of_not_ge ht⟩
  obtain ⟨F,hF,hclose⟩ := net _ hz.1
  obtain ⟨k,hk,hnear⟩ := d.near inside (hs _ hF) hclose
  have node := (vertical a (hs _ hF) k (fun j hj => ok F hF j (hj.trans hk))).1
  exact (short a (d.level_inside (hs _ hF) k) inside hnear node).1
end Tests
end RandomLift.Continuation
