import RandomLift.Budget
import Mathlib.Data.Finset.Prod

/-! A finite mesh on a possibly disconnected real set, and vertical lists.
There is no closedness assumption on the admissible energies. -/
noncomputable section
open Finset
namespace RandomLift.Continuation

def point (E t : ℝ) : ℂ := E + t * Complex.I
@[simp] theorem point_re (E t : ℝ) : (point E t).re = E := by simp [point]
@[simp] theorem point_im (E t : ℝ) : (point E t).im = t := by simp [point]

theorem point_dist (E t F s : ℝ) : ‖point E t - point F s‖ ≤ |E-F| + |t-s| := by
  have h : point E t - point F s = ((E-F : ℝ) : ℂ) + ((t-s : ℝ) : ℂ) * Complex.I := by
    unfold point
    push_cast
    ring
  rw [h]
  refine (norm_add_le _ _).trans ?_
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one, le_refl]

structure Domain where
  I : Set ℝ
  D : ℝ
  bottom : ℝ
  top : ℝ → ℝ
  step : ℝ
  hD : 0 ≤ D
  hb : 0 < bottom
  hd : 0 < step
  rangeI : ∀ E ∈ I, -D ≤ E ∧ E ≤ D
  rangeTop : ∀ E ∈ I, bottom ≤ top E ∧ top E ≤ 2*D
  lip : ∀ E ∈ I, ∀ F ∈ I, |top E - top F| ≤ |E-F|

namespace Domain
variable (d : Domain)
def Inside (z : ℂ) := z.re ∈ d.I ∧ d.bottom ≤ z.im ∧ z.im ≤ d.top z.re
def All (z : ℂ) := z.re ∈ d.I ∧ d.bottom ≤ z.im
def K := ⌈2*d.D/d.step⌉₊
def bucket (E : ℝ) := ⌊(E+d.D)/d.step⌋₊
def level (E : ℝ) (k : ℕ) := max d.bottom (d.top E - k*d.step)

theorem bucket_spec {E : ℝ} (he : E ∈ d.I) :
    d.bucket E ≤ d.K ∧ (d.bucket E : ℝ)*d.step ≤ E+d.D ∧
    E+d.D < ((d.bucket E : ℝ)+1)*d.step := by
  have hr := d.rangeI E he
  have h : 0 ≤ (E+d.D)/d.step := div_nonneg (by linarith) d.hd.le
  have hl : (d.bucket E : ℝ) ≤ (E+d.D)/d.step := Nat.floor_le h
  refine ⟨?_, (le_div_iff₀ d.hd).mp hl, (div_lt_iff₀ d.hd).mp (Nat.lt_floor_add_one _)⟩
  have hu : (d.bucket E : ℝ) ≤ (d.K : ℝ) :=
    hl.trans ((div_le_div_of_nonneg_right (by linarith : E+d.D ≤ 2*d.D)
      d.hd.le).trans (Nat.le_ceil _))
  exact_mod_cast hu

theorem energy_net :
    ∃ S : Finset ℝ, S.card ≤ d.K+1 ∧ (∀ F ∈ S, F ∈ d.I) ∧
        ∀ E ∈ d.I, ∃ F ∈ S, |E-F| ≤ d.step := by
  classical
  let valid (k : ℕ) := ∃ E ∈ d.I, d.bucket E = k
  let pick (k : ℕ) := if h : valid k then h.choose else 0
  let T := (range (d.K+1)).filter valid
  have hp (k : ℕ) (hk : k ∈ T) : pick k ∈ d.I ∧ d.bucket (pick k) = k := by
    have h : valid k := (mem_filter.mp hk).2
    simp only [pick, dif_pos h]
    exact h.choose_spec
  refine ⟨T.image pick, card_image_le.trans ((card_filter_le ..).trans
    (card_range _).le), ?_, ?_⟩
  · intro F hF
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hF
    exact (hp k hk).1
  intro E he
  obtain ⟨hk, h₁, h₂⟩ := d.bucket_spec he
  have ht : d.bucket E ∈ T := mem_filter.mpr
    ⟨mem_range.mpr (Nat.lt_succ_of_le hk), E, he, rfl⟩
  refine ⟨_, mem_image_of_mem pick ht, ?_⟩
  obtain ⟨hf, heq⟩ := hp _ ht
  have h := (d.bucket_spec hf).2
  rw [heq] at h
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem first {E : ℝ} (he : E ∈ d.I) : d.level E 0 = d.top E := by
  simp [level, max_eq_right (d.rangeTop E he).1]

theorem last {E : ℝ} (he : E ∈ d.I) : d.level E d.K = d.bottom := by
  have h : 2*d.D ≤ (d.K : ℝ)*d.step := (div_le_iff₀ d.hd).mp (Nat.le_ceil _)
  exact max_eq_left (by linarith [(d.rangeTop E he).2, d.hb])

theorem level_inside {E : ℝ} (he : E ∈ d.I) (k : ℕ) :
    d.Inside (point E (d.level E k)) := by
  simp only [Inside, point_re, point_im]
  exact ⟨he, le_max_left .., max_le (d.rangeTop E he).1
    (sub_le_self _ (mul_nonneg (Nat.cast_nonneg _) d.hd.le))⟩

theorem gap (E : ℝ) (k : ℕ) :
    d.level E (k+1) ≤ d.level E k ∧ d.level E k ≤ d.level E (k+1) + d.step := by
  unfold level
  push_cast
  constructor
  · exact max_le_max le_rfl (by linarith [d.hd])
  · exact max_le (by linarith [le_max_left d.bottom (d.top E - (k+1:ℝ)*d.step), d.hd])
      (by linarith [le_max_right d.bottom (d.top E - (k+1:ℝ)*d.step)])

theorem cover {E : ℝ} (he : E ∈ d.I) {t : ℝ} (hl : d.bottom ≤ t) (hu : t ≤ d.top E) :
    ∃ k ≤ d.K, |d.level E k - t| ≤ d.step := by
  suffices ∀ j : ℕ, d.level E j ≤ t → ∃ k ≤ j, |d.level E k - t| ≤ d.step by
    exact this d.K ((d.last he).le.trans hl)
  intro j
  induction j with
  | zero =>
    intro h
    refine ⟨0, le_rfl, ?_⟩
    rw [le_antisymm h (by rwa [d.first he]), sub_self, abs_zero]
    exact d.hd.le
  | succ j ih =>
    intro h
    by_cases hj : d.level E j ≤ t
    · obtain ⟨k,hk,ht⟩ := ih hj
      exact ⟨k, Nat.le_succ_of_le hk, ht⟩
    exact ⟨j, Nat.le_succ _, abs_le.mpr
      ⟨by linarith [d.hd], by linarith [(d.gap E j).2]⟩⟩

theorem near {z : ℂ} (hz : d.Inside z) {F : ℝ} (hf : F ∈ d.I)
    (h : |z.re-F| ≤ d.step) :
    ∃ k ≤ d.K, ‖point F (d.level F k) - z‖ ≤ 3*d.step := by
  let t := min z.im (d.top F)
  obtain ⟨k,hk,ht⟩ := d.cover hf (le_min hz.2.1 (d.rangeTop F hf).1) (min_le_right ..)
  have hd : |d.top z.re - d.top F| ≤ d.step := (d.lip _ hz.1 _ hf).trans h
  have hx : z.im - d.step ≤ t := le_min (by linarith [d.hd])
    (by linarith [hz.2.2, (abs_le.mp hd).2])
  have hy : t ≤ z.im := min_le_left ..
  have heq : point z.re z.im = z := Complex.re_add_im _
  refine ⟨k,hk,?_⟩
  have hh := point_dist F (d.level F k) z.re z.im
  rw [heq, abs_sub_comm F] at hh
  refine hh.trans ?_
  have hb : |d.level F k - z.im| ≤ 2*d.step := by
    change |d.level F k - t| ≤ d.step at ht
    exact abs_le.mpr ⟨by linarith [(abs_le.mp ht).1], by linarith [(abs_le.mp ht).2]⟩
  linarith
end Domain
end RandomLift.Continuation
