import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Error functions of §3 and the scalar estimates used by continuation. -/
noncomputable section
open Finset
namespace RandomLift

/-- Maximum with the empty-family convention in F.spectral. -/
def max₀ {ι : Type*} (s : Finset ι) (f : ι → ℝ) : ℝ :=
  (insert 0 (s.image f)).max' (by simp)

theorem max₀_nonneg {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    0 ≤ max₀ s f := Finset.le_max' _ _ (Finset.mem_insert_self ..)

theorem le_max₀ {ι : Type*} {s : Finset ι} (f : ι → ℝ) {i : ι}
    (hi : i ∈ s) : f i ≤ max₀ s f :=
  Finset.le_max' _ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem f hi))

theorem max₀_le {ι : Type*} {s : Finset ι} {f : ι → ℝ} {b : ℝ}
    (hb : 0 ≤ b) (hf : ∀ i ∈ s, f i ≤ b) : max₀ s f ≤ b := by
  apply Finset.max'_le
  intro y hy
  rcases Finset.mem_insert.mp hy with h | h
  · exact h ▸ hb
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
  exact hf i hi

namespace Scale
def cutoff (n a : ℝ) : ℝ := n ^ (-1 / (1 + a))
def correction (n a d : ℝ) : ℝ := (1 / n) / (cutoff n a + d) ^ a
def amp (u a d : ℝ) : ℝ := u / (u + d) ^ a

/-- The two exceptional sets are independent finite sets of real energies. -/
structure Bands where
  edges : Finset ℝ
  cusps : Finset ℝ

def raw (B : Bands) (z : ℂ) (n s tail : ℝ) : ℝ :=
  tail + Real.sqrt (s/n) + 1/n +
    max₀ B.edges (fun τ => correction n (1/2) ‖z - τ‖) +
    max₀ B.cusps (fun τ => correction n (2/3) ‖z - τ‖)

def star (B : Bands) (z : ℂ) (u : ℝ) : ℝ :=
  u + max₀ B.edges (fun τ => amp u (1/2) ‖z - τ‖) +
    max₀ B.cusps (fun τ => amp u (2/3) ‖z - τ‖)

def epsilon (B : Bands) (z : ℂ) (N : ℕ) (L : ℝ) (a : ℕ) (s tail : ℝ) : ℝ :=
  L ^ (3*a) * raw B z (N*z.im) s tail

def phi (L : ℝ) (a : ℕ) (s n u v : ℝ) : ℝ :=
  L ^ (a+1) * Real.sqrt ((s+v+u)/n)

variable {u a n d θ : ℝ}

theorem cutoff_pos (hn : 0 < n) (a : ℝ) : 0 < cutoff n a :=
  Real.rpow_pos_of_pos hn _

theorem cutoff_eq (hn : 0 < n) (ha : 0 ≤ a) :
    cutoff n a * (cutoff n a) ^ a = 1 / n := by
  have hu := cutoff_pos hn a
  calc
    _ = (cutoff n a) ^ (1 + a) := by rw [Real.rpow_add hu, Real.rpow_one]
    _ = n ^ ((-1 / (1 + a)) * (1 + a)) := (Real.rpow_mul hn.le _ _).symm
    _ = _ := by rw [div_mul_cancel₀ _ (by positivity : 1 + a ≠ 0), Real.rpow_neg_one, one_div]

theorem correction_le (hn : 0 < n) (ha : 0 ≤ a) (hd : 0 ≤ d) :
    correction n a d ≤ cutoff n a := by
  have hu := cutoff_pos hn a
  unfold correction
  apply (div_le_iff₀ (Real.rpow_pos_of_pos (by positivity) _)).2
  rw [← cutoff_eq hn ha]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hu.le (by linarith) ha) hu.le

theorem pow_double (ha : a ≤ 1) {x : ℝ} (hx : 0 < x) :
    (2*x) ^ a ≤ 2 * x ^ a := by
  rw [Real.mul_rpow (by norm_num) hx.le]
  have h : (2:ℝ)^a ≤ 2 := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) ha
  exact mul_le_mul_of_nonneg_right h (Real.rpow_pos_of_pos hx _).le

/-- P.cross. A single crossover estimate for both singularity exponents. -/
theorem cross (hn : 0 < n) (ha : 0 ≤ a) (ha' : a ≤ 1) (hd : 0 ≤ d)
    (hu : 0 < u) (hc : correction n a d ≤ u) :
    (1 / n) / (u + d) ^ a ≤ 4 * correction n a d := by
  have ht := cutoff_pos hn a
  have h : cutoff n a + d ≤ 4 * (u + d) := by
    by_cases h : cutoff n a ≤ d
    · linarith
    have hpow := (Real.rpow_le_rpow (by positivity : 0 ≤ cutoff n a + d)
      (by linarith : cutoff n a + d ≤ 2 * cutoff n a) ha).trans (pow_double ha' ht)
    have hx := (div_le_iff₀ (Real.rpow_pos_of_pos (by positivity : 0 < cutoff n a + d) a)).mp hc
    rw [← cutoff_eq hn ha] at hx
    have ht2 : cutoff n a ≤ 2 * u := by
      apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos ht a)
      exact hx.trans ((mul_le_mul_of_nonneg_left hpow hu.le).trans_eq (by ring))
    linarith
  have hpow : (cutoff n a + d)^a ≤ 4 * (u+d)^a := by
    apply (Real.rpow_le_rpow (by positivity) h ha).trans
    rw [Real.mul_rpow (by norm_num) (by positivity)]
    exact mul_le_mul_of_nonneg_right
      (by simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 4) ha')
      (by positivity)
  unfold correction
  rw [← mul_div_assoc]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  calc
    _ ≤ (1/n) * (4 * (u+d)^a) := mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = _ := by ring

theorem amp_le_pow (hu : 0 < u) (ha : 0 ≤ a) (hd : 0 ≤ d) :
    amp u a d ≤ u ^ (1-a) := by
  rw [Real.rpow_sub hu, Real.rpow_one]
  exact div_le_div_of_nonneg_left hu.le (Real.rpow_pos_of_pos hu _)
      (Real.rpow_le_rpow hu.le (by linarith) ha)

theorem star_lower (B : Bands) (z : ℂ) (u : ℝ) : u ≤ star B z u :=
  (le_add_of_nonneg_right (max₀_nonneg _ _)).trans (le_add_of_nonneg_right (max₀_nonneg _ _))

theorem star_upper (B : Bands) (z : ℂ) (hu : 0 < u) (hu' : u ≤ 1) :
    star B z u ≤ 3 * u ^ (1/3 : ℝ) := by
  have h₁ : u ≤ u ^ (1/3:ℝ) := by
    simpa using Real.rpow_le_rpow_of_exponent_ge hu hu' (by norm_num : (1/3:ℝ) ≤ 1)
  have h₂ (S : Finset ℝ) (b : ℝ) (hb : 0 ≤ b) (hb' : b ≤ 2/3) :
      max₀ S (fun τ => amp u b ‖z - τ‖) ≤ u ^ (1/3:ℝ) := by
    apply max₀_le (by positivity)
    intro τ _
    exact (amp_le_pow hu hb (norm_nonneg _)).trans
      (Real.rpow_le_rpow_of_exponent_ge hu hu' (by linarith))
  unfold star
  linarith [h₂ B.edges (1/2) (by norm_num) (by norm_num),
    h₂ B.cusps (2/3) (by norm_num) (by norm_num)]

/-- C.stable. A residual gain θ improves the stability scale by at least θ^(1/3). -/
theorem amp_gain (hu : 0 < u) (ht : 0 < θ) (ht' : θ ≤ 1)
    (ha : 0 ≤ a) (ha' : a ≤ 2/3) (hd : 0 ≤ d) :
    amp (θ*u) a d ≤ θ ^ (1/3 : ℝ) * amp u a d := by
  have h : θ * (u + d) ≤ θ * u + d := by nlinarith
  calc
    _ ≤ θ*u / (θ * (u+d))^a :=
      div_le_div_of_nonneg_left (by positivity) (by positivity)
        (Real.rpow_le_rpow (by positivity) h ha)
    _ = θ ^ (1-a) * amp u a d := by
      unfold amp
      rw [Real.rpow_sub ht, Real.rpow_one, Real.mul_rpow ht.le (by positivity)]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_ge ht ht' (by linarith)) (by unfold amp; positivity)

theorem cube_gain {L : ℝ} (hL : 0 < L) :
    ((1/L)^3) ^ (1/3:ℝ) = 1/L := by
  rw [one_div (3:ℝ)]
  exact Real.pow_rpow_inv_natCast (by positivity) (by decide : (3:ℕ) ≠ 0)

end Scale
end RandomLift
