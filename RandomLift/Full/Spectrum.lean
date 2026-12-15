import RandomLift.Full.Consequences
import RandomLift.Walk

/-! The circular inner domain, the spectral enclosure, and the quantifier
over all normalised eigenvectors separated from the singular energies. -/
noncomputable section
open Matrix Finset
namespace RandomLift
open Continuation

def energies (D δ : ℝ) (S : Finset ℝ) : Set ℝ :=
  {E | -D ≤ E ∧ E ≤ D ∧ ∀ τ ∈ S, δ ≤ |E-τ|}

def cap (D E : ℝ) := Real.sqrt (4*D^2-E^2)
variable {D E F t : ℝ}

theorem cap_range (hd : 0 ≤ D) (he : |E| ≤ D) :
    D ≤ cap D E ∧ cap D E ≤ 2*D := by
  have hs : E^2 ≤ D^2 := by simpa using pow_le_pow_left₀ (abs_nonneg _) he 2
  exact ⟨(Real.le_sqrt hd (by nlinarith)).mpr (by nlinarith),
    Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [sq_nonneg E]⟩⟩

theorem cap_sq (he : |E| ≤ D) : (cap D E)^2 = 4*D^2-E^2 := by
  have hs : E^2 ≤ D^2 := by simpa using pow_le_pow_left₀ (abs_nonneg _) he 2
  exact Real.sq_sqrt (by nlinarith)

theorem cap_lipschitz (hd : 0 < D) (he : |E| ≤ D) (hf : |F| ≤ D) :
    |cap D E - cap D F| ≤ |E-F| := by
  have hx := (cap_range hd.le he).1
  have hy := (cap_range hd.le hf).1
  apply le_of_mul_le_mul_right _ (by linarith : 0 < cap D E + cap D F)
  have hs : (cap D E-cap D F)*(cap D E+cap D F) = (E-F)*(-(E+F)) := by
    linarith only [cap_sq he,cap_sq hf]
  calc
    _ = |(cap D E - cap D F)*(cap D E + cap D F)| := by
      rw [abs_mul,abs_of_nonneg (by linarith : 0 ≤ cap D E + cap D F)]
    _ = |E-F| * |E+F| := by rw [hs,abs_mul,abs_neg]
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [abs_add_le E F]) (abs_nonneg _)

def disk (D δ t h : ℝ) (S : Finset ℝ) (ht : 0 < t) (hD : t ≤ D) (hh : 0 < h) : Domain where
  I := energies D δ S
  D := D
  bottom := t
  top := cap D
  step := h
  hD := ht.le.trans hD
  hb := ht
  hd := hh
  rangeI := fun _ he => ⟨he.1,he.2.1⟩
  rangeTop := fun _ he =>
    let hu := cap_range (ht.le.trans hD) (abs_le.mpr ⟨he.1,he.2.1⟩)
    ⟨hD.trans hu.1,hu.2⟩
  lip := fun _ he _ hf => cap_lipschitz (ht.trans_le hD)
    (abs_le.mpr ⟨he.1,he.2.1⟩) (abs_le.mpr ⟨hf.1,hf.2.1⟩)

theorem cap_large {z : ℂ} (he : |z.re| ≤ D) (h : cap D z.re ≤ z.im) :
    2*D ≤ ‖z‖ := by
  have hp : 0 ≤ cap D z.re := Real.sqrt_nonneg _
  have hs := pow_le_pow_left₀ hp h 2
  rw [cap_sq he] at hs
  rw [Complex.norm_eq_sqrt_sq_add_sq]
  exact (Real.le_sqrt (by linarith [(abs_nonneg z.re).trans he]) (by positivity)).mpr
    (by linarith)

variable {V : Type*} [LinearOrder V] [Fintype V] {H : SimpleGraph V} [DecidableRel H.Adj]
  {N : ℕ} {ω : Lift H N} {u : V × Fin N → ℂ}

theorem spectrum_bound (he : adjacency ω *ᵥ u = (E:ℂ) • u)
    (hu : ∑ x, ‖u x‖^2 = 1) : |E| ≤ H.maxDegree := by
  have ha : ∃ x, 0 < ‖u x‖ := by
    by_contra! h
    have hz := Finset.sum_eq_zero (s := univ) (f := fun x => ‖u x‖^2)
      fun x _ => by dsimp only; rw [le_antisymm (h x) (norm_nonneg _),zero_pow (by decide : 2 ≠ 0)]
    linarith
  obtain ⟨x,hx⟩ := ha
  obtain ⟨y,_,hy⟩ := exists_max_image univ (fun x => ‖u x‖) ⟨x,mem_univ _⟩
  apply le_of_mul_le_mul_right _ (hx.trans_le (hy x (mem_univ _)))
  have hv := congrFun he y
  rw [adjacency,SimpleGraph.adjMatrix_mulVec_apply,Pi.smul_apply,smul_eq_mul] at hv
  calc
    _ = ‖(E:ℂ) * u y‖ := by rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    _ ≤ ∑ j ∈ (liftGraph ω).neighborFinset y, ‖u j‖ := by rw [← hv]; exact norm_sum_le ..
    _ ≤ ∑ _j ∈ (liftGraph ω).neighborFinset y, ‖u y‖ :=
      sum_le_sum (fun j _ => hy _ (mem_univ j))
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,SimpleGraph.card_neighborFinset_eq_degree,lift_degree]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (H.degree_le_maxDegree _)) (norm_nonneg _)

theorem separated_eigenvectors {g : Local.Regime N} {δ M : ℝ} {S : Finset ℝ}
    (hI : g.d.I = energies H.maxDegree δ S) (h : Local.Delocalized g ω M)
    (hδ : ∀ τ ∈ S, δ ≤ |E-τ|) (he : adjacency ω *ᵥ u = (E:ℂ) • u)
    (hu : ∑ x, ‖u x‖^2 = 1) (x : V × Fin N) :
    ‖u x‖ ≤ Real.sqrt (M+1) * Real.sqrt (g.L^g.b) / Real.sqrt N := by
  obtain ⟨hl,hr⟩ := abs_le.mp (spectrum_bound he hu)
  exact h E (by rw [hI]; exact ⟨hl,hr,hδ⟩) u he hu x

end RandomLift
