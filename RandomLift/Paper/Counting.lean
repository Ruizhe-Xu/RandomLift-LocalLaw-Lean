import RandomLift.Paper.Asymptotic

/-! The cost of splitting a bad pair into a walk index and a vector
of counts. Both orientations are recorded for every positive edge. -/
noncomputable section
namespace RandomLift.Local
variable {V : Type} [Fintype V] {N : ℕ}

/-- Any union of this form can be paid for by a single shifted exponent. -/
theorem count_cost {K : Type} [Fintype K] {p q : ℕ} (hN : 1 ≤ N)
    (h : 8*(Fintype.card V)^2*2^p ≤ N)
    (hk : Fintype.card K ≤ 4*N*(N+1)^p) :
    (Fintype.card (Site V N × Site V N × K) : ℝ) *
      ((1/(N:ℝ)^(q+6+p))/(1/2)) ≤ oneError N q := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast hN
  have ht : Fintype.card (Site V N × Site V N × K) * 2 ≤ N^(4+p) := by
    simp only [Site,Fintype.card_prod,Fintype.card_fin]
    have hh := hk.trans (Nat.mul_le_mul_left (4*N)
      (Nat.pow_le_pow_left (by omega : N+1 ≤ 2*N) p))
    calc
      _ ≤ Fintype.card V*N*(Fintype.card V*N*(4*N*(2*N)^p))*2 := by gcongr
      _ = (8*(Fintype.card V)^2*2^p) * (N^3*N^p) := by rw [mul_pow]; ring
      _ ≤ N * (N^3*N^p) := Nat.mul_le_mul_right _ h
      _ = _ := by rw [pow_add]; ring
  have ht' : (Fintype.card (Site V N × Site V N × K) : ℝ) * 2 ≤ (N:ℝ)^(4+p) :=
    by exact_mod_cast ht
  unfold oneError
  rw [show q+6+p=q+2+(4+p) by omega,pow_add _ (q+2) (4+p)]
  have h1 : 0 < (N:ℝ)^(4+p) := by positivity
  have h2 : 0 < (N:ℝ)^(q+2) := by positivity
  field_simp
  rw [div_le_div_iff₀ (mul_pos h2 h1) h2]
  simp only [Site, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul] at ht'
  linarith only [mul_le_mul_of_nonneg_right ht' h2.le]
end RandomLift.Local
