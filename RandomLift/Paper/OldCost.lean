import RandomLift.Paper.SlotCost

/-! Quantitative estimates for the two old-shell inversions and the
transition from the block approximation to the exact exterior. -/

noncomputable section
namespace RandomLift.Green

variable {K L e m n A B C D v ρ t φ : ℝ}

/-- All constants here are independent of the size of the lift. -/
structure OldConstants (K A B C D t v : ℝ) : Prop where
  one : 1 ≤ K
  ideal : A ≤ K
  edge : B ≤ K
  compare : C ≤ K
  inverse : 2*D + 2*t ≤ K
  oldError : 2*D^2*C + 1 + 2*v ≤ K
  terminal : 2*B^2*(2*D^2*C+1) ≤ K

theorem old_cost (h : OldConstants K A B C D t v)
    (_ha : 0 ≤ A) (hb : 0 ≤ B) (hc : 0 ≤ C) (hd : 0 ≤ D) (ht : 0 ≤ t)
    (hv : 0 ≤ v) (he : 0 < e) (hr : 0 ≤ ρ) (hr' : ρ ≤ e)
    (hl : 1024*K^10 ≤ L) (hm : 1 ≤ m) (hn : 0 ≤ n) (hg : m^3*e ≤ K/L^2)
    (hg' : n*e ≤ K/L^2) (hf : 0 ≤ φ) (hf' : φ ≤ 4*e/L^5) :
    let r := 2*D^2*(C*e) + ρ
    let U := 2*D + 2*t
    D*n*(C*e) ≤ 1/2 ∧ B*m*r ≤ 1/2 ∧ 2*B^2*r ≤ K*e ∧
    m*r + 2*(v*e) ≤ K*m*e ∧ U*φ ≤ 1/2 ∧ 2*U^2*φ ≤ K*e/L^2 ∧
    2*A*((m*r + 2*(v*e)) + 2*U^2*φ) ≤ 1/2 := by
  let r := 2*D^2*(C*e) + ρ
  let U := 2*D + 2*t
  have hk := h.one
  have hK := zero_lt_one.trans_le hk
  have hL : 2 ≤ L := by linarith [one_le_pow₀ hk (n:=10)]
  have hl' : 1 ≤ L := by linarith
  have hp : 0 < L := by linarith
  have hM := zero_lt_one.trans_le hm
  have hμ : m*e ≤ K/L^2 :=
    (mul_le_mul_of_nonneg_right (le_self_pow₀ hm (by decide : 3 ≠ 0)) he.le).trans hg
  have h₀ : 4*K^2*(K/L^2) ≤ 1/2 := by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    linarith only [hl,pow_le_pow_right₀ hk (by decide : 3 ≤ 10),
      le_self_pow₀ hl' (by decide : 2 ≠ 0), one_le_pow₀ hk (n:=3)]
  have hu : U ≤ K := h.inverse
  have hd' : D ≤ K := by linarith [h.inverse]
  have hU : 0 ≤ U := by dsimp [U]; positivity
  have hR : 0 ≤ r := by dsimp [r]; positivity
  have hR' : r ≤ (2*D^2*C + 1)*e := by dsimp [r]; linarith
  have hE : m*r + 2*(v*e) ≤ K*m*e := by
    calc
      _ ≤ m*((2*D^2*C + 1)*e) + 2*(v*e)*m :=
        add_le_add (by gcongr) (le_mul_of_one_le_right (by positivity) hm)
      _ = (2*D^2*C + 1 + 2*v)*m*e := by ring
      _ ≤ _ := by gcongr; exact h.oldError
  have hF : 2*U^2*φ ≤ K*e/L^2 := by
    calc
      _ ≤ 2*K^2*(4*e/L^5) := by gcongr
      _ = (8*K)*(K*e)/L^5 := by ring
      _ ≤ L^3*(K*e)/L^5 := by
        have hh : 8*K ≤ L^3 := by
          linarith only [hl, le_self_pow₀ hk (by decide : 10 ≠ 0),
            le_self_pow₀ hl' (by decide : 3 ≠ 0), hk]
        gcongr
      _ = _ := by field_simp; ring
  have hF' : 2*U^2*φ ≤ K*m*e := hF.trans
    ((div_le_self (by positivity) (one_le_pow₀ hl')).trans
    (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hK.le hm) he.le))
  refine ⟨?_,?_,?_,hE,?_,hF,?_⟩
  · calc
      _ = D*C*(n*e) := by ring
      _ ≤ K*K*(K/L^2) := by have hC := h.compare; gcongr
      _ ≤ _ := by linarith [show 0 ≤ K^2*(K/L^2) by positivity]
  · calc
      _ ≤ B*(m*r + 2*(v*e)) := by rw [mul_assoc]; gcongr; exact le_add_of_nonneg_right (by positivity)
      _ ≤ K*(K*m*e) := by have hB := h.edge; gcongr
      _ = K^2*(m*e) := by ring
      _ ≤ K^2*(K/L^2) := by gcongr
      _ ≤ _ := by linarith [show 0 ≤ K^2*(K/L^2) by positivity]
  · calc
      _ ≤ 2*B^2*((2*D^2*C + 1)*e) := by gcongr
      _ = 2*B^2*(2*D^2*C + 1)*e := by ring
      _ ≤ _ := by gcongr; exact h.terminal
  · calc
      _ ≤ K*(4*e/L^5) := by gcongr
      _ ≤ K*(4*e/L^2) := by gcongr <;> first | exact hl' | norm_num
      _ = 4*K*(e/L^2) := by ring
      _ ≤ 4*K^2*(m*e) := by
        apply mul_le_mul (by gcongr; exact le_self_pow₀ hk (by decide))
          ((div_le_self he.le (one_le_pow₀ hl')).trans (le_mul_of_one_le_left he.le hm))
          (by positivity) (by positivity)
      _ ≤ _ := (mul_le_mul_of_nonneg_left hμ (by positivity)).trans h₀
  · calc
      _ ≤ 2*K*(K*m*e + K*m*e) := by have hA := h.ideal; gcongr
      _ = 4*K^2*(m*e) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left hμ (by positivity)).trans h₀

end RandomLift.Green
end

