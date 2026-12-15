import RandomLift.Full.Compressed

/-! Isolated terminal sites and two-site blocks give an ideal reference
matrix with explicit inverse coefficients. -/
noncomputable section
open Matrix
namespace RandomLift.Boundary
variable {ν ι D : Type*} [DecidableEq ν]

def IdealPins.from_match {M : Matrix ν ν ℂ} {f : ι → ν} {q : ι → ℂ} {B : ℝ}
    (l : ι ⊕ D × Bool ≃ ν) (hf : ∀ i, l (.inl i) = f i) (d : ν → ℂ)
    (hp : ∀ i, d (f i) * q i = 1) (hB : 0 ≤ B) (hQ : ∀ i, ‖q i‖ ≤ B)
    (hpins : ∀ i j, M (f i) j = if f i = j then d (f i) else 0)
    (hedge : ∀ i b j, M (l (.inr (i,b))) j =
      (if l (.inr (i,b)) = j then d (l (.inr (i,b))) else 0) +
      (if l (.inr (i,!b)) = j then 1 else 0))
    (hn : ∀ i b, let x := l (.inr (i,b)); let y := l (.inr (i,!b))
      d x*d y - 1 ≠ 0 ∧ ‖d y / (d x*d y - 1)‖ ≤ B ∧ ‖1/(d x*d y - 1)‖ ≤ B) :
    IdealPins M f q B := by
  let π : Equiv.Perm (ι ⊕ D × Bool) :=
    Equiv.sumCongr (Equiv.refl _) (Equiv.prodCongr (Equiv.refl _) ⟨Bool.not,Bool.not,Bool.not_not,Bool.not_not⟩)
  let e := (l.symm.trans π).trans l
  let w := fun i => Sum.elim (fun _ : ι => (0:ℂ)) (fun _ => 1) (l.symm i)
  have wp (i : ι) : w (f i) = 0 := by rw [← hf]; simp [w]
  have we (i : D) (b : Bool) : w (l (.inr (i,b))) = 1 := by simp [w]
  have ep (i : ι) : e (f i) = f i := by rw [← hf]; simp [e,π]
  have ee (i : D) (b : Bool) : e (l (.inr (i,b))) = l (.inr (i,!b)) := by simp [e,π]
  have cases' {P : ν → Prop} (hi : ∀ i, P (f i)) (he : ∀ i b, P (l (.inr (i,b)))) : ∀ i, P i := by
    intro x
    obtain ⟨i | ⟨i,b⟩,rfl⟩ := l.surjective x
    · rw [hf]; exact hi i
    · exact he i b
  have hd (i : ι) : d (f i) ≠ 0 := left_ne_zero_of_mul_eq_one (hp i)
  refine ⟨d,w,e,hB,?_,?_,?_,?_,?_,?_,wp,hp⟩
  · apply cases'
    · intro i j
      simp [wp,hpins]
    · intro i b j
      rw [we,ee,hedge]
  · unfold Function.Involutive
    apply cases'
    · intro i; rw [ep,ep]
    · intro i b; rw [ee,ee,Bool.not_not]
  · apply cases'
    · intro i; rw [ep]
    · intro i b; rw [we,ee,we]
  · apply cases'
    · intro i; simp [ep,wp,hd]
    · intro i b; simpa only [ee,we,one_pow] using (hn i b).1
  · apply cases'
    · intro i
      have he : d (f i) / (d (f i)*d (f i)) = q i := by
        rw [div_eq_iff (mul_ne_zero (hd i) (hd i))]
        calc
          _ = d (f i) * (d (f i) * q i) := by rw [hp,mul_one]
          _ = _ := by ring
      simpa [ep,wp,he] using hQ i
    · intro i b; simpa only [ee,we,one_pow] using (hn i b).2.1
  · apply cases'
    · intro i; simpa [wp] using hB
    · intro i b; simpa only [ee,we,one_pow] using (hn i b).2.2

end RandomLift.Boundary

