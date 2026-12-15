import RandomLift.Full.Diagonal

/-!
# Detection for collar sampling

The auxiliary space consists of independent draws, one coordinate per
donor. A row of coefficients can select any one group and take its mean.
The legal ordered arrays are conditioned only after all tests are estimated.
-/

noncomputable section
open Finset Real
namespace RandomLift.Sampling

variable {ι α γ Ω Γ : Type*}
  [Fintype ι] [DecidableEq ι] [Fintype α] [Nonempty α] [DecidableEq α] [Fintype γ]

omit [DecidableEq α] in
theorem signed_tail (X : ι → α → ℂ) (c : ι → ℂ) (b : ι → ℝ)
    {d t : ℝ} (ht : 0 < t) (hD : 0 < ∑ j, ‖c j‖^2 * (b j)^2)
    (hb : ∀ j i, ‖X j i‖ ≤ b j)
    (hd : ‖∑ j, c j * avg univ (X j)‖ ≤ d) :
    prob ((univ : Finset (ι → α)).filter fun x =>
      t + d < ‖∑ j, c j * X j (x j)‖) ≤
        4 * exp (-(t^2)/(4 * ∑ j, ‖c j‖^2 * (b j)^2)) := by
  refine le_trans ?_ (hoeffding_uniform X c b ht hD hb)
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro x hx
  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
  simp_rw [mul_sub,sum_sub_distrib]
  exact norm_shift _ _ hd (mem_filter.mp hx).2

/-- Data of the three tests for a fixed violating graph. B denotes a failed
geometric test and Z is the squared off-block energy, normalized so that
Z ≤ 1 is sufficient. D is the legal set, A the ordered accepted arrays. -/
structure CollarTests (ι α γ : Type*) [Fintype ι] [DecidableEq ι] [Fintype α]
    [Fintype γ] where
  A : Finset (ι → α)
  D : Finset (ι → α)
  B : Finset (ι → α)
  Z : (ι → α) → ℝ
  X : ι → α → ℂ
  c : γ → ι → ℂ
  b : ι → ℝ
  t : ℝ
  d : ℝ
  legal : A ⊆ D
  success : ∀ x, x ∉ B → Z x ≤ 1 → (∀ g, ‖∑ j, c g j * X j (x j)‖ ≤ t+d) → x ∈ A
  nonneg : ∀ x, 0 ≤ Z x
  positive : 0 < t
  width : ∀ g, 0 < ∑ j, ‖c g j‖^2 * (b j)^2
  bound : ∀ j i, ‖X j i‖ ≤ b j
  bias : ∀ g, ‖∑ j, c g j * avg univ (X j)‖ ≤ d
  budget : prob B + avg univ Z +
    (∑ g, 4 * exp (-(t^2)/(4 * ∑ j, ‖c g j‖^2 * (b j)^2))) ≤ 1/2

omit [DecidableEq α] in
/-- G.detect, auxiliary law. The interaction and geometric errors are
explicit. The signed-mean error is proved here by concentration. -/
theorem CollarTests.auxiliary (T : CollarTests ι α γ) : 1/2 ≤ prob T.A := by
  classical
  let U := (univ : Finset (ι → α))
  let fail := fun g => U.filter fun x => T.t + T.d < ‖∑ j, T.c g j * T.X j (x j)‖
  let Q := U.filter fun x => 1 < T.Z x
  let e := fun g => 4 * exp (-(T.t^2)/(4 * ∑ j, ‖T.c g j‖^2 * (T.b j)^2))
  have hv : U ⊆ T.A ∪ T.B ∪ Q ∪ univ.biUnion fail := by
    intro x hx
    by_contra h
    simp only [mem_union,not_or] at h
    have hz : T.Z x ≤ 1 := le_of_not_gt (fun hx' => h.1.2 (mem_filter.mpr ⟨hx,hx'⟩))
    apply h.1.1.1
    apply T.success x h.1.1.2 hz
    intro g
    exact le_of_not_gt fun h' => h.2 (mem_biUnion.mpr ⟨g,mem_univ _,mem_filter.mpr ⟨hx,h'⟩⟩)
  have hcard : U.card ≤ T.A.card + T.B.card + Q.card + ∑ g, (fail g).card :=
    (card_le_card hv).trans ((card_union_le _ _).trans
      (add_le_add ((card_union_le _ _).trans
        (add_le_add (card_union_le _ _) (le_refl Q.card))) card_biUnion_le))
  let n := (Fintype.card (ι → α) : ℝ)
  have hn : 0 < n := by unfold n; exact_mod_cast Fintype.card_pos
  have hF : (∑ g, ((fail g).card : ℝ)) ≤ (∑ g, e g) * n := by
    rw [sum_mul]
    exact sum_le_sum fun g _ => (div_le_iff₀ hn).mp
      (signed_tail T.X (T.c g) T.b T.positive (T.width g) T.bound (T.bias g))
  have hQ : (Q.card : ℝ) ≤ avg univ T.Z * n := by
    apply (div_le_iff₀ hn).mp
    have hm := markov U T.Z (fun x => 1 < T.Z x) zero_lt_one
      (fun x _ => T.nonneg x) (fun _ _ h => h.le)
    simpa [Q,U,n,div_one] using hm
  have hh : n ≤ T.A.card + (T.B.card : ℝ) + Q.card + ∑ g, ((fail g).card : ℝ) := by
    unfold U at hcard
    rw [card_univ] at hcard
    unfold n
    exact_mod_cast hcard
  have hs : (T.B.card : ℝ)/n + avg univ T.Z + (∑ g, e g) ≤ 1/2 := T.budget
  have hs' := mul_le_mul_of_nonneg_right hs hn.le
  rw [add_mul,add_mul,div_mul_cancel₀ _ hn.ne'] at hs'
  exact (le_div_iff₀ hn).mpr (by linarith only [hs',hh,hQ,hF])

omit [DecidableEq α] in
/-- Conditioning on legality increases the probability of acceptance. -/
theorem CollarTests.conditioned (T : CollarTests ι α γ) :
    1/2 ≤ (T.A.card : ℝ) / T.D.card := by
  have h := T.auxiliary
  have hn : 0 < (Fintype.card (ι → α) : ℝ) := by exact_mod_cast Fintype.card_pos
  have h' := (le_div_iff₀ hn).mp h
  have ha : (T.A.card : ℝ) ≤ T.D.card := by exact_mod_cast card_le_card T.legal
  have hd : (T.D.card : ℝ) ≤ Fintype.card (ι → α) := by exact_mod_cast card_le_univ T.D
  exact (le_div_iff₀ (by linarith : 0 < (T.D.card : ℝ))).mpr (by linarith)

omit [DecidableEq α] in
/-- G.detect in the form required by S.transfer. The draw identity only
specifies the ordered legal sampling law, with no bound on accepted mass. -/
theorem green_detect [DecidableEq Γ] (g : Ω → Γ) (J : Finset Γ)
    (C : Finset Ω) (w : Ω → ℝ) (T : ∀ a ∈ J, CollarTests ι α γ)
    (draw : ∀ a (ha : a ∈ J), ((T a ha).A.card : ℝ) / (T a ha).D.card =
        ∑ x ∈ fiber g a C, w x) :
    ∀ a ∈ J, 1/2 ≤ ∑ x ∈ fiber g a C, w x := by
  intro a ha
  rw [← draw a ha]
  exact (T a ha).conditioned


/-- G.draw. Push forward a uniform ordered legal sample along the map
forgetting within-group order. A grouped outcome of multiplicity M has
weight M divided by the number of legal arrays. -/
theorem ordered_draw {A : Type*} [DecidableEq Ω] [DecidableEq Γ]
    (g : Ω → Γ) (a : Γ) (C : Finset Ω) (w : Ω → ℝ) (forget : A → Ω)
    (D E : Finset A)
    (legal : ∀ y, y ∈ E ↔ y ∈ D ∧ forget y ∈ fiber g a C)
    (hw : ∀ x ∈ fiber g a C, w x = ((fiber forget x D).card : ℝ) / D.card) :
    (E.card : ℝ) / D.card = ∑ x ∈ fiber g a C, w x := by
  have hmap : ∀ y ∈ E, forget y ∈ fiber g a C := fun y hy => ((legal y).mp hy).2
  have hf (x : Ω) (hx : x ∈ fiber g a C) : E.filter (fun y => forget y = x) = fiber forget x D := by
    ext y
    simp only [mem_filter,mem_fiber,legal]
    constructor
    · rintro ⟨⟨hy,_⟩,he⟩
      exact ⟨hy,he⟩
    · rintro ⟨hy,he⟩
      exact ⟨⟨hy,by rw [he]; exact mem_fiber.mp hx⟩,he⟩
  rw [sum_congr rfl hw]
  simp only [div_eq_mul_inv,← sum_mul]
  have h := sum_fiberwise_of_maps_to hmap (fun _ => (1 : ℝ))
  simp only [sum_const,nsmul_eq_mul,mul_one] at h
  rw [← h]
  exact congrArg (· * (D.card : ℝ)⁻¹) (sum_congr rfl (fun x hx => by rw [hf x hx]))

end RandomLift.Sampling

