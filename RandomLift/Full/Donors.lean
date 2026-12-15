import RandomLift.Full.Detection

/-!
# Ordered donor arrays and conditioning

For one unoriented base edge, Γ labels groups and K labels slots.
The pool type is A. An injection of Γ × K into A is precisely a legal
ordered array. Forgetting order has constant multiplicity.
-/

noncomputable section
open Finset
namespace RandomLift.Sampling

variable {Γ K A : Type*} [Fintype Γ] [DecidableEq Γ] [Fintype K] [DecidableEq K]
  [Fintype A] [DecidableEq A]

/-- The labeled donor subsets recovered from an ordered legal array. -/
def donorRows (e : Γ × K ↪ A) : Γ → Finset A :=
  fun j => univ.image fun i => e (j,i)

def reorder (e : Γ × K ↪ A) (σ : Γ → Equiv.Perm K) : Γ × K ↪ A :=
  (Equiv.prodCongrRight σ).toEmbedding.trans e

omit [Fintype Γ] [DecidableEq Γ] [DecidableEq K] [Fintype A] in
theorem donorRows_reorder (e : Γ × K ↪ A) (σ : Γ → Equiv.Perm K) :
    donorRows (reorder e σ) = donorRows e := by
  funext j
  ext a
  simp only [donorRows,mem_image,mem_univ,true_and]
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨σ j i,rfl⟩
  · rintro ⟨i,rfl⟩
    refine ⟨(σ j).symm i, ?_⟩
    change e (j,σ j ((σ j).symm i)) = _
    rw [Equiv.apply_symm_apply]

omit [Fintype Γ] [DecidableEq Γ] [DecidableEq K] [Fintype A] in
theorem donorRows_equal {e r : Γ × K ↪ A} (h : donorRows r = donorRows e) :
    ∃ σ : Γ → Equiv.Perm K, reorder e σ = r := by
  have hmem (j : Γ) (i : K) : ∃ k, e (j,k) = r (j,i) := by
    have hm : r (j,i) ∈ donorRows e j := by
      rw [← h]
      exact mem_image.mpr ⟨i,mem_univ _,rfl⟩
    obtain ⟨k,_,hk⟩ := mem_image.mp hm
    exact ⟨k,hk⟩
  choose f hf using hmem
  have hi (j : Γ) : Function.Injective (f j) := by
    intro i i' he
    exact (Prod.mk.inj (r.injective (by rw [← hf,← hf j i',he]))).2
  let σ (j : Γ) := Equiv.ofBijective (f j) (Finite.injective_iff_bijective.mp (hi j))
  refine ⟨σ,Function.Embedding.ext ?_⟩
  rintro ⟨j,i⟩
  exact hf j i

omit [Fintype Γ] [DecidableEq Γ] [Fintype K] [DecidableEq K] [Fintype A] [DecidableEq A] in
theorem reorder_injective (e : Γ × K ↪ A) : Function.Injective (reorder e) := by
  intro σ τ h
  funext j
  apply Equiv.Perm.ext
  intro i
  have he : e (j,σ j i) = e (j,τ j i) := congrArg (fun r : Γ × K ↪ A => r (j,i)) h
  exact (Prod.mk.inj (e.injective he)).2

omit [Fintype Γ] [DecidableEq Γ] [DecidableEq K] [Fintype A] in
/-- A family is represented exactly when it consists of disjoint k-subsets. -/
theorem donorRows_iff (S : Γ → Finset A) :
    (∃ e : Γ × K ↪ A, donorRows e = S) ↔
      (∀ j, (S j).card = Fintype.card K) ∧ Pairwise fun j l => Disjoint (S j) (S l) := by
  constructor
  · rintro ⟨e,rfl⟩
    constructor
    · intro j
      unfold donorRows
      rw [card_image_of_injective _ (fun _ _ h => (Prod.mk.inj (e.injective h)).2),card_univ]
    · intro j l h
      apply disjoint_left.mpr
      intro a ha ha'
      obtain ⟨i,_,rfl⟩ := mem_image.mp ha
      obtain ⟨i',_,he⟩ := mem_image.mp ha'
      exact h (Prod.mk.inj (e.injective he.symm)).1
  · rintro ⟨hs,hd⟩
    let φ (j : Γ) := Fintype.equivOfCardEq (α := K) (β := ↥(S j)) (by
      rw [Fintype.card_coe,hs])
    let f := fun p : Γ × K => (φ p.1 p.2).val
    have hi : Function.Injective f := by
      rintro ⟨j,i⟩ ⟨l,k⟩ h
      change (φ j i).val = (φ l k).val at h
      have he : j = l := by
        by_contra hne
        exact disjoint_left.mp (hd hne) (φ j i).property (h.symm ▸ (φ l k).property)
      subst l
      rw [(φ j).injective (Subtype.ext h)]
    refine ⟨⟨f,hi⟩,?_⟩
    funext j
    ext a
    constructor
    · intro ha
      obtain ⟨i,_,rfl⟩ := mem_image.mp ha
      exact (φ j i).property
    · intro ha
      obtain ⟨i,hi⟩ := (φ j).surjective ⟨a,ha⟩
      exact mem_image.mpr ⟨i,mem_univ _,congrArg Subtype.val hi⟩

/-- S.collar multiplicity before forgetting within-group order. -/
theorem donor_multiplicity (e : Γ × K ↪ A) :
    (fiber donorRows (donorRows e) (univ : Finset (Γ × K ↪ A))).card =
      (Fintype.card K).factorial ^ Fintype.card Γ := by
  have hf : fiber donorRows (donorRows e) univ = univ.image (reorder e) := by
    ext r
    simp only [mem_fiber,mem_image,mem_univ,true_and]
    exact ⟨donorRows_equal,fun ⟨σ,hσ⟩ => hσ ▸ donorRows_reorder e σ⟩
  rw [hf,card_image_of_injective _ (reorder_injective e),card_univ,Fintype.card_fun,Fintype.card_perm]

def donorFamilies (Γ K A : Type*) [Fintype Γ] [DecidableEq Γ] [Fintype K] [DecidableEq K]
    [Fintype A] [DecidableEq A] : Finset (Γ → Finset A) :=
  (univ : Finset (Γ × K ↪ A)).image donorRows

/-- The exact assignment count in S.collar. The identity remains valid
for an insufficient pool, for which both sides vanish. -/
theorem donor_count :
    (donorFamilies Γ K A).card * (Fintype.card K).factorial ^ Fintype.card Γ =
      (Fintype.card A).descFactorial (Fintype.card Γ * Fintype.card K) := by
  have hm : ∀ e ∈ (univ : Finset (Γ × K ↪ A)), donorRows e ∈ donorFamilies Γ K A :=
    fun e he => mem_image_of_mem _ he
  have h := sum_fiberwise_of_maps_to hm (fun _ => (1 : ℕ))
  simp only [sum_const,smul_eq_mul,mul_one,card_univ,Fintype.card_embedding_eq,
    Fintype.card_prod] at h
  rw [← h]
  calc
    _ = ∑ _ ∈ donorFamilies Γ K A, (Fintype.card K).factorial ^ Fintype.card Γ := by
      rw [sum_const,smul_eq_mul]
    _ = _ := by
      refine sum_congr rfl fun S hS => ?_
      obtain ⟨e,_,rfl⟩ := mem_image.mp hS
      exact (donor_multiplicity e).symm

/-- S.collar probability of any one family of donor subsets. -/
theorem donor_mass (e : Γ × K ↪ A) :
    prob (fiber donorRows (donorRows e) (univ : Finset (Γ × K ↪ A))) =
    (((Fintype.card A - Fintype.card Γ * Fintype.card K).factorial : ℝ) *
      ((Fintype.card K).factorial : ℝ)^Fintype.card Γ) / (Fintype.card A).factorial := by
  have h : Fintype.card Γ * Fintype.card K ≤ Fintype.card A := by
    simpa using Fintype.card_le_of_injective _ e.injective
  have hm : 0 < (((Fintype.card A - Fintype.card Γ * Fintype.card K).factorial) : ℝ) :=
    by exact_mod_cast Nat.factorial_pos _
  rw [prob,donor_multiplicity,Fintype.card_embedding_eq,Fintype.card_prod,
    ← Nat.factorial_mul_descFactorial h,Nat.cast_mul,Nat.cast_pow]
  exact (mul_div_mul_left _ _ hm.ne').symm


variable [Nonempty A]

omit [DecidableEq A] in
/-- Average over one independently sampled coordinate, keeping every other
coordinate fixed. -/
theorem coordinate_avg (j : Γ) (F : (Γ → A) → ℝ) {B : ℝ}
    (h : ∀ x, ∑ a, F (Function.update x j a) ≤ B) :
    avg univ F ≤ B / Fintype.card A := by
  let R := {l : Γ // l ≠ j} → A
  let e := Equiv.piSplitAt j (fun _ => A)
  have he (x : R) (a b : A) : Function.update (e.symm (b,x)) j a = e.symm (a,x) := by
    funext l
    by_cases hl : l = j
    · subst l
      simp [e,Equiv.piSplitAt_symm_apply]
    · simp [e,Equiv.piSplitAt_symm_apply,Function.update_of_ne hl,hl]
  obtain ⟨b⟩ := (inferInstance : Nonempty A)
  have hx (x : R) : ∑ a, F (e.symm (a,x)) ≤ B := by
    simpa only [he] using h (e.symm (b,x))
  have hs : ∑ x, F x ≤ (Fintype.card R : ℝ) * B := by
    rw [← e.symm.sum_comp F,Fintype.sum_prod_type,sum_comm]
    simpa only [sum_const,card_univ,nsmul_eq_mul] using
      (sum_le_sum (s := univ) (fun x _ => hx x))
  have ha : 0 < (Fintype.card A : ℝ) := by exact_mod_cast Fintype.card_pos
  have hr : 0 < (Fintype.card R : ℝ) := by exact_mod_cast Fintype.card_pos
  have hc : Fintype.card (Γ → A) = Fintype.card A * Fintype.card R :=
    (Fintype.card_congr e).trans (Fintype.card_prod _ _)
  rw [avg,card_univ,hc,Nat.cast_mul,div_le_div_iff₀ (mul_pos ha hr) ha]
  nlinarith only [mul_le_mul_of_nonneg_right hs ha.le]

omit [DecidableEq A] [DecidableEq K] in
/-- G.cross. One independent coordinate can be selected separately for
each off-block ordered pair. The corresponding row sum is bounded by B,
for instance by the Ward identity. -/
theorem cross_draws (slot : K → Γ) (F : K → (Γ → A) → ℝ) (Z : (Γ → A) → ℝ)
    {B : ℝ} (hrow : ∀ i x, ∑ a, F i (Function.update x (slot i) a) ≤ B)
    (hz : ∀ x, Z x ≤ ∑ i, F i x) :
    avg univ Z ≤ Fintype.card K * (B / Fintype.card A) := by
  refine (avg_mono univ (fun x _ => hz x)).trans ?_
  rw [avg,sum_comm,div_eq_mul_inv,sum_mul]
  simp_rw [← div_eq_mul_inv]
  have h := sum_le_sum (s := univ) (fun i _ => coordinate_avg (slot i) (F i) (hrow i))
  simpa only [sum_const,nsmul_eq_mul,card_univ,avg] using h

/-- G.draw, geometry. A single draw sees at most one excluded initial
set and two preimages of the forbidden endpoints. The latter can depend
on all previously exposed coordinates. -/
theorem draw_failure {V : Type*} [DecidableEq V] (B : Finset (Γ → A))
    (bad : Γ → Finset A) (left right : Γ → A → V)
    (forbidden : Γ → (Γ → A) → Finset V) {η M : ℕ}
    (hbad : ∀ j, (bad j).card ≤ η)
    (hinj : ∀ j, Function.Injective (left j) ∧ Function.Injective (right j))
    (hsize : ∀ j x, (forbidden j x).card ≤ M)
    (hind : ∀ j x a, forbidden j (Function.update x j a) = forbidden j x)
    (hf : ∀ x ∈ B, ∃ j, x j ∈ bad j ∨ left j (x j) ∈ forbidden j x ∨
      right j (x j) ∈ forbidden j x) :
    prob B ≤ (Fintype.card Γ : ℝ) * (((η : ℝ) + 2*M) / Fintype.card A) := by
  let fail := fun j (x : Γ → A) => x j ∈ bad j ∨ left j (x j) ∈ forbidden j x ∨
      right j (x j) ∈ forbidden j x
  let F := fun j x => if fail j x then (1 : ℝ) else 0
  let Z := fun x => if x ∈ B then (1 : ℝ) else 0
  have hp : avg univ Z = prob B := by
    unfold Z prob
    rw [avg_indicator,card_univ]
    simp
  rw [← hp]
  refine cross_draws id F Z ?_ ?_
  · intro j x
    let P := fun f : A → V => univ.filter fun a => f a ∈ forbidden j x
    have hP (f : A → V) (hi : Function.Injective f) : (P f).card ≤ M :=
      (card_le_card_of_injOn f (fun _ hy => (mem_filter.mp hy).2) hi.injOn).trans (hsize j x)
    have hs : (univ.filter (fun a => fail j (Function.update x j a))) ⊆
        bad j ∪ (P (left j) ∪ P (right j)) := by
      intro a ha
      simpa [P,fail,hind] using ha
    have hc : (univ.filter (fun a => fail j (Function.update x j a))).card ≤ η + 2*M := by
      have hh := (card_le_card hs).trans ((card_union_le _ _).trans
        (add_le_add (hbad j) ((card_union_le _ _).trans
          (add_le_add (hP _ (hinj j).1) (hP _ (hinj j).2)))))
      simpa only [two_mul] using hh
    unfold F
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    exact_mod_cast hc
  · intro x
    have hnn (j : Γ) (_ : j ∈ univ) : 0 ≤ F j x := by unfold F; split <;> norm_num
    by_cases hx : x ∈ B
    · obtain ⟨j,hj⟩ := hf x hx
      have h1 : F j x = 1 := if_pos hj
      simpa only [h1,Z,if_pos hx] using single_le_sum hnn (mem_univ j)
    · simpa [Z,hx] using sum_nonneg hnn

end RandomLift.Sampling

