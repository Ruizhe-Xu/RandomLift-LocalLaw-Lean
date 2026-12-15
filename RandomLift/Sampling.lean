import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Finite sampling and switching

The space of graph/sample pairs may be a dependent sum. The functions
to the original graph and to the erased record are independent arguments.
The erasure fibres are taken in the full space, before imposing good geometry.
-/

noncomputable section

open Finset

namespace RandomLift.Sampling

variable {Γ Ω Φ : Type*}

/-- Uniform probability on the full finite type. -/
def prob [Fintype Γ] (J : Finset Γ) : ℝ :=
  (J.card : ℝ) / Fintype.card Γ

/-- Fibre of a finite map inside a given event. -/
def fiber [DecidableEq Φ] (f : Ω → Φ) (a : Φ) (s : Finset Ω) : Finset Ω :=
  s.filter fun x => f x = a

@[simp] theorem mem_fiber [DecidableEq Φ] {f : Ω → Φ} {a : Φ} {s : Finset Ω} {x : Ω} :
    x ∈ fiber f a s ↔ x ∈ s ∧ f x = a :=
  mem_filter

theorem mass_constant [DecidableEq Φ] (f : Ω → Φ) (w : Ω → ℝ)
    (hinv : ∀ x y, f x = f y → w x = w y) (x : Ω) (s : Finset Ω) :
    ∑ y ∈ fiber f (f x) s, w y = ((fiber f (f x) s).card : ℝ) * w x := by
  calc
    _ = ∑ _ ∈ fiber f (f x) s, w x :=
      sum_congr rfl fun y hy => hinv y x ((mem_fiber.mp hy).2)
    _ = _ := by rw [sum_const, nsmul_eq_mul]

/-- S.uniform. The formula applies to every event, not just singletons. -/
theorem uniform [Fintype Ω] [DecidableEq Φ] (f : Ω → Φ) (w : Ω → ℝ)
    (hinv : ∀ x y, f x = f y → w x = w y)
    (x : Ω) (hx : 0 < w x) (C : Finset Ω) :
    (∑ y ∈ fiber f (f x) C, w y) / (∑ y ∈ fiber f (f x) univ, w y) =
      ((fiber f (f x) C).card : ℝ) / (fiber f (f x) univ).card := by
  rw [mass_constant _ _ hinv, mass_constant _ _ hinv]
  exact mul_div_mul_right _ _ hx.ne'

/-- Uniform rematching is a uniform completion whenever the slot map
is a bijection. The permutation type may depend on the retained record. -/
theorem completion_prob [Fintype Ω] [DecidableEq Ω] [DecidableEq Φ] {PermSpace : Type*}
    [Fintype PermSpace] (f : Ω → Φ) (a : Φ) (C : Finset Ω) (e : PermSpace ≃ ↥(fiber f a univ)) :
    prob (univ.filter fun σ => (e σ : Ω) ∈ C) =
      ((fiber f a C).card : ℝ) / (fiber f a univ).card := by
  have hcard : (univ.filter fun σ => (e σ : Ω) ∈ C).card = (fiber f a C).card := by
    apply card_bij (fun σ _ => (e σ : Ω))
    · intro σ hσ
      exact mem_fiber.mpr ⟨(mem_filter.mp hσ).2, (mem_fiber.mp (e σ).property).2⟩
    · intro σ _ τ _ he
      exact e.injective (Subtype.ext he)
    · intro y hy
      have hy' := mem_fiber.mp hy
      let t : ↥(fiber f a univ) := ⟨y, mem_fiber.mpr ⟨mem_univ _,hy'.2⟩⟩
      refine ⟨e.symm t, mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
      · rw [e.apply_symm_apply]
        exact hy'.1
      · rw [e.apply_symm_apply]
  have hsize := Fintype.card_congr e
  rw [Fintype.card_coe] at hsize
  unfold prob
  rw [hcard, hsize]

/-- S.transfer. There is no assumption that an erased class consists of
good graphs. The event C contains exactly the admissible bad pairs. -/
theorem transfer [Fintype Ω] [Fintype Γ] [Nonempty Γ] [Fintype Φ]
    [DecidableEq Γ] [DecidableEq Φ]
    (g : Ω → Γ) (f : Ω → Φ) (J : Finset Γ) (C : Finset Ω) (w : Ω → ℝ)
    (hw : ∀ x, 0 ≤ w x)
    (hnorm : ∀ a, ∑ x ∈ fiber g a univ, w x = 1)
    (hinv : ∀ x y, f x = f y → w x = w y)
    (hC : ∀ x ∈ C, g x ∈ J)
    {c δ : ℝ} (hc : 0 < c) (hδ : 0 ≤ δ)
    (hdetect : ∀ a ∈ J, c ≤ ∑ x ∈ fiber g a C, w x)
    (hrare : ∀ x ∈ C, 0 < w x →
      ((fiber f (f x) C).card : ℝ) / (fiber f (f x) univ).card ≤ δ) :
    prob J ≤ δ / c := by
  have hlow : (J.card : ℝ) * c ≤ ∑ x ∈ C, w x := by
    rw [← nsmul_eq_mul, ← sum_const]
    calc
      _ ≤ ∑ a ∈ J, ∑ x ∈ fiber g a C, w x := sum_le_sum hdetect
      _ = _ := sum_fiberwise_of_maps_to hC w
  have hlocal : ∀ a : Φ, ∑ x ∈ fiber f a C, w x ≤ δ * ∑ x ∈ fiber f a univ, w x := by
    intro a
    by_cases h : (fiber f a C).Nonempty
    · obtain ⟨x, hx⟩ := h
      obtain ⟨hxC, rfl⟩ := mem_fiber.mp hx
      by_cases hpos : 0 < w x
      · have hmass : 0 < ∑ y ∈ fiber f (f x) univ, w y := by
          exact sum_pos' (fun y _ => hw y) ⟨x, mem_fiber.mpr ⟨mem_univ _,rfl⟩,hpos⟩
        apply (div_le_iff₀ hmass).mp
        rw [uniform f w hinv x hpos C]
        exact hrare x hxC hpos
      · have hz : w x = 0 := le_antisymm (le_of_not_gt hpos) (hw x)
        rw [mass_constant _ _ hinv, mass_constant _ _ hinv, hz]
        simp
    · rw [not_nonempty_iff_eq_empty.mp h, sum_empty]
      exact mul_nonneg hδ (sum_nonneg (fun x _ => hw x))
  have hall : ∑ x, w x = (Fintype.card Γ : ℝ) := by
    rw [← Finset.sum_fiberwise univ g w]
    change (∑ a, ∑ x ∈ fiber g a univ, w x) = _
    simp [hnorm]
  have hupp : ∑ x ∈ C, w x ≤ δ * (Fintype.card Γ : ℝ) := by
    calc
      _ = ∑ a, ∑ x ∈ fiber f a C, w x := (Finset.sum_fiberwise C f w).symm
      _ ≤ ∑ a, δ * ∑ x ∈ fiber f a univ, w x := sum_le_sum (fun a _ => hlocal a)
      _ = δ * ∑ x, w x := by rw [← mul_sum, ← Finset.sum_fiberwise univ f w]; rfl
      _ = _ := congrArg (δ * ·) hall
  unfold prob
  have hΓ : 0 < (Fintype.card Γ : ℝ) := by positivity
  exact (div_le_div_iff₀ hΓ hc).mpr (hlow.trans hupp)

/-- S.transfer with witnesses parametrising the conditional permutation law. -/
theorem transfer_via_equiv [Fintype Ω] [DecidableEq Ω] [Fintype Γ] [Nonempty Γ]
    [Fintype Φ] [DecidableEq Γ] [DecidableEq Φ]
    (g : Ω → Γ) (f : Ω → Φ) (J : Finset Γ) (C : Finset Ω) (w : Ω → ℝ)
    (hw : ∀ x, 0 ≤ w x)
    (hnorm : ∀ a, ∑ x ∈ fiber g a univ, w x = 1)
    (hinv : ∀ x y, f x = f y → w x = w y)
    (hC : ∀ x ∈ C, g x ∈ J)
    {c δ : ℝ} (hc : 0 < c) (hδ : 0 ≤ δ)
    (hdetect : ∀ a ∈ J, c ≤ ∑ x ∈ fiber g a C, w x)
    (PermSpace : Ω → Type*) [∀ x, Fintype (PermSpace x)]
    (e : ∀ x, PermSpace x ≃ ↥(fiber f (f x) univ))
    (hrare : ∀ x ∈ C, 0 < w x → prob (univ.filter fun σ => (e x σ : Ω) ∈ C) ≤ δ) :
    prob J ≤ δ / c := by
  apply transfer g f J C w hw hnorm hinv hC hc hδ hdetect
  intro x hx hpos
  rw [← completion_prob f (f x) C (e x)]
  exact hrare x hx hpos


section Completions

variable {ι : Type*} {V W : ι → Type*}

/-- S.complete on the disjoint slots of a matching. Completions are
families of actual bijections. An old pairing supplies the coordinates. -/
def permuteSlots (b : ∀ i, V i ≃ W i) :
    (∀ i, Equiv.Perm (V i)) ≃ (∀ i, V i ≃ W i) :=
  Equiv.piCongrRight fun i => Equiv.equivCongr (Equiv.refl (V i)) (b i)

@[simp] theorem permuteSlots_apply (b : ∀ i, V i ≃ W i)
    (σ : ∀ i, Equiv.Perm (V i)) (i : ι) (v : V i) :
    permuteSlots b σ i v = b i (σ i v) := rfl

/-- Glue independent matchings on the disjoint union. -/
def glue (b : ∀ i, V i ≃ W i) : (Σ i, V i) ≃ Σ i, W i :=
  Equiv.sigmaCongrRight b

theorem glue_injective : Function.Injective (glue (V := V) (W := W)) := by
  intro b c h
  funext i
  apply Equiv.ext
  intro v
  have hx := congrArg (fun e : (Σ i, V i) ≃ Σ i, W i => e ⟨i,v⟩) h
  change (⟨i,b i v⟩ : Σ i, W i) = ⟨i,c i v⟩ at hx
  simpa using hx

theorem card_permuteSlots [Fintype ι] [DecidableEq ι]
    [∀ i, Fintype (V i)] [∀ i, Fintype (W i)] [∀ i, DecidableEq (V i)]
    [∀ i, DecidableEq (W i)] (b : ∀ i, V i ≃ W i) :
    Fintype.card (∀ i, V i ≃ W i) = ∏ i, Nat.factorial (Fintype.card (V i)) := by
  rw [← Fintype.card_congr (permuteSlots b), Fintype.card_pi]
  simp [Fintype.card_perm]

end Completions

section FixedPoints

variable {α ι : Type*} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]

omit [DecidableEq α] in
/-- A union bound over witnesses of cardinality t. -/
theorem witness_bound [Fintype Ω] (witness : Ω → Finset α) (t n : ℕ)
    (U : Finset α → Finset Ω)
    (hcover : ∀ ω s, s ⊆ witness ω → ω ∈ U s)
    (hU : ∀ s, s.card = t → (U s).card ≤ n) :
    (univ.filter (fun ω => t ≤ (witness ω).card)).card ≤
      (Fintype.card α).choose t * n := by
  classical
  have hsub : (univ.filter (fun ω => t ≤ (witness ω).card)) ⊆
      (univ.powersetCard t).biUnion U := by
    intro ω hω
    obtain ⟨s, hs, hcard⟩ := exists_subset_card_eq (mem_filter.mp hω).2
    exact mem_biUnion.mpr ⟨s, mem_powersetCard.mpr ⟨subset_univ _, hcard⟩, hcover ω s hs⟩
  refine (card_le_card hsub).trans ?_
  simpa only [card_powersetCard, card_univ] using
    card_biUnion_le_card_mul ((univ : Finset α).powersetCard t) U n
      (fun s hs => hU s (mem_powersetCard.mp hs).2)

def fixed (σ : Equiv.Perm α) : Finset α :=
  univ.filter fun x => σ x = x

/-- S.fixed, single permutation. -/
theorem fixed_card (α : Type*) [Fintype α] [DecidableEq α] (t : ℕ) :
    (univ.filter fun σ : Equiv.Perm α => t ≤ (fixed σ).card).card * t.factorial ≤
      Fintype.card (Equiv.Perm α) := by
  have h := witness_bound (fixed (α := α)) t
    (Nat.factorial (Fintype.card α - t)) (fun s => permsOfFinset sᶜ)
    (by
      intro σ s hs
      apply mem_perms_of_finset_iff.mpr
      intro x hx
      exact mem_compl.mpr (fun hxs => hx (mem_filter.mp (hs hxs)).2))
    (by intro s hs; rw [card_perms_of_finset, card_compl, hs])
  refine (Nat.mul_le_mul_right t.factorial h).trans ?_
  rw [Fintype.card_perm, mul_right_comm]
  by_cases ht : t ≤ Fintype.card α
  · exact (Nat.choose_mul_factorial_mul_factorial ht).le
  · rw [Nat.choose_eq_zero_of_lt (lt_of_not_ge ht)]
    simp

theorem prob_le_inv_factorial [Fintype Ω] [Nonempty Ω] (s : Finset Ω) (t : ℕ)
    (h : s.card * t.factorial ≤ Fintype.card Ω) :
    prob s ≤ 1 / (t.factorial : ℝ) := by
  have ht : 0 < (t.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos t
  apply (div_le_div_iff₀ (by positivity : (0:ℝ) < Fintype.card Ω) ht).mpr
  rw [one_mul]
  exact_mod_cast h

theorem fixed_prob (α : Type*) [Fintype α] [DecidableEq α] (t : ℕ) :
    prob (univ.filter fun σ : Equiv.Perm α => t ≤ (fixed σ).card) ≤
      1 / (t.factorial : ℝ) :=
  prob_le_inv_factorial _ _ (fixed_card α t)

/-- The groups whose distinguished endpoint remains matched. -/
def stationary (a : α) (σ : ι → Equiv.Perm α) : Finset ι :=
  univ.filter fun i => σ i a = a

def agree (a : α) (s : Finset ι) : Finset (ι → Equiv.Perm α) :=
  Fintype.piFinset fun i => if i ∈ s then permsOfFinset ({a} : Finset α)ᶜ else univ

theorem agree_card (a : α) (s : Finset ι) :
    (agree a s).card * Fintype.card α ^ s.card = Fintype.card (ι → Equiv.Perm α) := by
  have hs : Fintype.card α ^ s.card =
      ∏ i : ι, if i ∈ s then Fintype.card α else 1 := by
    rw [← Finset.prod_filter]
    simp
  rw [agree, Fintype.card_piFinset, hs, ← Finset.prod_mul_distrib, Fintype.card_pi]
  refine prod_congr rfl ?_
  intro i _
  by_cases hi : i ∈ s
  · simp only [if_pos hi, card_perms_of_finset, card_compl, card_singleton, Fintype.card_perm]
    haveI : Nonempty α := ⟨a⟩
    have hl : 0 < Fintype.card α := Fintype.card_pos
    cases ha : Fintype.card α with
    | zero => omega
    | succ k => simp [Nat.factorial_succ, Nat.mul_comm]
  · simp [hi]

/-- S.fixed, independent permutations with one distinguished point each. -/
theorem stationary_card (a : α) (t : ℕ) (hι : Fintype.card ι ≤ Fintype.card α) :
    (univ.filter fun σ : ι → Equiv.Perm α => t ≤ (stationary a σ).card).card *
      t.factorial ≤ Fintype.card (ι → Equiv.Perm α) := by
  haveI : Nonempty α := ⟨a⟩
  have hq : 0 < Fintype.card α ^ t := by positivity
  let M := Fintype.card (ι → Equiv.Perm α)
  let q := Fintype.card α ^ t
  have hc := witness_bound (stationary (ι := ι) a) t (M / q) (agree a)
    (by
      intro σ s hs
      apply Fintype.mem_piFinset.mpr
      intro i
      by_cases hi : i ∈ s
      · rw [if_pos hi]
        apply mem_perms_of_finset_iff.mpr
        intro x hx
        refine mem_compl.mpr ?_
        intro h
        have hxa : x = a := mem_singleton.mp h
        subst x
        exact hx (mem_filter.mp (hs hi)).2
      · rw [if_neg hi]; exact mem_univ _)
    (by
      intro s hs
      apply (Nat.le_div_iff_mul_le hq).mpr
      rw [← hs]
      exact (agree_card a s).le)
  have hfac : (Fintype.card ι).choose t * t.factorial ≤ q := by
    rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
    exact (Nat.descFactorial_le_pow _ _).trans (Nat.pow_le_pow_left hι t)
  refine (Nat.mul_le_mul_right t.factorial hc).trans ?_
  rw [mul_right_comm]
  exact (Nat.mul_le_mul_right _ hfac).trans (Nat.mul_div_le M q)

theorem stationary_prob (a : α) (t : ℕ) (hι : Fintype.card ι ≤ Fintype.card α) :
    prob (univ.filter fun σ : ι → Equiv.Perm α => t ≤ (stationary a σ).card) ≤
      1 / (t.factorial : ℝ) :=
  prob_le_inv_factorial _ _ (stationary_card a t hι)

end FixedPoints


end RandomLift.Sampling
