import RandomLift.Full.PartialTransfer
import RandomLift.Full.Boundary
import RandomLift.Full.Detection
import RandomLift.Local

/-!
# Collar return and simultaneous Green function improvement

The estimates are finite-size inequalities. The collar record specifies
the block model, the legal draw distribution and the bijection to completions.
The returned event is bounded under the full permutation law. The old
coefficient rows remain fixed throughout the concentration argument.
-/
noncomputable section
open Matrix Finset RandomLift.Boundary RandomLift.Sampling
open scoped Matrix.L2OpNorm
namespace RandomLift.Green

abbrev Perms (ι α : Type*) := ι → Equiv.Perm α

section Return
variable {ι α κ ν : Type*} [Fintype ι] [Fintype α] [Fintype κ] [Fintype ν]
    [DecidableEq ι] [DecidableEq α] [DecidableEq κ] [DecidableEq ν]

/-- G.diagonal including the case of zero total variance proxy. -/
theorem diagonal_tail (a : α) (h : ι → α → ℂ) (q c : ι → ℂ) (b : ι → ℝ)
    {d t V : ℝ} (ht : 0 < t) (_hV : 0 < V)
    (hvar : ∑ j, ‖c j‖^2 * (b j)^2 ≤ V)
    (hb : ∀ j i, ‖h j i - q j‖ ≤ b j)
    (hd : ‖∑ j, c j * (avg univ (h j) - q j)‖ ≤ d) :
    prob (univ.filter fun σ : Perms ι α => t + d < ‖diagTerm a h q c σ‖) ≤
       4 * Real.exp (-(t^2)/(4*V)) := by
  let D := ∑ j, ‖c j‖^2 * (b j)^2
  by_cases hp : 0 < D
  · refine (Sampling.diagonal a h q c b ht hp hb hd).trans ?_
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply Real.exp_le_exp.mpr
    rw [neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity : 0 < 4 * D)
      (mul_le_mul_of_nonneg_left hvar (by norm_num))
  · have hz : D = 0 := le_antisymm (le_of_not_gt hp)
      (sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
    have hd' := (norm_nonneg _).trans hd
    have h0 (σ : Perms ι α) : diagTerm a h q c σ = 0 := by
      apply sum_eq_zero
      intro j hj
      have hj' := (sum_eq_zero_iff_of_nonneg
        (fun i _ => mul_nonneg (sq_nonneg ‖c i‖) (sq_nonneg (b i)))).mp hz j hj
      rcases mul_eq_zero.mp hj' with hc|hb'
      · rw [norm_eq_zero.mp (sq_eq_zero_iff.mp hc), zero_mul]
      · have hh := hb j (σ j a)
        rw [sq_eq_zero_iff.mp hb'] at hh
        rw [norm_le_zero_iff.mp hh, mul_zero]
    have hq : ¬t + d < 0 := not_lt_of_ge (add_nonneg ht.le hd')
    simp [h0, hq, prob]
    positivity

/-- Parameters of the return estimate for one frozen witness. The actual
resolvent value is a coordinate of the full block inverse. Only the comparison
with the new local model is conditional on return. -/
structure Chart (ι α κ ν : Type*) [Fintype ι] [Fintype α] [Fintype κ] [Fintype ν]
    [DecidableEq ι] [DecidableEq α] [DecidableEq κ] [DecidableEq ν]
    (value target : Perms ι α → ℂ) (S : Finset (Perms ι α)) (tol δ : ℝ) where
  a : α
  x : κ
  y : κ
  A : Matrix κ κ ℂ
  J : Matrix κ ι ℂ
  H : Matrix ι ι ℂ
  h : ι → α → ℂ
  q : ι → ℂ
  C : ℝ
  ε : ℝ
  φ : ℝ
  exterior : ∀ σ, Exterior ν a H h q σ C ε φ
  unitA : IsUnit A
  full : ∀ σ, IsUnit ((exterior σ).full A J)
  actual : ∀ σ, value σ = (((exterior σ).full A J)⁻¹) (.inr x) (.inr y)
  small : ‖Jᵀ * A⁻¹ * J‖ * size C ε φ ≤ 1/2
  n : ℕ
  count : Fintype.card ι ≤ Fintype.card α
  b : ℝ
  rb : ℝ
  b0 : 0 ≤ b
  rb0 : 0 ≤ rb
  row : ∀ i, ‖slotRow A J x () i‖ ≤ b
  col : ∀ i, ‖slotCol A J y i ()‖ ≤ b
  off : ∀ i j, i ≠ j → ‖H i j‖ ≤ rb
  widths : ι → ℝ
  d : ℝ
  t : ℝ
  V : ℝ
  t0 : 0 < t
  V0 : 0 < V
  centered : ∀ j i, ‖h j i - q j‖ ≤ widths j
  variance : ∑ j, ‖coeff (slotRow A J x) (slotCol A J y) j‖^2 * (widths j)^2 ≤ V
  bias : ‖∑ j, coeff (slotRow A J x) (slotCol A J y) j * (avg univ (h j) - q j)‖ ≤ d
  r : ℝ
  compare : ∀ σ ∈ S, ‖target σ - A⁻¹ x y‖ ≤ r
  errorBudget : t + d + (n : ℝ)^2*b^2*rb +
      leadingError C ε φ ‖Jᵀ * A⁻¹ * J‖ ‖slotRow A J x‖ ‖slotCol A J y‖ + r ≤ tol
  probabilityBudget : 4 * Real.exp (-(t^2)/(4*V)) + 1 / (n.factorial : ℝ) ≤ δ

private theorem probability_cover {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {S T U : Finset Ω} (hc : ∀ x ∈ S, x ∈ T ∨ x ∈ U) :
    prob S ≤ prob T + prob U := by
  unfold prob
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [← Nat.cast_add]
  exact Nat.cast_le.mpr ((card_le_card (show S ⊆ T ∪ U from
    fun x hx => mem_union.mpr (hc x hx))).trans (card_union_le _ _))

/-- G.rare. Returning forces a large diagonal sum or many fixed stubs.
Concentration and the fixed-stub estimate are both unconditional. -/
theorem rare {value target : Perms ι α → ℂ} {S : Finset (Perms ι α)} {tol δ : ℝ}
    (p : Chart ι α κ ν value target S tol δ)
    (hret : ∀ σ ∈ S, tol < ‖value σ - target σ‖) : prob S ≤ δ := by
  let l := slotRow p.A p.J p.x
  let v := slotCol p.A p.J p.y
  let c := coeff l v
  have hd := diagonal_tail p.a p.h p.q c p.widths p.t0 p.V0 p.variance p.centered p.bias
  have hf := stationary_prob p.a p.n p.count
  refine le_trans (probability_cover ?_) ((add_le_add hd hf).trans p.probabilityBudget)
  intro σ hσ
  simp only [mem_filter, mem_univ, true_and]
  by_contra! h
  have hu := off_bound p.b0 p.rb0 p.row p.col p.off h.2.le
  have he := (p.exterior σ).entry p.unitA (p.full σ) p.small p.x p.y
  rw [← p.actual] at he
  have hi := (norm_add_le _ _).trans (add_le_add h.1 hu)
  have hm := (norm_add_le _ _).trans (add_le_add hi he)
  rw [add_sub_cancel] at hm
  have hh := (norm_sub_le_norm_sub_add_norm_sub (value σ) (p.A⁻¹ p.x p.y) (target σ))
  rw [norm_sub_rev (p.A⁻¹ p.x p.y) (target σ)] at hh
  exact (not_le_of_gt (hret σ hσ)) ((hh.trans (add_le_add hm (p.compare σ hσ))).trans p.errorBudget)
end Return


section Records

/-- An ordered array of legal donor draws for one violating graph.
The draw identity translates the sample mass, with no probability lower
bound in the data. Slot counts may vary with the graph. -/
structure Draw (mass : ℝ) where
  I : Type
  A : Type
  K : Type
  [iFin : Fintype I]
  [aFin : Fintype A]
  [kFin : Fintype K]
  [iEq : DecidableEq I]
  [aInh : Nonempty A]
  tests : CollarTests I A K
  law : (tests.A.card : ℝ) / tests.D.card = mass

theorem Draw.detect {mass : ℝ} (d : Draw mass) : 1/2 ≤ mass := by
  letI := d.iFin
  letI := d.aFin
  letI := d.kFin
  letI := d.iEq
  letI := d.aInh
  rw [← d.law]
  exact d.tests.conditioned

/-- A completion bijection and a frozen boundary model for a single
erased record. The filtered set is exactly the set of successful returns. -/
structure Completion {Ω : Type*} [DecidableEq Ω]
    (R C : Finset Ω) (v u : Ω → ℂ) (tol δ : ℝ) where
  I : Type
  A : Type
  K : Type
  E : Type
  [iFin : Fintype I]
  [aFin : Fintype A]
  [kFin : Fintype K]
  [eFin : Fintype E]
  [iEq : DecidableEq I]
  [aEq : DecidableEq A]
  [kEq : DecidableEq K]
  [eEq : DecidableEq E]
  perm : Perms I A ≃ ↥R
  chart : Chart I A K E (fun σ => v (perm σ)) (fun σ => u (perm σ))
    (univ.filter fun σ => (perm σ : Ω) ∈ C) tol δ

/-- The switching measure for one pair and one code. Only legality,
erasure data and finite numerical tests are recorded. -/
structure Law {Γ : Type*} [DecidableEq Γ]
    (J : Finset Γ) (v u : Γ → ℂ) (tol δ : ℝ) where
  Ω : Type
  Φ : Type
  [oFin : Fintype Ω]
  [fFin : Fintype Φ]
  [oEq : DecidableEq Ω]
  [fEq : DecidableEq Φ]
  graph : Ω → Γ
  erase : Ω → Φ
  C : Finset Ω
  w : Ω → ℝ
  nonneg : ∀ x, 0 ≤ w x
  normalized : ∀ a, ∑ x ∈ fiber graph a univ, w x ≤ 1
  invariant : ∀ x y, erase x = erase y → w x = w y
  accepted : ∀ x ∈ C, graph x ∈ J
  draw : ∀ a ∈ J, Draw (∑ x ∈ fiber graph a C, w x)
  completion : ∀ x ∈ C, 0 < w x → Completion (fiber erase (erase x) univ)
    C (v ∘ graph) (u ∘ graph) tol δ

theorem Law.bound {Γ : Type*} [DecidableEq Γ] [Fintype Γ] [Nonempty Γ]
    {J : Finset Γ} {v u : Γ → ℂ} {tol δ : ℝ} (L : Law J v u tol δ)
    (hδ : 0 ≤ δ) (hbad : ∀ a ∈ J, tol < ‖v a - u a‖) : prob J ≤ δ / (1/2) := by
  letI := L.oFin
  letI := L.fFin
  letI := L.oEq
  letI := L.fEq
  apply Sampling.transfer_le L.graph L.erase J L.C L.w L.nonneg L.normalized
    L.invariant L.accepted (by norm_num) hδ (fun a ha => (L.draw a ha).detect)
  intro x hx hw
  let R := L.completion x hx hw
  letI := R.iFin
  letI := R.aFin
  letI := R.kFin
  letI := R.eFin
  letI := R.iEq
  letI := R.aEq
  letI := R.kEq
  letI := R.eEq
  rw [← completion_prob _ _ _ R.perm]
  apply rare R.chart
  intro σ hσ
  exact hbad _ (L.accepted _ (mem_filter.mp hσ).2)

end Records

section Improve
open Continuation Local
variable {V : Type*} [LinearOrder V] [Fintype V] {H : SimpleGraph V} [DecidableRel H.Adj]
  {N : ℕ} {K : Type*} [Fintype K]

/-- A code only identifies the witness. The violation itself is evaluated
on the actual lift and the empirical local model for this lift. -/
def violation (s : Finset (Lift H N)) (r : ℕ) (m : Physical H) (B : Scale.Bands)
    (ε : ℂ → ℝ) (L : ℝ) (z : ℂ)
    (witness : Site V N → Site V N → K → Lift H N → Prop)
    (x y : Site V N) (k : K) : Finset (Lift H N) :=
  event s (fun ω => (tests ω r m B ε).BadG L z ∧ witness x y k ω ∧
    ε z / max 8 L < ‖green (adjacency ω) z x y - localEntry ω r x y z (Qedge ω z)‖)

/-- A finite union bound with no requirement that codes be unique. -/
theorem code_bound {Γ I : Type*} [DecidableEq Γ] [Fintype Γ] [Nonempty Γ] [Fintype I]
    (S : Finset Γ) (J : I → Finset Γ) (r : ℝ)
    (hc : ∀ a ∈ S, ∃ i, a ∈ J i) (h : ∀ i, prob (J i) ≤ r) :
    (S.card : ℝ) ≤ (Fintype.card I : ℝ) * r * Fintype.card Γ := by
  have hs : S ⊆ univ.biUnion J := by
    intro a ha
    obtain ⟨i, hi⟩ := hc a ha
    exact mem_biUnion.mpr ⟨i, mem_univ _, hi⟩
  have hcard := (card_le_card hs).trans card_biUnion_le
  calc
    _ ≤ ∑ i, ((J i).card : ℝ) := by exact_mod_cast hcard
    _ ≤ ∑ _ : I, r * Fintype.card Γ := by
      apply sum_le_sum
      intro i _
      exact (div_le_iff₀ (by positivity : 0 < (Fintype.card Γ : ℝ))).mp (h i)
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul, mul_assoc]

/-- G.improve. The cardinality estimate is for exactly the local event used
by continuation. The per-code factor comes from uniform completions and
the two concentration tests. The numerical budget includes the union over
ordered vertex pairs and all witness codes. -/
theorem improve (s : Finset (Lift H N)) (r : ℕ) (m : Physical H) (B : Scale.Bands)
    (ε : ℂ → ℝ) (L : ℝ) (z : ℂ)
    (witness : Site V N → Site V N → K → Lift H N → Prop)
    (cover : ∀ ω ∈ s, (tests ω r m B ε).BadG L z → ∀ x y,
      ε z / max 8 L < ‖green (adjacency ω) z x y - localEntry ω r x y z (Qedge ω z)‖ →
        ∃ k, witness x y k ω)
    {p δ : ℝ} (he : 0 ≤ ε z) (hp : 0 ≤ p)
    (law : ∀ x y k, Law (violation s r m B ε L z witness x y k)
      (fun ω => green (adjacency ω) z x y)
      (fun ω => localEntry ω r x y z (Qedge ω z)) (ε z / max 8 L) p)
    (budget : (Fintype.card (Site V N × Site V N × K) : ℝ) * (p / (1/2)) ≤ δ) :
    ((event s (fun ω => (tests ω r m B ε).BadG L z)).card : ℝ) ≤
      δ * Fintype.card (Lift H N) := by
  classical
  let J := fun i : Site V N × Site V N × K => violation s r m B ε L z witness i.1 i.2.1 i.2.2
  apply le_trans _ (mul_le_mul_of_nonneg_right budget (Nat.cast_nonneg _))
  apply code_bound _ J
  · intro ω hω
    obtain ⟨hωs,hbad⟩ := mem_event.mp hω
    have hΛ : ε z / max 8 L < discrepancy ω r z := hbad.2.2
    have hxy : ∃ x y, ε z / max 8 L <
        ‖green (adjacency ω) z x y - localEntry ω r x y z (Qedge ω z)‖ := by
      by_contra! h
      exact (not_le_of_gt hΛ) (max₀_le (by positivity) (fun i _ => h i.1 i.2))
    obtain ⟨x,y,hy⟩ := hxy
    obtain ⟨k,hk⟩ := cover ω hωs hbad x y hy
    exact ⟨(x,y,k), mem_event.mpr ⟨hωs,hbad,hk,hy⟩⟩
  · rintro ⟨x,y,k⟩
    exact (law x y k).bound hp (fun _ hω => (mem_event.mp hω).2.2.2)
end Improve
end RandomLift.Green
end
