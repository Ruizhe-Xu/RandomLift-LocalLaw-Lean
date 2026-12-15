import Mathlib.Data.Fintype.Powerset
import RandomLift.Full.Compressed
import RandomLift.Full.TransportSlots

/-!
# Collar charts for concrete lifts

All terminals and donors are actual vertices of the labelled lift. The
frozen reference is computed from the original compressed matrix. The
simultaneous adjacency update, the change of compressed inverse and the
Schur calculation determine the new Green entry for every permutation.
-/
noncomputable section
open Matrix Finset RandomLift.Blocks RandomLift.Boundary RandomLift.Sampling
open scoped Matrix.L2OpNorm Classical
namespace RandomLift.Green

variable {V α κ ν : Type} [Fintype V] [LinearOrder V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {N : ℕ}
    {J : PosEdge H → Type} [∀ e, Fintype (J e)] [∀ e, DecidableEq (J e)]
    [Fintype α] [DecidableEq α] [Fintype κ] [DecidableEq κ] [Fintype ν] [DecidableEq ν]

/-- Empirical forward weight in the actual orientation of each slot. -/
def frozenQ (ω : Lift H N) (z : ℂ) (r : Groups J → Bool) (i : Groups J) :=
  if r i then Qedge ω z i.1.1.2 i.1.1.1 else Qedge ω z i.1.1.1 i.1.1.2

/-- Site maps of the old lift. The geometric assumptions concern the
original adjacency and the original list of outgoing edges only. -/
structure Sites (κ ν : Type) [Fintype κ] [DecidableEq κ] [Fintype ν] [DecidableEq ν]
    (ω : Lift H N) (s : Slots J α N) (r : Groups J → Bool)
    (x y : Local.Site V N) where
  a : α
  f : ν ⊕ κ → Local.Site V N
  inj : Function.Injective f
  u : κ
  t : κ
  start : f (.inr u) = x
  finish : f (.inr t) = y
  g : Groups J × α → ν
  pinInj : Function.Injective g
  tail : Groups J → κ
  v : Groups J × α → ν ⊕ κ
  hv : ∀ i b c, v (i,b) = Sum.inr c ↔ b = a ∧ tail i = c
  origins : origin ω s r = f ∘ v
  targets : Sampling.target ω s r = f ∘ Boundary.target g 1
  closed : ∀ i l, l ∉ Set.range f → ¬(liftGraph ω).Adj (f (.inr i)) l
  boundary : ∀ i j, adjacency ω (f (.inr i)) (f (.inl j)) =
    activated v g 1 (.inr i) (.inl j)

variable {ω : Lift H N} {z : ℂ} {s : Slots J α N} {r : Groups J → Bool}
    {x y : Local.Site V N}

def Sites.K (P : Sites κ ν ω s r x y) (z : ℂ) :=
  (green (adjacency ω) z).submatrix P.f P.f

def Sites.A (P : Sites κ ν ω s r x y) (z : ℂ) :=
  reference (P.K z) P.tail (frozenQ ω z r)

def Sites.oldH (P : Sites κ ν ω s r x y) (z : ℂ) :=
  let old := P.g ∘ pick P.a 1
  ((((P.K z)⁻¹).toBlocks₁₁)⁻¹).submatrix old old

/-- On old donor slots evaluate the actual two-site Schur complement. -/
def Sites.h (P : Sites κ ν ω s r x y) (z : ℂ) (i : Groups J) (k : α) :=
  let G := green (adjacency ω) z
  let l := origin ω s r (i,k)
  let w := Sampling.target ω s r (i,k)
  if k = P.a then P.oldH z i i else Algebra.donor (G l l) (G l w) (G w w)

omit [∀ e, DecidableEq (J e)] [DecidableEq α] in
theorem Sites.off (P : Sites κ ν ω s r x y) (hz : 0 < z.im) :
    ((P.K z)⁻¹ - activated P.v P.g 1).toBlocks₁₂ = 0 ∧
    ((P.K z)⁻¹ - activated P.v P.g 1).toBlocks₂₁ = 0 := by
  let T := adjacency ω - Matrix.scalar (V × Fin N) z
  have hs (i : κ) (l) (hl : l ∉ Set.range P.f) : T (P.f (.inr i)) l = 0 := by
    have hn : P.f (.inr i) ≠ l := fun h => hl ⟨_,h⟩
    simp [T, adjacency, P.closed i l hl, Matrix.scalar_apply, Matrix.diagonal_apply, hn]
  have ht : T.IsSymm := by
    unfold Matrix.IsSymm T
    rw [Matrix.transpose_sub, (adjacency_symm ω).eq, Matrix.scalar_apply, diagonal_transpose]
  have hu : IsUnit T := shift_isUnit (adjacency_hermitian _) hz
  have hK : IsUnit ((T⁻¹).submatrix P.f P.f) :=
    green_submatrix_isUnit (adjacency_hermitian _) hz P.inj
  have he (i : κ) (j : ν) : T (P.f (.inr i)) (P.f (.inl j)) =
      activated P.v P.g 1 (.inr i) (.inl j) := by
    simp [T, P.boundary, Matrix.scalar_apply, Matrix.diagonal_apply, P.inj.eq_iff]
  have ha : (activated P.v P.g 1).IsSymm := by
    unfold Matrix.IsSymm
    simp only [activated, edges, Matrix.transpose_add, Matrix.transpose_mul,
      Matrix.transpose_transpose, add_comm]
  constructor
  · ext i j
    change ((T⁻¹).submatrix P.f P.f)⁻¹ (.inl i) (.inr j) -
      activated P.v P.g 1 (.inl i) (.inr j) = 0
    rw [intact_column P.inj hu ht hK _ (hs j), ht.apply, he, ha.apply, sub_self]
  · ext i j
    change ((T⁻¹).submatrix P.f P.f)⁻¹ (.inr i) (.inl j) -
      activated P.v P.g 1 (.inr i) (.inl j) = 0
    rw [intact P.inj hu hK _ (hs i), he, sub_self]

omit [∀ e, DecidableEq (J e)] [DecidableEq α] in
/-- The two-site switch identity on the actual lift, simultaneously for
all groups, after moving into the ordered coordinates of this witness. -/
theorem Sites.update (P : Sites κ ν ω s r x y) (hz : 0 < z.im)
    (σ : Perms (Groups J) α) :
    (P.K z)⁻¹ - activated P.v P.g 1 + activated P.v P.g σ =
      ((green (adjacency (orientedSwitch ω s r σ)) z).submatrix P.f P.f)⁻¹ := by
  have hw : targetPerm ω s r σ = P.f ∘ Boundary.target P.g σ := by
    funext i
    rw [targetPerm, P.targets]
    rfl
  have he := adjacency_switch ω s r σ
  rw [hw, P.origins, P.targets] at he
  exact (supported_green (adjacency_hermitian _) (adjacency_hermitian _) hz P.inj he).symm

/-- The switching chart is determined by data on the old graph. -/
structure Separation (P : Sites κ ν ω s r x y) (z : ℂ) where
  B : ℝ
  ε : ℝ
  φ : ℝ
  d : ν → ℂ
  D : Matrix (ν ⊕ κ) (ν ⊕ κ) ℂ
  C : ℝ
  unit : IsUnit D
  op : ‖D⁻¹‖ ≤ C
  small : C * ‖P.K z - D‖ ≤ 1/2
  interaction : 2*C^2*‖P.K z - D‖ ≤ φ
  oldUnit : IsUnit (terminals P.a (P.oldH z) (P.h z))
  refUnit : IsUnit (diagonal (fun w : Groups J × α => frozenQ ω z r w.1))
  refBound : ‖diagonal (fun w : Groups J × α => frozenQ ω z r w.1)‖ ≤ 2*B
  oldBlock : ((D⁻¹ - activated P.v P.g 1).toBlocks₁₁ - diagonal d).submatrix P.g P.g =
    (terminals P.a (P.oldH z) (P.h z))⁻¹ -
      (diagonal (fun w : Groups J × α => frozenQ ω z r w.1))⁻¹
  err : ‖(D⁻¹ - activated P.v P.g 1).toBlocks₁₁ - diagonal d‖ ≤ ε
  smallExt : 2*B*(ε+φ) ≤ 1/2
  matching : ∀ σ, IdealPins (diagonal d + (activated P.v P.g σ).toBlocks₁₁)
    (P.g ∘ pick P.a σ) (frozenQ ω z r) B

variable {P : Sites κ ν ω s r x y}
def Separation.frame (p : Separation P z) (hz : 0 < z.im) :
    Frame P.a P.v P.g P.tail (P.K z) (frozenQ ω z r) (P.oldH z) (P.h z) p.d p.B p.ε p.φ :=
  ⟨p.D, p.C, P.hv, P.pinInj, (P.off hz).1, (P.off hz).2, p.unit, p.op,
   p.small, p.interaction, p.oldUnit, p.refUnit, p.refBound, p.oldBlock, p.err,
   p.smallExt, p.matching⟩

/-- B.identity on the lift. The new Green entry and invertibility are
both derived from positive imaginary part. -/
theorem Separation.actual (p : Separation P z) (hz : 0 < z.im)
    (σ : Perms (Groups J) α) :
    let X := ((p.frame hz).exterior σ).full (P.A z) (inc P.tail)
    IsUnit X ∧ green (adjacency (orientedSwitch ω s r σ)) z x y =
      X⁻¹ (.inr P.u) (.inr P.t) := by
  have hu := green_submatrix_isUnit (adjacency_hermitian (orientedSwitch ω s r σ)) hz P.inj
  dsimp only [Sites.A]
  rw [Frame.update, P.update hz σ]
  refine ⟨Matrix.isUnit_nonsing_inv_iff.mpr hu, ?_⟩
  rw [Matrix.nonsing_inv_nonsing_inv _ (Matrix.isUnit_iff_isUnit_det _ |>.mp hu),
    Matrix.submatrix_apply, P.start, P.finish]


def Sites.left (P : Sites κ ν ω s r x y) (z : ℂ) :=
  slotRow (P.A z) (inc P.tail) P.u

def Sites.right (P : Sites κ ν ω s r x y) (z : ℂ) :=
  slotCol (P.A z) (inc P.tail) P.t

def Sites.returnCost (P : Sites κ ν ω s r x y) (p : Separation P z) :=
  leadingError (2*p.B) p.ε p.φ ‖(inc P.tail)ᵀ * (P.A z)⁻¹ * inc P.tail‖
    ‖P.left z‖ ‖P.right z‖

/-- Propagation and numerical budgets for the fixed original model. -/
structure Bounds (P : Sites κ ν ω s r x y) (p : Separation P z) (tol δ : ℝ) where
  unit : IsUnit (P.A z)
  small : ‖(inc P.tail)ᵀ * (P.A z)⁻¹ * inc P.tail‖ * size (2*p.B) p.ε p.φ ≤ 1/2
  n : ℕ
  count : Fintype.card (Groups J) ≤ Fintype.card α
  b : ℝ
  rb : ℝ
  M : ℝ
  b0 : 0 ≤ b
  rb0 : 0 ≤ rb
  M0 : 0 ≤ M
  row : ∀ i, ‖P.left z () i‖ ≤ b
  col : ∀ i, ‖P.right z i ()‖ ≤ b
  rowMass : ∑ i, ‖P.left z () i‖^2 ≤ M
  colMass : ∑ i, ‖P.right z i ()‖^2 ≤ M
  off : ∀ i j, i ≠ j → ‖P.oldH z i j‖ ≤ rb
  d : ℝ
  d0 : 0 ≤ d
  t : ℝ
  W : ℝ
  t0 : 0 < t
  W0 : 0 < W
  centered : ∀ j i, ‖P.h z j i - frozenQ ω z r j‖ ≤ rb
  varBudget : b^2 * M * rb^2 ≤ W
  signed : ∀ i, ‖avg univ (P.h z i) - frozenQ ω z r i‖ ≤ d
  residual : ℝ
  errorBudget : t + M*d + (n : ℝ)^2*b^2*rb + P.returnCost p + residual ≤ tol
  probabilityBudget : 4 * Real.exp (-(t^2)/(4*W)) + 1 / (n.factorial : ℝ) ≤ δ

variable {p : Separation P z} {tol δ : ℝ}

theorem Bounds.variance (b : Bounds P p tol δ) :
    ∑ j, ‖coeff (P.left z) (P.right z) j‖^2 * b.rb^2 ≤ b.W := by
  calc
    _ ≤ ∑ j, b.b^2 * ‖P.right z j ()‖^2 * b.rb^2 := by
      apply sum_le_sum
      intro i _
      rw [coeff, norm_mul, mul_pow]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (b.row i) 2)
          (sq_nonneg _)) (sq_nonneg _)
    _ ≤ _ := by
      rw [← Finset.sum_mul, ← Finset.mul_sum]
      exact le_trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left b.colMass (sq_nonneg _)) (sq_nonneg _)) b.varBudget

theorem Bounds.bias (b : Bounds P p tol δ) :
    ‖∑ j, coeff (P.left z) (P.right z) j *
       (avg univ (P.h z j) - frozenQ ω z r j)‖ ≤ b.M*b.d := by
  have hi := Finset.sum_mul_sq_le_sq_mul_sq univ
    (fun i => ‖P.left z () i‖) (fun i => ‖P.right z i ()‖)
  have he := hi.trans (mul_le_mul b.rowMass b.colMass (by positivity) b.M0)
  have h : ∑ i, ‖P.left z () i‖ * ‖P.right z i ()‖ ≤ b.M := by nlinarith [b.M0]
  refine (norm_sum_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right h b.d0))
  rw [Finset.sum_mul]
  apply sum_le_sum
  intro i _
  rw [norm_mul, coeff, norm_mul]
  exact mul_le_mul_of_nonneg_left (b.signed i) (by positivity)

/-- Construct the return chart. Only the frozen local comparison is
conditional on admissibility of the restored array. -/
def Bounds.chart (b : Bounds P p tol δ) (hz : 0 < z.im)
    (τ : Perms (Groups J) α → Lift H N) (hτ : ∀ σ, τ σ = orientedSwitch ω s r σ)
    (S : Finset (Perms (Groups J) α)) (R : ℕ)
    (compare : ∀ σ ∈ S,
      ‖Local.localEntry (τ σ) R x y z (Qedge ω z) - (P.A z)⁻¹ P.u P.t‖ ≤ b.residual) :
    Chart (Groups J) α κ ν
      (fun σ => green (adjacency (τ σ)) z x y)
      (fun σ => Local.localEntry (τ σ) R x y z (Qedge ω z)) S tol δ where
  a := P.a
  x := P.u
  y := P.t
  A := P.A z
  J := inc P.tail
  H := P.oldH z
  h := P.h z
  q := frozenQ ω z r
  C := 2*p.B
  ε := p.ε
  φ := p.φ
  exterior := (p.frame hz).exterior
  unitA := b.unit
  full := fun σ => (p.actual hz σ).1
  actual := fun σ => by rw [hτ]; exact (p.actual hz σ).2
  small := b.small
  n := b.n
  count := b.count
  b := b.b
  rb := b.rb
  b0 := b.b0
  rb0 := b.rb0
  row := b.row
  col := b.col
  off := b.off
  widths := fun _ => b.rb
  d := b.M*b.d
  t := b.t
  V := b.W
  t0 := b.t0
  V0 := b.W0
  centered := b.centered
  variance := b.variance
  bias := b.bias
  r := b.residual
  compare := compare
  errorBudget := b.errorBudget
  probabilityBudget := b.probabilityBudget


section Protocol
variable [NeZero N]

def modifications (J : PosEdge H → Type) [∀ e, Fintype (J e)] (α : Type) [Fintype α] :=
  4 * (Fintype.card (Groups J) : ℝ) * Fintype.card α

/-- Finite numerical data for a single accepted sample. No probability
of a completed graph is among these hypotheses. The new Green bound and
the frozen comparison are used only on return to the same witness. -/
structure Sample (ω : Lift H N) (s : Slots J α N) (r : Groups J → Bool)
    (x y : Local.Site V N) (R : ℕ) (z : ℂ) (tol δ : ℝ)
    (bad : Finset (Lift H N)) where
  Interior : Type
  Exterior : Type
  [iFin : Fintype Interior]
  [eFin : Fintype Exterior]
  [iEq : DecidableEq Interior]
  [eEq : DecidableEq Exterior]
  P : Sites Interior Exterior ω s r x y
  p : Separation P z
  t : ℝ
  bounds : Bounds P p t δ
  M : ℝ
  B : ℝ
  L : ℝ
  M0 : 0 ≤ M
  B0 : 0 ≤ B
  original : Residual.EntryBound ω z M
  edge : ∀ i j, ‖Qedge ω z i j‖ ≤ B
  returns : ∀ σ, let τ := orientedSwitch ω s r σ
    τ ∈ bad →
    Residual.EntryBound τ z M ∧
    (∀ i, ‖(Qvertex τ z i)⁻¹‖ ≤ B) ∧
    IsUnit (Local.ext τ R x y z (Qedge τ z)) ∧
    IsUnit (Local.ext τ R x y z (Qedge ω z)) ∧
    Local.Mass τ R x y z (Qedge τ z) L ∧ Local.Mass τ R x y z (Qedge ω z) L ∧
    ‖Local.localEntry τ R x y z (Qedge ω z) - (P.A z)⁻¹ P.u P.t‖ ≤ bounds.residual
  freeze : t + freezeCost N M (modifications J α) B z * L ≤ tol

variable {I A K : Lift H N → Type} [∀ a, Fintype (I a)] [∀ a, DecidableEq (I a)]
    [∀ a, Fintype (A a)] [∀ a, Nonempty (A a)] [∀ a, Fintype (K a)]
    {R : ℕ} {bad : Finset (Lift H N)}

set_option synthInstance.maxSize 750

local instance (priority := 2200) eraseDecidable (J : PosEdge H → Type) (α : Type) (N : ℕ) :
    DecidableEq ((Groups J → Bool) × (Groups J × α → V × Fin N) × Finset (Lift H N)) :=
  fun a b => Classical.propDecidable (a = b)

set_option maxHeartbeats 320000 in
/-- The completion in the abstract transfer theorem is the actual
simultaneous group switch. Its frozen comparison is transferred to the
restored empirical weights using the concrete incidence count. -/
def completeSample (hz : 0 < z.im)
    (D E : ∀ a, Finset (I a → A a)) (slots : Arrays D → Slots J α N)
    (rev : Arrays D → Groups J → Bool) (hr : Recovers D slots rev)
    (a : Arrays D) (T : Sample a.1 (slots a) (rev a) x y R z tol δ bad) :
    Completion (fiber (arrayErase D slots rev) (arrayErase D slots rev a) univ)
      (valid bad D E) (fun b => green (adjacency b.1) z x y)
      (fun b => Local.localEntry b.1 R x y z (Qedge b.1 z)) tol δ := by
  letI := T.iFin
  letI := T.eFin
  letI := T.iEq
  letI := T.eEq
  let e := arrayFiber D slots rev hr a
  let τ := fun σ => (e σ).val.1
  let S := univ.filter fun σ => (e σ).val ∈ valid bad D E
  have hτ (σ) : τ σ = orientedSwitch a.1 (slots a) (rev a) σ :=
    arrayFiber_apply D slots rev hr a σ
  have hc : ∀ σ ∈ S, ‖Local.localEntry (τ σ) R x y z (Qedge a.1 z) -
      (T.P.A z)⁻¹ T.P.u T.P.t‖ ≤ T.bounds.residual := by
    intro σ hσ
    have hb : τ σ ∈ bad := (mem_valid.mp (mem_filter.mp hσ).2).1
    rw [hτ] at hb ⊢
    exact (T.returns σ hb).2.2.2.2.2.2
  refine frozenCompletion (Ω := Arrays D) (I := Groups J) (A := α) (κ := T.Interior)
    (ν := T.Exterior) (tol := tol) (tol₀ := T.t) (δ := δ) (m := modifications J α)
    (K := T.L) (M := T.M) (B := T.B) a.1 Sigma.fst
    (fiber (arrayErase D slots rev) (arrayErase D slots rev a) univ) (valid bad D E) e R x y
    (T.bounds.chart hz τ hτ S R hc) hz T.M0 T.B0 T.original T.edge ?_ T.freeze
  intro b hb hc
  obtain ⟨σ, he⟩ := e.surjective ⟨b,hb⟩
  have he' : b.1 = orientedSwitch a.1 (slots a) (rev a) σ := by
    rw [← hτ]
    exact congrArg (fun t => t.val.1) he.symm
  have hb' := (mem_valid.mp hc).1
  dsimp only
  rw [he'] at hb' ⊢
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,_⟩ := T.returns σ hb'
  exact ⟨h₁,h₂,switch_edit _ _ _ _,h₃,h₄,h₅,h₆⟩

set_option maxHeartbeats 600000 in
/-- Construct the law required by G.improve from ordered arrays over
actual lifts. Erasure, completion and its full Green function are derived.
The combinatorial inputs are legality, restoration of the array on the
new graph, uniqueness of the ordering, and invariance of the pool sizes. -/
def switchLaw (hz : 0 < z.im)
    (D E : ∀ a, Finset (I a → A a)) (slots : Arrays D → Slots J α N)
    (rev : Arrays D → Groups J → Bool)
    (pool : ∀ a, (D a).Nonempty)
    (transport : ∀ a σ, ∃ b : Arrays D, b.1 = orientedSwitch a.1 (slots a) (rev a) σ ∧
      slots b = reslot (slots a) (rev a) σ ∧ rev b = rev a)
    (inj : ∀ a b, a.1 = b.1 → slots a = slots b → rev a = rev b → a = b)
    (preserve : ∀ a σ, (D (orientedSwitch a.1 (slots a) (rev a) σ)).card = (D a.1).card)
    (tests : ∀ a ∈ bad, CollarTests (I a) (A a) (K a))
    (legal : ∀ a (ha : a ∈ bad), (tests a ha).D = D a)
    (accept : ∀ a (ha : a ∈ bad), (tests a ha).A = E a)
    (samples : ∀ a : Arrays D, a.1 ∈ bad → a.2.val ∈ E a.1 →
      Sample a.1 (slots a) (rev a) x y R z tol δ bad) :
    Law bad (fun ω => green (adjacency ω) z x y)
      (fun ω => Local.localEntry ω R x y z (Qedge ω z)) tol δ := by
  letI : Fintype ((Groups J → Bool) × (Groups J × α → V × Fin N) × Finset (Lift H N)) :=
    Fintype.ofFinite _
  have hr := recovers_of_transport D slots rev transport inj
  refine orderedLaw D E (arrayErase D slots rev) pool ?_ tests legal accept
    (fun a hb he => completeSample hz D E slots rev hr a (samples a hb he))
  intro a b he
  let e := arrayFiber D slots rev hr b
  have ha : a ∈ fiber (arrayErase D slots rev) (arrayErase D slots rev b) univ :=
    mem_fiber.mpr ⟨mem_univ _,he⟩
  obtain ⟨σ, he'⟩ := e.surjective ⟨a,ha⟩
  have ha' : a.1 = orientedSwitch b.1 (slots b) (rev b) σ :=
    (congrArg (fun t => t.val.1) he'.symm).trans (arrayFiber_apply D slots rev hr b σ)
  rw [ha', preserve]

end Protocol
end RandomLift.Green
end
