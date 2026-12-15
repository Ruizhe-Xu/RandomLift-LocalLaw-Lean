import RandomLift.Uniform
import RandomLift.Tree
import RandomLift.Geometry
import RandomLift.Residual

/-! Concrete realisation of the three tests on labelled lifts.
The matrix for each ball is padded by an isolated block −zI off the ball.
All weights are attached to *directed* missing slots. -/
noncomputable section
open Finset
open scoped Classical
namespace RandomLift.Local
open Continuation

variable {V : Type*} [LinearOrder V] [Fintype V] {H : SimpleGraph V} [DecidableRel H.Adj]
  {N : ℕ}

abbrev Site (V : Type*) (N : ℕ) := V × Fin N
abbrev Weight (V : Type*) := V → V → ℂ

structure Physical (H : SimpleGraph V) where
  edge : ℂ → Weight V
  vertex : ℂ → V → ℂ
  off : ∀ z i j, ¬H.Adj i j → edge z i j = 0
  vpos : ∀ z : ℂ, 0 < z.im → ∀ i, 0 < (vertex z i).im
  epos : ∀ z : ℂ, 0 < z.im → ∀ i j, H.Adj i j → 0 < (edge z i j).im
  vdyson : ∀ z : ℂ, 0 < z.im → ∀ i, -1 / vertex z i = z + ∑ j, edge z i j
  edyson : ∀ z : ℂ, 0 < z.im → ∀ i j, H.Adj i j →
    -1 / edge z i j = z + outgoingExcept (edge z) i j

variable (ω : Lift H N) (r : ℕ) (x y : Site V N) (m : Physical H) (z : ℂ)

def patch := pairBall (liftGraph ω) x y r

def slots (u : Site V N) : Finset (V × V) :=
  univ.filter (fun e => e.1 = u.1 ∧ H.Adj u.1 e.2 ∧ u ∈ patch ω r x y ∧
    (e.2, edgePerm ω u.1 e.2 u.2) ∉ patch ω r x y)

def cutMatrix : Matrix (Site V N) (Site V N) ℂ :=
  Matrix.of fun i j => if i ∈ patch ω r x y ∧ j ∈ patch ω r x y then adjacency ω i j else 0

def ext (q : Weight V) :=
  Tree.extension (cutMatrix ω r x y) (slots ω r x y) (Function.uncurry q) z

def localEntry (q : Weight V) := (ext ω r x y z q)⁻¹ x y
def localGreen := localEntry ω r x y z (m.edge z)

def gap (q p : Weight V) : ℝ :=
  max₀ univ (fun e : V × V => ‖q e.1 e.2 - p e.1 e.2‖)

def directed := gap (Qedge ω z) (m.edge z)
def residue : ℝ := max₀ univ (fun e : V × V =>
  if H.Adj e.1 e.2 then ‖Residual.edgeR ω z e.1 e.2‖ else 0)

def discrepancy : ℝ := max₀ univ (fun e : Site V N × Site V N =>
  ‖green (adjacency ω) z e.1 e.2 - localEntry ω r e.1 e.2 z (Qedge ω z)‖)

def Admissible : Prop :=
  (∀ i j, H.Adj i j → Qedge ω z i j ≠ 0) ∧
  ∀ x y, IsUnit (ext ω r x y z (Qedge ω z))

def tests (B : Scale.Bands) (ε : ℂ → ℝ) : Tests where
  B := B
  ε := ε
  U := directed ω m
  ρ := residue ω
  Λ := discrepancy ω r
  guard := Admissible ω r

omit [LinearOrder V] in
theorem gap_le {q p : Weight V} {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ i j, ‖q i j - p i j‖ ≤ b) : gap q p ≤ b :=
  max₀_le hb fun e _ => h e.1 e.2

omit [LinearOrder V] in
theorem gap_entry (q p : Weight V) (i j : V) : ‖q i j - p i j‖ ≤ gap q p := by
  unfold gap
  exact le_max₀ (s := univ) (i := (i,j)) (fun e : V × V => ‖q e.1 e.2 - p e.1 e.2‖) (mem_univ (i,j))

theorem directed_bound (i j : V) : ‖Qedge ω z i j - m.edge z i j‖ ≤ directed ω m z :=
  gap_entry _ _ i j

theorem discrepancy_bound :
    ‖green (adjacency ω) z x y - localEntry ω r x y z (Qedge ω z)‖ ≤ discrepancy ω r z := by
  unfold discrepancy
  exact le_max₀ (s := univ) (i := (x,y)) (fun e : Site V N × Site V N =>
    ‖green (adjacency ω) z e.1 e.2 - localEntry ω r e.1 e.2 z (Qedge ω z)‖) (mem_univ (x,y))

theorem residue_bound {i j : V} (h : H.Adj i j) :
    ‖Residual.edgeR ω z i j‖ ≤ residue ω z := by
  unfold residue
  simpa only [if_pos h] using le_max₀ (fun e : V × V =>
    if H.Adj e.1 e.2 then ‖Residual.edgeR ω z e.1 e.2‖ else 0) (mem_univ (i,j))

/-- The two weighted square-mass bounds needed at the two centres. -/
def Mass (q : Weight V) (M : ℝ) : Prop :=
  (∑ u, ((slots ω r x y u).card : ℝ) * ‖(ext ω r x y z q)⁻¹ x u‖^2 ≤ M) ∧
  (∑ u, ((slots ω r x y u).card : ℝ) * ‖(ext ω r x y z q)⁻¹ u y‖^2 ≤ M)

theorem change {p q : Weight V} {u M : ℝ}
    (hp : IsUnit (ext ω r x y z p)) (hq : IsUnit (ext ω r x y z q))
    (mp : Mass ω r x y z p M) (mq : Mass ω r x y z q M)
    (hu : 0 ≤ u) (he : ∀ i j, ‖p i j - q i j‖ ≤ u) :
    ‖localEntry ω r x y z p - localEntry ω r x y z q‖ ≤ u*M := by
  let A := ext ω r x y z p
  let B := ext ω r x y z q
  let D := max (∑ v, ‖A⁻¹ x v‖ ^ 2) (∑ v, ‖B⁻¹ v y‖ ^ 2)
  have hd (i : Site V N) := Tree.slotVariation (slots ω r x y)
    (q := Function.uncurry p) (p := Function.uncurry q) (fun e => he e.1 e.2) z z i
  have h := Tree.zchange (b := fun i => ((slots ω r x y i).card : ℝ))
    (D := D) x y hp hq (Tree.extensionDifference _ _ _ _ _ _)
    (fun i => by positivity) hu (norm_nonneg (z-z)) hd mp.1 mq.2
    (le_max_left ..) (le_max_right ..)
  simpa only [sub_self,norm_zero,zero_mul,add_zero,localEntry] using h

/-- A finite, directly checkable comparison criterion derived from T.perturb. -/
structure Kernel (M : ℝ) : Prop where
  phys : ∀ x y, IsUnit (ext ω r x y z (m.edge z))
  mass : ∀ x y, Mass ω r x y z (m.edge z) M
  empirical : ∀ x y, Mass ω r x y z (Qedge ω z) M
  diag : ∀ x, ‖localGreen ω r x x m z‖ ≤ M

variable [NeZero N]

theorem vertex_error {b M : ℝ} (hz : 0 < z.im) (hb : 0 ≤ b) (hM : 0 ≤ M)
    (hm : ∀ i, ‖m.vertex z i‖ ≤ M) (hu : directed ω m z ≤ b)
    (hs : M * (Fintype.card V * b) ≤ 1/2) (i : V) :
    ‖Qvertex ω z i - m.vertex z i‖ ≤ (2*M^2*Fintype.card V) * b := by
  let s := ∑ j, (Qedge ω z i j - m.edge z i j)
  have hsum : ‖s‖ ≤ Fintype.card V * b := by
    refine (norm_sum_le _ _).trans ?_
    simpa only [sum_const,card_univ,nsmul_eq_mul] using sum_le_sum
      (s := univ) (fun j _ => (directed_bound ω m z i j).trans hu)
  have hn : m.vertex z i ≠ 0 := by
    intro h
    have h' := m.vpos z hz i
    simp [h] at h'
  have he : 1 / Qvertex ω z i = 1 / m.vertex z i - s := by
    have hq := empirical_reconstruction ω hz i
    have h := m.vdyson z hz i
    rw [neg_div] at hq h
    unfold s
    rw [sum_sub_distrib]
    linear_combination h - hq
  rw [(Algebra.vertex_shift (Qvertex_ne_zero ω hz i) hn he).2.2,
    norm_div, norm_mul, norm_pow]
  have hd : 1/2 ≤ ‖1 - m.vertex z i * s‖ := by
    have h := norm_sub_norm_le (1 : ℂ) (m.vertex z i * s)
    rw [norm_one,norm_mul] at h
    linarith only [h, (mul_le_mul (hm i) hsum (norm_nonneg _) hM).trans hs]
  refine (div_le_iff₀ (by linarith : 0 < ‖1 - m.vertex z i * s‖)).mpr ?_
  refine (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hm i) 2)
    hsum (norm_nonneg _) (sq_nonneg _)).trans ?_
  exact le_trans (by ring_nf; exact le_rfl) (mul_le_mul_of_nonneg_left hd
    (show 0 ≤ 2*M^2*(Fintype.card V : ℝ)*b by positivity))

end RandomLift.Local
