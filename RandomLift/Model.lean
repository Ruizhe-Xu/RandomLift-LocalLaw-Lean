import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.Data.Complex.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.BigOperators

/-!
# The finite labelled lift space (F.model, F.reveal)

A sample specifies one permutation per unoriented edge. The fixed order on the
base is only used to choose the stored orientation. No connectedness of the
lift is required.
-/

noncomputable section

open Finset SimpleGraph

namespace RandomLift

variable {V : Type*} [LinearOrder V] {H : SimpleGraph V} [DecidableRel H.Adj] {N : ℕ}

/-- The unique increasing orientation of each undirected edge. -/
abbrev PosEdge (H : SimpleGraph V) := {e : V × V // H.Adj e.1 e.2 ∧ e.1 < e.2}

/-- The actual sample space of labelled lifts, with sheet labels in Fin N. -/
abbrev Lift (H : SimpleGraph V) (N : ℕ) := PosEdge H → Equiv.Perm (Fin N)

/-- A directed edge acts by a bijection. We extend by identity off the edges;
adjacency always requires the edge test separately. -/
def edgePerm (ω : Lift H N) (i j : V) : Equiv.Perm (Fin N) :=
  if h : H.Adj i j ∧ i < j then ω ⟨(i,j),h⟩
  else if h : H.Adj j i ∧ j < i then (ω ⟨(j,i),h⟩).symm
  else Equiv.refl _

theorem edgePerm_pos (ω : Lift H N) (e : PosEdge H) :
    edgePerm ω e.1.1 e.1.2 = ω e := by
  rw [edgePerm, dif_pos e.2]

theorem edgePerm_reverse (ω : Lift H N) (i j : V) :
    edgePerm ω j i = (edgePerm ω i j).symm := by
  by_cases hij : H.Adj i j ∧ i < j
  · have hji : ¬(H.Adj j i ∧ j < i) := fun h => (not_lt_of_ge hij.2.le) h.2
    simp [edgePerm, hij, hji]
  · by_cases hji : H.Adj j i ∧ j < i
    · simp [edgePerm, hij, hji]
    · simp [edgePerm, hij, hji]

@[simp] theorem edgePerm_reverse_apply (ω : Lift H N) (i j : V) (a : Fin N) :
    edgePerm ω j i (edgePerm ω i j a) = a := by
  rw [edgePerm_reverse ω i j, Equiv.symm_apply_apply]

/-- The simple graph determined by the lift. -/
def liftGraph (ω : Lift H N) : SimpleGraph (V × Fin N) where
  Adj x y := H.Adj x.1 y.1 ∧ edgePerm ω x.1 y.1 x.2 = y.2
  symm := by
    intro x y h
    exact ⟨h.1.symm, by rw [← h.2, edgePerm_reverse_apply]⟩
  loopless := by
    intro x h
    exact h.1.ne rfl

instance instDecidableAdjLift (ω : Lift H N) : DecidableRel (liftGraph ω).Adj :=
  fun x y => inferInstanceAs (Decidable (H.Adj x.1 y.1 ∧ edgePerm ω x.1 y.1 x.2 = y.2))

theorem liftGraph_adj (ω : Lift H N) (x y : V × Fin N) :
    (liftGraph ω).Adj x y ↔ H.Adj x.1 y.1 ∧ edgePerm ω x.1 y.1 x.2 = y.2 := Iff.rfl

/-- Each base neighbor has exactly one preimage in the neighborhood. -/
theorem unique_neighbor (ω : Lift H N) {i j : V} (hij : H.Adj i j) (a : Fin N) :
    ∃! b : Fin N, (liftGraph ω).Adj (i,a) (j,b) :=
  ⟨edgePerm ω i j a, ⟨hij,rfl⟩, fun _ h => h.2.symm⟩

/-- Distinct matching assignments produce distinct labelled graphs. -/
theorem liftGraph_injective : Function.Injective (liftGraph (H := H) (N := N)) := by
  intro ω τ h
  funext e
  apply Equiv.ext
  intro a
  have ha : (liftGraph ω).Adj (e.1.1,a) (e.1.2, edgePerm ω e.1.1 e.1.2 a) :=
    ⟨e.2.1,rfl⟩
  rw [h] at ha
  have hb : edgePerm τ e.1.1 e.1.2 a = edgePerm ω e.1.1 e.1.2 a := ha.2
  rw [edgePerm_pos τ e, edgePerm_pos ω e] at hb
  exact hb.symm

/-- Projection is a graph homomorphism. -/
def projection (ω : Lift H N) : liftGraph ω →g H where
  toFun := Prod.fst
  map_rel' h := h.1

/-- The endpoint sheet and the lifted walk, bundled to retain both endpoints. -/
def liftWalk (ω : Lift H N) {i j : V} (p : H.Walk i j) (a : Fin N) :
    Σ b : Fin N, (liftGraph ω).Walk (i,a) (j,b) :=
  match p with
  | .nil => ⟨a, .nil⟩
  | .cons' u v _ h w =>
    let q := liftWalk ω w (edgePerm ω u v a)
    ⟨q.1, .cons (v := (v,edgePerm ω u v a)) ⟨h,rfl⟩ q.2⟩

@[simp] theorem project_liftWalk (ω : Lift H N) {i j : V} (p : H.Walk i j) (a : Fin N) :
    (liftWalk ω p a).2.map (projection ω) = p := by
  induction p generalizing a with
  | nil => rfl
  | cons h p ih =>
    simp only [liftWalk, Walk.map_cons, ih]

theorem lift_projectWalk (ω : Lift H N) {x y : V × Fin N} (p : (liftGraph ω).Walk x y) :
    liftWalk ω (p.map (projection ω)) x.2 = ⟨y.2, p⟩ := by
  induction p with
  | nil => rfl
  | @cons x y z h p ih =>
    obtain ⟨i,a⟩ := x
    obtain ⟨j,b⟩ := y
    obtain ⟨k,c⟩ := z
    have hab : edgePerm ω i j a = b := h.2
    subst b
    simp only [Walk.map_cons, liftWalk]
    exact congrArg
      (fun q : Σ d : Fin N, (liftGraph ω).Walk (j,edgePerm ω i j a) (k,d) =>
        (⟨q.1, Walk.cons h q.2⟩ : Σ d : Fin N, (liftGraph ω).Walk (i,a) (k,d))) ih

/-- Actual walk lifting in the graph library, with uniqueness of the endpoint
and the entire walk. There is no path simplicity assumption. -/
theorem existsUnique_liftWalk (ω : Lift H N) {i j : V} (p : H.Walk i j) (a : Fin N) :
    ∃! q : Σ b : Fin N, (liftGraph ω).Walk (i,a) (j,b),
      q.2.map (projection ω) = p := by
  refine ⟨liftWalk ω p a, project_liftWalk ω p a, ?_⟩
  rintro ⟨b,q⟩ hq
  rw [← hq]
  exact (lift_projectWalk ω q).symm

/-- Complex-valued unnormalised adjacency of the lift. -/
def adjacency (ω : Lift H N) : Matrix (V × Fin N) (V × Fin N) ℂ :=
  (liftGraph ω).adjMatrix ℂ

theorem adjacency_symm (ω : Lift H N) : (adjacency ω).IsSymm :=
  (liftGraph ω).isSymm_adjMatrix

theorem adjacency_hermitian (ω : Lift H N) : (adjacency ω).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro x y
  rw [(adjacency_symm ω).apply x y]
  simp only [adjacency, adjMatrix_apply]
  split <;> simp

variable [Fintype V]

theorem adjacency_mul_apply (ω : Lift H N)
    (B : Matrix (V × Fin N) (V × Fin N) ℂ) (i : V) (a : Fin N) (y : V × Fin N) :
    (adjacency ω * B) (i,a) y =
      ∑ j : V, if H.Adj i j then B (j,edgePerm ω i j a) y else 0 := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : H.Adj i j <;> simp [adjacency, liftGraph_adj, h, ite_mul]

/-- The cardinality giving the normalization of the uniform law. -/
theorem card_lift (H : SimpleGraph V) [DecidableRel H.Adj] (N : ℕ) :
    Fintype.card (Lift H N) = N.factorial ^ Fintype.card (PosEdge H) := by
  rw [Fintype.card_fun, Fintype.card_perm, Fintype.card_fin]

def liftProb (S : Finset (Lift H N)) : ℝ :=
  (S.card : ℝ) / Fintype.card (Lift H N)

@[simp] theorem liftProb_univ (H : SimpleGraph V) [DecidableRel H.Adj] (N : ℕ) :
    liftProb (H := H) (N := N) univ = 1 := by
  have h : (Fintype.card (Lift H N) : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  rw [liftProb, card_univ, div_self h]

theorem liftProb_singleton (ω : Lift H N) :
    liftProb {ω} = 1 / ((N.factorial : ℝ) ^ Fintype.card (PosEdge H)) := by
  simp only [liftProb, card_lift, card_singleton, Nat.cast_one, Nat.cast_pow]

end RandomLift
