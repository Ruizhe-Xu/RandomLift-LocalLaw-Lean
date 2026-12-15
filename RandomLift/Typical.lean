import RandomLift.Exposure
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Finite typical-geometry estimate

We use tuples of separated cyclic centres directly. This avoids any
enumeration of oriented representatives of an undirected cycle.
-/

noncomputable section
open Finset SimpleGraph
open scoped Classical

namespace RandomLift.Exposure

variable {X : Type*} [Fintype X] {G : SimpleGraph X} {x : X} {r n : ℕ}

private theorem edge_count {p : X → X} {t : Finset (Sym2 X)} (hx : p x = x)
    (hcov : ∀ a ∈ ball G x r, ∀ b ∈ ball G x r, G.Adj a b → linked p t a b) :
    (G.induce (ball G x r)).edgeFinset.card ≤ Fintype.card (ball G x r) - 1 + t.card := by
  let c : ball G x r := ⟨x,center_mem_ball ..⟩
  let f (a : ball G x r) := s(a.1,p a.1)
  let g := Sym2.map (fun a : ball G x r => a.1)
  have hinj : Function.Injective g := Sym2.map.injective Subtype.val_injective
  let S := (univ.erase c).image f
  have hmem (a b : ball G x r) (hab : G.Adj a b) (hp : p a = b) :
      s(a.1,b.1) ∈ S := by
    have hne : a ≠ c := by
      intro h
      subst a
      exact hab.ne (hx.symm.trans hp)
    exact mem_image.mpr ⟨a,mem_erase.mpr ⟨hne,mem_univ _⟩,by simp only [f,hp]⟩
  have hsub : ((G.induce (ball G x r)).edgeFinset.image g) ⊆ S ∪ t := by
    intro e he
    obtain ⟨e,hf,rfl⟩ := mem_image.mp he
    induction e using Sym2.ind with
    | _ a b =>
      have hmem' := mem_edgeFinset.mp hf
      have hab : G.Adj a b := hmem'
      change s(a.1,b.1) ∈ S ∪ t
      apply mem_union.mpr
      rcases hcov _ a.2 _ b.2 hab with hp | hp | hp
      · exact Or.inl (hmem a b hab hp)
      · rw [Sym2.eq_swap]
        exact Or.inl (hmem b a hab.symm hp)
      · exact Or.inr hp
  rw [← card_image_of_injective _ hinj]
  apply ((card_le_card hsub).trans (card_union_le _ _)).trans
  have hs : S.card ≤ Fintype.card (ball G x r) - 1 := by
    apply card_image_le.trans
    rw [card_erase_of_mem (mem_univ c),card_univ]
  exact Nat.add_le_add_right hs _

theorem two_of_multiple (h : ¬ AtMostOneCycle (G.induce (ball G x r))) :
    excess G (fun _ : Fin 1 => x) r 2 := by
  intro p t hp hcov
  have hcard := edge_count (x := x) (hp 0) (hcov 0)
  have hn := mt (atMostOneCycle_iff_card (induced_ball_connected G x r)).mpr h
  have : Nonempty (ball G x r) := ⟨⟨x,center_mem_ball ..⟩⟩
  have := Fintype.card_pos (α := ball G x r)
  omega

private theorem hit_of_cycle {p : X → X} {t : Finset (Sym2 X)} (hx : p x = x)
    (hcov : ∀ a ∈ ball G x r, ∀ b ∈ ball G x r, G.Adj a b → linked p t a b)
    (h : x ∈ badCenters G r) :
    ∃ a ∈ ball G x r, ∃ b ∈ ball G x r, s(a,b) ∈ t := by
  by_contra hn
  have hc : ∀ a ∈ ball G x r, ∀ b ∈ ball G x r, G.Adj a b → linked p ∅ a b := by
    intro a ha b hb hab
    rcases hcov _ ha _ hb hab with h' | h' | h'
    · exact Or.inl h'
    · exact Or.inr (Or.inl h')
    · exact (hn ⟨a,ha,b,hb,h'⟩).elim
  have hcard := edge_count hx hc
  rw [card_empty,add_zero] at hcard
  obtain ⟨T,hT,ht⟩ := (induced_ball_connected G x r).exists_isTree_le
  rw [← ht.card_edgeFinset, Nat.add_sub_cancel] at hcard
  have heq := edgeFinset_inj.mp (eq_of_subset_of_card_le (edgeFinset_mono hT) hcard)
  exact (mem_badCenters.mp h) (heq ▸ ht.IsAcyclic)

def separated (G : SimpleGraph X) (r : ℕ) (c : Fin n → X) : Prop :=
  (∀ i, c i ∈ badCenters G r) ∧ ∀ i j, i ≠ j → c j ∉ ball G (c i) (r+r)

/-- Distinct separated cyclic balls each contribute their own collision. -/
theorem separated_excess {c : Fin n → X} (h : separated G r c) : excess G c r n := by
  intro p t hp hcov
  choose a ha b hb he using fun i => hit_of_cycle (hp i) (hcov i) (h.1 i)
  let f (i : Fin n) := s(a i,b i)
  have hinj : Function.Injective f := by
    intro i j hij
    by_contra hn
    apply h.2 i j hn
    rcases Sym2.eq_iff.mp hij with h | h
    · exact ball_trans ((h.1 ▸ ha i) : a j ∈ ball G (c i) r) (ball_symm (ha j))
    · exact ball_trans ((h.1 ▸ ha i) : b j ∈ ball G (c i) r) (ball_symm (hb j))
  have hsub : univ.image f ⊆ t := image_subset_iff.mpr fun i _ => he i
  simpa only [card_image_of_injective _ hinj,card_univ,Fintype.card_fin] using card_le_card hsub

private theorem mass_sum {α : Type*} [Fintype α] (P : α → Prop) :
    mass (univ.filter P) = ∑ a, if P a then (1:ℝ) else 0 := by
  simp [mass, ← sum_filter]

private theorem extend_tuple {c : Fin n → X} (h : separated G r c)
    (hy : x ∈ badCenters G r) (hf : ∀ i, x ∉ ball G (c i) (r+r)) :
    separated G r (Fin.cons x c) := by
  constructor
  · intro i
    cases i using Fin.cases with
    | zero => simpa using hy
    | succ i => simpa using h.1 i
  · intro i j hij
    cases i using Fin.cases <;> cases j using Fin.cases
    · exact (hij rfl).elim
    · rename_i j
      simp only [Fin.cons_zero,Fin.cons_succ]
      exact fun hh => hf j (ball_symm hh)
    · rename_i i
      simpa using hf i
    · rename_i i j
      simpa using h.2 i j (fun h => hij (congrArg Fin.succ h))

theorem separated_count {L : ℝ} (hL : 0 ≤ L) (hmany : 2*L ≤ mass (badCenters G r))
    {B : ℕ} (hB : ∀ x, (ball G x (r+r)).ncard ≤ B)
    (hn : (n : ℝ) * B ≤ L) :
    L^n ≤ mass (univ.filter fun c : Fin n → X => separated G r c) := by
  induction n with
  | zero =>
    have h : ∀ c : Fin 0 → X, separated G r c :=
      fun _ => ⟨fun i => i.elim0,fun i => i.elim0⟩
    simp [h,mass]
  | succ n ih =>
    have hn' : (n : ℝ) * B ≤ L := by
      push_cast at hn
      linarith [Nat.cast_nonneg (α := ℝ) B]
    specialize ih hn'
    rw [mass_sum] at ih
    rw [mass_sum, ← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => X)),
      Fintype.sum_prod_type, sum_comm,pow_succ]
    apply (mul_le_mul_of_nonneg_right ih hL).trans
    rw [sum_mul]
    refine sum_le_sum fun c _ => ?_
    change (if separated G r c then (1:ℝ) else 0) * L ≤
      ∑ x, if separated G r (Fin.cons x c) then (1:ℝ) else 0
    by_cases hc : separated G r c
    · rw [if_pos hc,one_mul,← mass_sum]
      let f (i : Fin n) := (ball G (c i) (r+r)).toFinite.toFinset
      let F := univ.biUnion f
      have hsize : F.card ≤ n*B := by
        apply card_biUnion_le.trans
        have h : ∀ i ∈ univ, (f i).card ≤ B := by
          intro i _
          rw [← Set.ncard_eq_toFinset_card]
          exact hB _
        simpa only [card_univ,Fintype.card_fin,smul_eq_mul] using sum_le_card_nsmul _ _ _ h
      have hsub : badCenters G r \ F ⊆ univ.filter fun x => separated G r (Fin.cons x c) := by
        intro x hx
        obtain ⟨hy,hf⟩ := mem_sdiff.mp hx
        refine mem_filter.mpr ⟨mem_univ _,extend_tuple hc hy ?_⟩
        exact fun i h => hf (mem_biUnion.mpr ⟨i,mem_univ _,(Set.Finite.mem_toFinset _).mpr h⟩)
      have htot : (badCenters G r).card ≤
          (univ.filter fun x => separated G r (Fin.cons x c)).card + n*B :=
        card_le_card_sdiff_add_card.trans (Nat.add_le_add (card_le_card hsub) hsize)
      have htot' : mass (badCenters G r) ≤
          mass (univ.filter fun x => separated G r (Fin.cons x c)) + (n:ℝ)*B := by
        unfold mass
        exact_mod_cast htot
      linarith only [hmany,hn',htot']
    · rw [if_neg hc,zero_mul]
      exact sum_nonneg fun _ _ => by split <;> norm_num

private theorem double_count {α ι : Type*} [Fintype α] [Fintype ι]
    {P : α → Prop} {Q : α → ι → Prop} {L b : ℝ}
    (hP : ∀ a, P a → L ≤ mass (univ.filter (Q a)))
    (hQ : ∀ i, mass (univ.filter fun a => Q a i) ≤ b) :
    mass (univ.filter P) * L ≤ Fintype.card ι * b := by
  rw [mass_sum,sum_mul]
  calc
    _ ≤ ∑ a, mass (univ.filter (Q a)) := by
      refine sum_le_sum fun a _ => ?_
      split
      · rw [one_mul]
        exact hP a ‹_›
      · rw [zero_mul]
        exact Nat.cast_nonneg _
    _ = ∑ i, mass (univ.filter fun a => Q a i) := by
      simp only [mass_sum]
      rw [sum_comm]
    _ ≤ _ := by
      simpa only [card_univ,nsmul_eq_mul] using sum_le_card_nsmul univ _ b (fun i _ => hQ i)

variable {V : Type*} [LinearOrder V] [Fintype V] {H : SimpleGraph V} [DecidableRel H.Adj]
    {N R : ℕ}

private theorem mass_mono {α : Type*} {s t : Finset α} (h : s ⊆ t) :
    mass s ≤ mass t := Nat.cast_le.mpr (card_le_card h)

def multiple (ω : Lift H N) (R : ℕ) : Prop :=
  ∃ x, ¬AtMostOneCycle ((liftGraph ω).induce (ball (liftGraph ω) x R))

/-- F.collision, before asymptotic simplification. -/
theorem multiple_bound (H : SimpleGraph V) [DecidableRel H.Adj] (N R : ℕ)
    (hd : 3 ≤ H.maxDegree) (hM : volume H.maxDegree R < N) :
    mass (univ.filter fun ω : Lift H N => multiple ω R) ≤
      ((Fintype.card V*N : ℕ) : ℝ) * tail N (volume H.maxDegree R) 2 *
        (Fintype.card (Lift H N) : ℝ) := by
  let Q := fun (ω : Lift H N) (x : XN V N) =>
    excess (liftGraph ω) (fun _ : Fin 1 => x) R 2
  have hP : ∀ ω : Lift H N, multiple ω R → 1 ≤ mass (univ.filter (Q ω)) := by
    rintro ω ⟨x,hx⟩
    have hpos : 1 ≤ (univ.filter (Q ω)).card :=
      card_pos.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,two_of_multiple hx⟩⟩
    unfold mass
    exact_mod_cast hpos
  have hQ (x : XN V N) : mass (univ.filter fun ω : Lift H N => Q ω x) ≤
      tail N (volume H.maxDegree R) 2 * (Fintype.card (Lift H N) : ℝ) := by
    simpa only [one_mul] using
      excess_bound H (fun _ : Fin 1 => x) R 2 hd (by simpa only [one_mul] using hM)
  simpa only [XN,Fintype.card_prod,Fintype.card_fin,mul_one,mul_assoc] using
    double_count hP hQ

def many (ω : Lift H N) (R : ℕ) (c : ℝ) : Prop :=
  (N : ℝ)^c < mass (badCenters (liftGraph ω) R)

/-- The second contribution uses the n-th moment of the number of separated
cyclic centres. The threshold is counted before taking the probability. -/
theorem many_bound (H : SimpleGraph V) [DecidableRel H.Adj] (N R n : ℕ) (c : ℝ)
    (hd : 3 ≤ H.maxDegree) (hN : n*volume H.maxDegree R < N)
    (hL : (n:ℝ)*(((H.maxDegree+1)*(H.maxDegree-1)^(R+R):ℕ):ℝ) ≤ (N:ℝ)^c / 2) :
    mass (univ.filter fun ω : Lift H N => many ω R c) ≤
      (((Fintype.card V*N : ℕ):ℝ)^n * tail N (n*volume H.maxDegree R) n /
        ((N:ℝ)^c / 2)^n) * (Fintype.card (Lift H N) : ℝ) := by
  let Q := fun (ω : Lift H N) (u : Fin n → XN V N) => separated (liftGraph ω) R u
  have hN' : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hP : ∀ ω : Lift H N, many ω R c → ((N:ℝ)^c/2)^n ≤ mass (univ.filter (Q ω)) := by
    intro ω hm
    unfold many at hm
    exact separated_count (by positivity) (by linarith only [hm]) (fun x =>
      lift_ball_card_le ω hd x (R+R)) hL
  have hQ (u : Fin n → XN V N) : mass (univ.filter fun ω => Q ω u) ≤
      tail N (n*volume H.maxDegree R) n * (Fintype.card (Lift H N) : ℝ) := by
    apply le_trans _ (excess_bound H u R n hd hN)
    apply mass_mono
    intro ω hω
    exact mem_filter.mpr ⟨mem_univ _,separated_excess (mem_filter.mp hω).2⟩
  have hb := double_count hP hQ
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_assoc]
  simpa only [XN,Fintype.card_fun,Fintype.card_prod,Fintype.card_fin,Nat.cast_pow] using hb

/-- Explicit error term, valid at finite N. Here n is any moment order
satisfying the two capacity inequalities in typical_estimate. -/
def geometryError (h D N R n : ℕ) (c : ℝ) : ℝ :=
  ((h*N : ℕ) : ℝ) * tail N (volume D R) 2 +
  (((h*N : ℕ):ℝ)^n * tail N (n*volume D R) n / ((N:ℝ)^c / 2)^n)

theorem geometryError_nonneg (h D N R n : ℕ) (c : ℝ) :
    0 ≤ geometryError h D N R n c := by
  unfold geometryError tail cost
  positivity

/-- F.typical. The actual number of good labelled lifts, with no probabilistic
premises. This form feeds directly into conditioning on the geometry event. -/
theorem typical_estimate (H : SimpleGraph V) [DecidableRel H.Adj] (N R n : ℕ) (c : ℝ)
    (hd : 3 ≤ H.maxDegree) (hM : volume H.maxDegree R < N)
    (hN : n*volume H.maxDegree R < N)
    (hL : (n:ℝ)*(((H.maxDegree+1)*(H.maxDegree-1)^(R+R):ℕ):ℝ) ≤ (N:ℝ)^c / 2) :
    (1 - geometryError (Fintype.card V) H.maxDegree N R n c) *
      (Fintype.card (Lift H N):ℝ) ≤ ((barOmega H N R c).card:ℝ) := by
  let A := univ.filter fun ω : Lift H N => multiple ω R
  let B := univ.filter fun ω : Lift H N => many ω R c
  have hsub : (univ : Finset (Lift H N)) ⊆ barOmega H N R c ∪ (A ∪ B) := by
    intro ω _
    by_cases ha : multiple ω R
    · exact mem_union.mpr (Or.inr (mem_union.mpr
        (Or.inl (mem_filter.mpr ⟨mem_univ _,ha⟩))))
    by_cases hb : many ω R c
    · exact mem_union.mpr (Or.inr (mem_union.mpr
        (Or.inr (mem_filter.mpr ⟨mem_univ _,hb⟩))))
    exact mem_union.mpr (Or.inl (barOmega_mem.mpr
      ⟨fun x => by_contra fun hn => ha ⟨x,hn⟩, le_of_not_gt hb⟩))
  have hcnt := (card_le_card hsub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left (card_union_le A B) _))
  rw [card_univ] at hcnt
  have hreal : (Fintype.card (Lift H N) : ℝ) ≤
      (barOmega H N R c).card + (mass A + mass B) := by
    unfold mass
    exact_mod_cast hcnt
  have hbound : mass A + mass B ≤ geometryError (Fintype.card V) H.maxDegree N R n c *
      (Fintype.card (Lift H N):ℝ) := by
    rw [geometryError,add_mul]
    exact add_le_add (multiple_bound H N R hd hM) (many_bound H N R n c hd hN hL)
  linarith only [hreal,hbound]

end RandomLift.Exposure
