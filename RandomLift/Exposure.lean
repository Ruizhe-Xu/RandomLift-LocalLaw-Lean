import RandomLift.Geometry
import RandomLift.Revelation
import Mathlib.Tactic.Linarith

/-!
# Adaptive exploration

The induction carries all completions of the exposed pairs, a set of
discovered vertices and a parent map. An edge to an old vertex can be
charged to an exceptional edge. The order of fresh queries may depend
on the history, since the induction works separately in each cylinder.
-/

noncomputable section
open Finset SimpleGraph
open scoped Classical

namespace RandomLift.Exposure

variable {X : Type*} {n : ℕ}

def linked (p : X → X) (t : Finset (Sym2 X)) (x y : X) : Prop :=
  p x = y ∨ p y = x ∨ s(x,y) ∈ t

/-- Every choice of parents rooted at the prescribed centres needs at least
k additional edges to cover all the induced balls. -/
def excess (G : SimpleGraph X) (c : Fin n → X) (r k : ℕ) : Prop :=
  ∀ (p : X → X) (t : Finset (Sym2 X)), (∀ i, p (c i) = c i) →
    (∀ i, ∀ x ∈ ball G (c i) r, ∀ y ∈ ball G (c i) r, G.Adj x y → linked p t x y) →
    k ≤ t.card

def recorded (S : Finset X) (p : X → X) (t : Finset (Sym2 X)) (x y : X) : Prop :=
  x ∈ S ∧ y ∈ S ∧ linked p t x y

theorem recorded.symm {S : Finset X} {p : X → X} {t : Finset (Sym2 X)}
    {x y : X} (h : recorded S p t x y) : recorded S p t y x := by
  refine ⟨h.2.1,h.1,?_⟩
  rcases h.2.2 with h | h | h
  · exact Or.inr (Or.inl h)
  · exact Or.inl h
  · exact Or.inr (Or.inr (by rwa [Sym2.eq_swap]))

variable {V : Type*} [LinearOrder V] [Fintype V] {H : SimpleGraph V} [DecidableRel H.Adj]
  {N R k M B q : ℕ}

abbrev XN (V : Type*) (N : ℕ) := V × Fin N
abbrev Domains (H : SimpleGraph V) [LinearOrder V] (N : ℕ) := PosEdge H → Finset (Fin N)

def covered (s : Domains H N) (ω : Lift H N) (x y : XN V N) : Prop :=
  ∃ e : PosEdge H, ∃ a ∈ s e,
    ((e.1.1,a) = x ∧ (e.1.2,ω e a) = y) ∨ ((e.1.1,a) = y ∧ (e.1.2,ω e a) = x)

theorem covered.adj {s : Domains H N} {ω : Lift H N} {x y : XN V N}
    (h : covered s ω x y) {ρ : Lift H N} (hρ : ρ ∈ revelations ω s) :
    (liftGraph ρ).Adj x y := by
  obtain ⟨e,a,ha,h⟩ := h
  have hed : (liftGraph ρ).Adj (e.1.1,a) (e.1.2,ω e a) :=
    ⟨e.2.1,by change edgePerm ρ e.1.1 e.1.2 a = ω e a
              rw [edgePerm_pos ρ e, mem_revelations.mp hρ e a ha]⟩
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact hed
  · exact hed.symm

structure History (c : Fin n → XN V N) (R : ℕ) (ω : Lift H N) (s : Domains H N)
    (S : Finset (XN V N)) (p : XN V N → XN V N) (t : Finset (Sym2 (XN V N))) : Prop where
  centers : ∀ i, c i ∈ S
  roots : ∀ i, p (c i) = c i
  pairs : ∀ e, ∀ a ∈ s e, recorded S p t (e.1.1,a) (e.1.2,ω e a)
  radius : ∀ ρ ∈ revelations ω s, ∀ u ∈ S, ∃ i, u ∈ ball (liftGraph ρ) (c i) (R+1)

variable {c : Fin n → XN V N} {ω τ : Lift H N} {s : Domains H N} {S : Finset (XN V N)}
  {p : XN V N → XN V N} {t : Finset (Sym2 (XN V N))}

theorem History.contains (h : History c R ω s S p t) {x y : XN V N}
    (hxy : covered s ω x y) : recorded S p t x y := by
  obtain ⟨e,a,ha,he⟩ := hxy
  rcases he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact h.pairs e a ha
  · exact (h.pairs e a ha).symm

/-- Unless enough collisions have occurred, there is a fresh incidence whose
tail is known to lie in the desired region for every completion. -/
theorem fresh (h : History c R ω s S p t)
    (hbad : excess (liftGraph τ) c R k) (hk : t.card < k) :
    ∃ x y, (liftGraph τ).Adj x y ∧ ¬covered s ω x y ∧ x ∈ S ∧
      (∀ ρ ∈ revelations ω s, ∃ i, x ∈ ball (liftGraph ρ) (c i) R) := by
  by_contra hn
  have hall : ∀ i, ∀ x ∈ ball (liftGraph τ) (c i) R, x ∈ S ∧
      ∀ ρ ∈ revelations ω s, x ∈ ball (liftGraph ρ) (c i) R := by
    intro i x hx
    obtain ⟨w,hw⟩ := mem_ball_iff_walk.mp (ball_symm hx)
    suffices ∀ {u} (a : (liftGraph τ).Walk u (c i)), a.length ≤ R →
        u ∈ S ∧ ∀ ρ ∈ revelations ω s, u ∈ ball (liftGraph ρ) (c i) a.length by
      obtain ⟨hu,hb⟩ := this w hw
      exact ⟨hu,fun ρ hρ => ball_mono _ _ hw (hb ρ hρ)⟩
    intro u a
    generalize he : c i = d at a
    induction a with
    | nil =>
      intro _
      subst_vars
      exact ⟨h.centers i,fun _ _ => center_mem_ball ..⟩
    | @cons u v w huv a ih =>
      rw [Walk.length_cons]
      intro ha
      obtain ⟨hv,hb⟩ := ih he (by omega)
      subst w
      have hd : covered s ω v u := by
        by_contra hno
        exact hn ⟨v,u,huv.symm,hno,hv,fun ρ hρ => ⟨i,ball_mono _ _ (by omega) (hb ρ hρ)⟩⟩
      exact ⟨(h.contains hd).2.1,fun ρ hρ =>
        ball_trans (hb ρ hρ) (adjacent_mem_ball (Or.inr (hd.adj hρ)))⟩
  apply not_le_of_gt hk
  apply hbad p t h.roots
  intro i x hx y _ hxy
  obtain ⟨hs,hb⟩ := hall i x hx
  have hcov : covered s ω x y := by
    by_contra hno
    exact hn ⟨x,y,hxy,hno,hs,fun ρ hρ => ⟨i,hb ρ hρ⟩⟩
  exact (h.contains hcov).2.2

def answer (x : XN V N) (j : V) (ρ : Lift H N) := edgePerm ρ x.1 j x.2

def branch (ω : Lift H N) (s : Domains H N) (x : XN V N) (j : V) (b : Fin N) :=
  (revelations ω s).filter fun ρ => answer x j ρ = b

private theorem branch_description {x y : XN V N} {ρ : Lift H N} {b : Fin N}
    (hτ : τ ∈ revelations ω s) (hxy : (liftGraph τ).Adj x y)
    (hf : ¬covered s ω x y) (hρ : ρ ∈ branch ω s x y.1 b) :
    ∃ e : PosEdge H, ∃ a ∉ s e,
      branch ω s x y.1 b = ((revelations ω s).filter fun π => π e a = ρ e a) ∧
      (((e.1.1,a) = x ∧ (e.1.2,ρ e a) = (y.1,b)) ∨
       ((e.1.1,a) = (y.1,b) ∧ (e.1.2,ρ e a) = x)) := by
  obtain ⟨i,a⟩ := x
  obtain ⟨j,d⟩ := y
  have hij : H.Adj i j := hxy.1
  have hτ' : edgePerm τ i j a = d := hxy.2
  have hb : edgePerm ρ i j a = b := (mem_filter.mp hρ).2
  have hr := (mem_filter.mp hρ).1
  rcases lt_or_gt_of_ne hij.ne with hlt | hgt
  · let e : PosEdge H := ⟨(i,j),hij,hlt⟩
    have he (π : Lift H N) : edgePerm π i j = π e := edgePerm_pos π e
    rw [he] at hb hτ'
    refine ⟨e,a,?_,?_,Or.inl ⟨rfl,by rw [hb]⟩⟩
    · intro ha
      exact hf ⟨e,a,ha,Or.inl ⟨rfl,by rw [← mem_revelations.mp hτ e a ha,hτ']⟩⟩
    · ext π
      simp [branch,answer,he,hb]
  · let e : PosEdge H := ⟨(j,i),hij.symm,hgt⟩
    have he (π : Lift H N) : edgePerm π i j = (π e).symm := by
      rw [edgePerm_reverse π j i, show edgePerm π j i = π e from edgePerm_pos π e]
    rw [he, Equiv.symm_apply_eq] at hb
    refine ⟨e,b,?_,?_,Or.inr ⟨rfl,by rw [← hb]⟩⟩
    · intro ha
      have hc : ω e b = a := (mem_revelations.mp hr e b ha).symm.trans hb.symm
      have hd : d = b := by
        rw [← hτ',he, Equiv.symm_apply_eq, mem_revelations.mp hτ e b ha,hc]
      exact hf ⟨e,b,ha,Or.inr ⟨by rw [hd],by rw [hc]⟩⟩
    · ext π
      simp only [branch,answer,mem_filter,he,Equiv.symm_apply_eq,← hb]
      exact and_congr_right' eq_comm

theorem History.card_le (h : History c R ω s S p t) (e : PosEdge H) :
    (s e).card ≤ S.card := by
  apply card_le_card_of_injOn (fun a => (e.1.1,a))
  · exact fun a ha => (h.pairs e a ha).1
  · exact fun _ _ _ _ he => congrArg Prod.snd he

theorem branch_ratio {x y : XN V N} (h : History c R ω s S p t)
    (hτ : τ ∈ revelations ω s) (hxy : (liftGraph τ).Adj x y)
    (hf : ¬covered s ω x y) (hM : S.card ≤ M) (b : Fin N) :
    (N-M) * (branch ω s x y.1 b).card ≤ (revelations ω s).card := by
  rcases (branch ω s x y.1 b).eq_empty_or_nonempty with he | ⟨ρ,hρ⟩
  · simp [he]
  obtain ⟨e,a,ha,he,_⟩ := branch_description hτ hxy hf hρ
  have hr := (mem_filter.mp hρ).1
  have hb : ρ e a ∉ (s e).image (ω e) := by
    intro hb'
    obtain ⟨a',ha',he'⟩ := mem_image.mp hb'
    have harg := (ρ e).injective ((mem_revelations.mp hr e a' ha').trans he')
    exact ha (harg ▸ ha')
  rw [he,card_filter_revelations ω s e ha hb]
  exact Nat.mul_le_mul_right _ (Nat.sub_le_sub_left ((h.card_le e).trans hM) _)

theorem branch_history {x y : XN V N} (h : History c R ω s S p t)
    (hτ : τ ∈ revelations ω s) (hxy : (liftGraph τ).Adj x y)
    (hf : ¬covered s ω x y) (hx : x ∈ S)
    (hr : ∀ π ∈ revelations ω s, ∃ i, x ∈ ball (liftGraph π) (c i) R)
    {ρ : Lift H N} {b : Fin N} (hρ : ρ ∈ branch ω s x y.1 b) :
    ∃ s' p' t', branch ω s x y.1 b = revelations ρ s' ∧
      History c R ρ s' (insert (y.1,b) S) p' t' ∧
      t'.card ≤ t.card + if (y.1,b) ∈ S then 1 else 0 := by
  obtain ⟨e,a,_,he,hpair⟩ := branch_description hτ hxy hf hρ
  have hρ' := (mem_filter.mp hρ).1
  rw [filter_revelations ω s e hρ' rfl] at he
  let z := (y.1,b)
  obtain ⟨p',t',hp',hnew,hkeep,hcard⟩ :
      ∃ p' t', (∀ i, p' (c i) = c i) ∧ recorded (insert z S) p' t' x z ∧
      (∀ u v, recorded S p t u v → recorded (insert z S) p' t' u v) ∧
      t'.card ≤ t.card + if z ∈ S then 1 else 0 := by
    by_cases hz : z ∈ S
    · refine ⟨p,insert s(x,z) t,h.roots,⟨mem_insert_of_mem hx,mem_insert_self _ _,
        Or.inr (Or.inr (mem_insert_self _ _))⟩,?_,by rw [if_pos hz]; exact card_insert_le ..⟩
      rintro u v ⟨hu,hv,he'⟩
      exact ⟨mem_insert_of_mem hu,mem_insert_of_mem hv,
        he'.imp id (fun h => h.imp id mem_insert_of_mem)⟩
    · have hne : ∀ a ∈ S, a ≠ z := fun _ ha he' => hz (he' ▸ ha)
      refine ⟨Function.update p z x,t,?_,⟨mem_insert_of_mem hx,mem_insert_self _ _,
        Or.inr (Or.inl (Function.update_self ..))⟩,?_,by simp [hz]⟩
      · intro i
        rw [Function.update_of_ne (hne _ (h.centers i)),h.roots]
      · rintro u v ⟨hu,hv,he'⟩
        refine ⟨mem_insert_of_mem hu,mem_insert_of_mem hv,?_⟩
        rwa [linked,Function.update_of_ne (hne u hu),Function.update_of_ne (hne v hv)]
  refine ⟨_,p',t',he,⟨fun i => mem_insert_of_mem (h.centers i),hp',?_,?_⟩,hcard⟩
  · intro d w hw
    by_cases hd : d = e
    · subst d
      rw [Function.update_self,mem_insert] at hw
      rcases hw with rfl | hw
      · rcases hpair with ⟨h1,h2⟩ | ⟨h1,h2⟩
        · rw [h1,h2]
          exact hnew
        · rw [h1,h2]
          exact hnew.symm
      · rw [mem_revelations.mp hρ' e w hw]
        exact hkeep _ _ (h.pairs e _ hw)
    · rw [Function.update_of_ne hd] at hw
      rw [mem_revelations.mp hρ' d w hw]
      exact hkeep _ _ (h.pairs d _ hw)
  · intro π hπ u hu
    rw [← he,branch,mem_filter] at hπ
    rcases mem_insert.mp hu with rfl | hu
    · obtain ⟨i,hi⟩ := hr π hπ.1
      have hadj : (liftGraph π).Adj x (y.1,b) := ⟨hxy.1,hπ.2⟩
      exact ⟨i,ball_trans hi (adjacent_mem_ball (Or.inr hadj))⟩
    · exact h.radius π hπ.1 u hu

/-- Deterministic bound on all exposed endpoints, including the last layer. -/
theorem History.size (h : History c R ω s S p t) (hd : 3 ≤ H.maxDegree) :
    S.card ≤ n * ((H.maxDegree+1) * (H.maxDegree-1)^(R+1)) := by
  let f (i : Fin n) := (ball (liftGraph ω) (c i) (R+1)).toFinite.toFinset
  have hsub : S ⊆ univ.biUnion f := by
    intro u hu
    obtain ⟨i,hi⟩ := h.radius ω (mem_revelations.mpr fun _ _ _ => rfl) u hu
    exact mem_biUnion.mpr ⟨i,mem_univ _,(Set.Finite.mem_toFinset _).mpr hi⟩
  have hf (i : Fin n) (_ : i ∈ univ) :
      (f i).card ≤ (H.maxDegree+1) * (H.maxDegree-1)^(R+1) := by
    rw [← Set.ncard_eq_toFinset_card]
    exact lift_ball_card_le ω hd _ _
  apply ((card_le_card hsub).trans card_biUnion_le).trans
  simpa only [card_univ,Fintype.card_fin,smul_eq_mul] using sum_le_card_nsmul _ _ _ hf

def mass (a : Finset X) : ℝ := a.card

def cost (N M q : ℕ) : ℝ := q * ((M : ℝ) / ((N-M : ℕ) : ℝ))

theorem by_answer (x : XN V N) (j : V) (P : Lift H N → Prop) :
    mass ((revelations ω s).filter P) =
    ∑ b, mass ((branch ω s x j b).filter P) := by
  unfold mass
  have h := card_eq_sum_card_fiberwise (f := answer x j) (s := (revelations ω s).filter P)
    (t := univ) (fun _ _ => mem_univ _)
  rw [h,Nat.cast_sum]
  apply sum_congr rfl
  intro b _
  simp only [branch, filter_filter, and_comm]

theorem total_mass (x : XN V N) (j : V) :
    (∑ b, mass (branch ω s x j b)) = mass (revelations ω s) := by
  simpa using (by_answer (ω := ω) (s := s) x j (fun _ => True)).symm

theorem one_step {A : Fin N → ℝ} {T : Finset (Fin N)} {d : ℕ}
    (hT : T.card ≤ M) (hN : M < N) (hA : ∀ b, 0 ≤ A b) {a : ℝ} (ha : 0 ≤ a)
    (hpart : ∑ b, A b = a) (hA' : ∀ b, ((N-M : ℕ) : ℝ) * A b ≤ a) :
    (∑ b, (cost N M q)^(if b ∈ T then d else d+1) * A b) ≤
      (cost N M (q+1))^(d+1) * a := by
  let w := (M : ℝ) / ((N-M : ℕ) : ℝ)
  have hw : 0 ≤ w := by unfold w; positivity
  have hd : 0 < ((N-M : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hN
  have hq : 0 ≤ cost N M q := by unfold cost; positivity
  have hq' : cost N M (q+1) = cost N M q + w := by simp [cost,w,add_mul]
  have hhit : ∑ b ∈ T, A b ≤ w * a := by
    have hs : ∑ b ∈ T, A b ≤ T.card • (a / ((N-M : ℕ) : ℝ)) :=
      sum_le_card_nsmul _ _ _ (fun b _ => (le_div_iff₀ hd).mpr (by rw [mul_comm]; exact hA' b))
    rw [nsmul_eq_mul] at hs
    apply hs.trans
    apply (mul_le_mul_of_nonneg_right (show (T.card : ℝ) ≤ M by exact_mod_cast hT)
      (div_nonneg ha hd.le)).trans
    unfold w
    exact le_of_eq (by ring)
  calc
    _ ≤ ∑ b, ((cost N M q)^(d+1) * A b +
           (if b ∈ T then (cost N M q)^d * A b else 0)) := by
      refine sum_le_sum fun b _ => ?_
      split <;> simp only [add_zero, le_add_iff_nonneg_left] <;> try exact le_rfl
      exact mul_nonneg (pow_nonneg hq _) (hA b)
    _ = (cost N M q)^(d+1) * a + (cost N M q)^d * ∑ b ∈ T, A b := by
      rw [sum_add_distrib, ← mul_sum,hpart,← sum_filter,filter_mem_eq_inter,univ_inter,
        ← mul_sum]
    _ ≤ (cost N M q)^(d+1) * a + (cost N M q)^d * (w*a) :=
      add_le_add_left (mul_le_mul_of_nonneg_left hhit (pow_nonneg hq _)) _
    _ = (cost N M q)^d * cost N M (q+1) * a := by rw [hq',pow_succ]; ring
    _ ≤ _ := by
      rw [pow_succ]
      have hle : cost N M q ≤ cost N M (q+1) := by rw [hq']; exact le_add_of_nonneg_right hw
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hq hle _) (hq.trans hle)) ha

theorem adaptive (hd : 3 ≤ H.maxDegree) (hM : n*((H.maxDegree+1)*(H.maxDegree-1)^(R+1)) ≤ M)
    (hN : M < N) (h : History c R ω s S p t) {d : ℕ}
    (hneed : t.card + d ≤ k) (hsteps : M+d ≤ q+S.card) :
    mass ((revelations ω s).filter fun ρ => excess (liftGraph ρ) c R k) ≤
      (cost N M q)^d * mass (revelations ω s) := by
  induction q generalizing d ω s S p t with
  | zero =>
    have hsize := (h.size hd).trans hM
    have hd' : d = 0 := by omega
    rw [hd',pow_zero,one_mul]
    exact Nat.cast_le.mpr (card_filter_le ..)
  | succ q ih =>
    cases d with
    | zero =>
      rw [pow_zero,one_mul]
      exact Nat.cast_le.mpr (card_filter_le ..)
    | succ d =>
      let P := fun ρ : Lift H N => excess (liftGraph ρ) c R k
      change mass ((revelations ω s).filter P) ≤ _
      rcases ((revelations ω s).filter P).eq_empty_or_nonempty with he | ⟨τ,hτ⟩
      · rw [he]
        simp only [mass,card_empty,Nat.cast_zero,cost]
        positivity
      obtain ⟨hτ,hbad⟩ := mem_filter.mp hτ
      obtain ⟨x,y,hxy,hf,hx,hr⟩ := fresh h hbad (by omega)
      let T := univ.filter (fun b => (y.1,b) ∈ S)
      have hsize := (h.size hd).trans hM
      have hT : T.card ≤ M := by
        apply le_trans _ hsize
        exact card_le_card_of_injOn (fun b => (y.1,b))
          (fun _ hb => (mem_filter.mp hb).2) (fun _ _ _ _ he => congrArg Prod.snd he)
      rw [by_answer x y.1 P]
      apply le_trans _ (one_step (q := q) (d := d) (A := fun b => mass (branch ω s x y.1 b))
        hT hN (fun _ => Nat.cast_nonneg _) (Nat.cast_nonneg _) (total_mass x y.1) ?_)
      · refine sum_le_sum fun b _ => ?_
        rcases (branch ω s x y.1 b).eq_empty_or_nonempty with he | ⟨ρ,hρ⟩
        · simp only [he,filter_empty,mass,card_empty,Nat.cast_zero,mul_zero,le_refl]
        obtain ⟨s',p',t',he,h',ht⟩ := branch_history h hτ hxy hf hx hr hρ
        simp only [he]
        by_cases hb : (y.1,b) ∈ S
        · simp only [T,mem_filter,mem_univ,true_and,hb,if_true] at ht ⊢
          exact ih (d := d) h' (by omega) (by rw [insert_eq_of_mem hb]; omega)
        · simp only [T,mem_filter,mem_univ,true_and,hb,if_false] at ht ⊢
          exact ih (d := d+1) h' (by omega) (by rw [card_insert_of_not_mem hb]; omega)
      · intro b
        simp only [mass]
        exact_mod_cast branch_ratio h hτ hxy hf hsize b

def volume (D R : ℕ) := (D+1)*(D-1)^(R+1)

def tail (N M k : ℕ) := (cost N M (M+k))^k

/-- The unconditional finite collision estimate. No independence of
successive visits in a matching is postulated. -/
theorem excess_bound (H : SimpleGraph V) [DecidableRel H.Adj]
    (c : Fin n → XN V N) (R k : ℕ) (hd : 3 ≤ H.maxDegree)
    (hN : n*volume H.maxDegree R < N) :
    mass (univ.filter fun ρ : Lift H N => excess (liftGraph ρ) c R k) ≤
      tail N (n*volume H.maxDegree R) k * (Fintype.card (Lift H N) : ℝ) := by
  let S := univ.image c
  let ω : Lift H N := fun _ => Equiv.refl _
  let s : Domains H N := fun _ => ∅
  have he : revelations ω s = univ := by
    ext ρ
    simp [mem_revelations,s]
  have h : History c R ω s S id ∅ := by
    refine ⟨fun i => mem_image.mpr ⟨i,mem_univ _,rfl⟩,fun _ => rfl,?_,?_⟩
    · simp [s]
    · intro ρ _ x hx
      obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      exact ⟨i,center_mem_ball ..⟩
  let M := n*volume H.maxDegree R
  have hb := adaptive (q := M+k) (k := k) (d := k) hd (le_refl M) hN h
    (by simp) (by omega)
  rw [he] at hb
  simpa only [mass,card_univ,tail] using hb

end RandomLift.Exposure
