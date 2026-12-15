import RandomLift.Continuation

/-! Finite probability bounds. The exceptional tests are taken on the original
sample space, and the conditioning denominator is introduced only once. -/
noncomputable section
open Finset
open scoped Classical
namespace RandomLift.Continuation
variable {Ω α : Type*} {s : Finset Ω} {t : Finset α}

def event (s : Finset Ω) (P : Ω → Prop) := s.filter P

@[simp] theorem mem_event {P : Ω → Prop} {ω : Ω} :
    ω ∈ event s P ↔ ω ∈ s ∧ P ω := mem_filter

def chance (s : Finset Ω) (P : Ω → Prop) : ℝ := ((event s P).card : ℝ) / s.card

theorem card_union {P : Ω → Prop} {B : α → Ω → Prop} {b : ℝ}
    (h : ∀ ω ∈ s, P ω → ∃ i ∈ t, B i ω)
    (hu : ∀ i ∈ t, ((event s (B i)).card : ℝ) ≤ b) :
    ((event s P).card : ℝ) ≤ t.card * b := by
  let A := fun i => event s (B i)
  have hs : event s P ⊆ t.biUnion A := by
    intro ω hw
    obtain ⟨hs,hp⟩ := mem_event.mp hw
    obtain ⟨i,hi,hb⟩ := h ω hs hp
    exact mem_biUnion.mpr ⟨i,hi,mem_event.mpr ⟨hs,hb⟩⟩
  have h₁ := (card_le_card hs).trans card_biUnion_le
  have h₂ : ((event s P).card : ℝ) ≤ ∑ i ∈ t, ((A i).card : ℝ) := by exact_mod_cast h₁
  exact h₂.trans (by simpa only [sum_const,nsmul_eq_mul] using
    (sum_le_sum (s := t) (fun i hi => hu i hi)))

theorem two {P Q : Ω → Prop} {a b : ℝ}
    (ha : ((event s P).card : ℝ) ≤ a) (hb : ((event s Q).card : ℝ) ≤ b) :
    ((event s (fun ω => P ω ∨ Q ω)).card : ℝ) ≤ a+b := by
  have he : event s (fun ω => P ω ∨ Q ω) = event s P ∪ event s Q := by
    ext x
    simp only [mem_event,mem_union,and_or_left]
  rw [he]
  exact le_trans (by exact_mod_cast card_union_le (event s P) (event s Q)) (add_le_add ha hb)

theorem good_card {P : Ω → Prop} {x : ℝ}
    (h : ((event s (fun ω => ¬ P ω)).card : ℝ) ≤ x) :
    (s.card : ℝ) - x ≤ (event s P).card := by
  have he : ((event s P).card : ℝ) + (event s (fun ω => ¬ P ω)).card = s.card := by
    have hh : event s (fun ω => ¬ P ω) = s \ event s P := by
      ext ω; simp [and_congr_right_iff]; exact fun h => Or.inl h
    rw [hh, add_comm]
    exact_mod_cast card_sdiff_add_card_eq_card (filter_subset P s)
  linarith

variable {d : Domain} {p : Ω → Tests} {L C bR bG : ℝ}
def uniform (d : Domain) (p : Tests) : Prop := ∀ z, d.All z → p.Omega (1/2) z

theorem failure_count
    (est : ∀ ω ∈ s, Tests.Estimates d (p ω) L C)
    (hr : ∀ z, d.Inside z → ((event s (fun ω => (p ω).BadR L z)).card : ℝ) ≤ bR)
    (hg : ∀ z, d.Inside z → ((event s (fun ω => (p ω).BadG L z)).card : ℝ) ≤ bG)
    (hb : 0 ≤ bR+bG) :
    ((event s (fun ω => ¬ uniform d (p ω))).card : ℝ) ≤
      (d.K+1:ℝ)^2 * (bR+bG) := by
  obtain ⟨S,hsize,hS,hnet⟩ := d.energy_net
  let T := S ×ˢ range (d.K+1)
  let z := fun i : ℝ × ℕ => point i.1 (d.level i.1 i.2)
  have hcard : (T.card : ℝ) ≤ (d.K+1:ℝ)^2 := by
    unfold T
    rw [card_product,card_range,sq]
    exact_mod_cast Nat.mul_le_mul_right (d.K+1) hsize
  refine le_trans (card_union (t := T) (B := fun i ω => (p ω).Fail L (z i)) ?_ ?_)
    (mul_le_mul_of_nonneg_right hcard hb)
  · intro ω hω hn
    by_contra h
    apply hn
    apply Tests.continuum (est ω hω) hS hnet
    intro F hf j hj hfail
    exact h ⟨(F,j), mem_product.mpr ⟨hf,mem_range.mpr (Nat.lt_succ_of_le hj)⟩,hfail⟩
  intro i hi
  have hz : d.Inside (z i) := d.level_inside (hS _ (mem_product.mp hi).1) _
  exact two (hr _ hz) (hg _ hz)

/-- Simultaneous conclusion, with any deterministic consequence attached. -/
theorem uniform_good {P : Ω → Prop} {T δ : ℝ}
    (hs : 0 < (s.card : ℝ)) (ht : T ≤ 2*s.card) (hd : 0 ≤ δ)
    (est : ∀ ω ∈ s, Tests.Estimates d (p ω) L C)
    (hr : ∀ z, d.Inside z → ((event s (fun ω => (p ω).BadR L z)).card : ℝ) ≤ bR)
    (hg : ∀ z, d.Inside z → ((event s (fun ω => (p ω).BadG L z)).card : ℝ) ≤ bG)
    (hb : 0 ≤ bR+bG) (hδ : bR+bG ≤ δ*T)
    (imp : ∀ ω ∈ s, uniform d (p ω) → P ω) :
    1 - 2*(d.K+1:ℝ)^2*δ ≤ chance s P := by
  have sub : event s (fun ω => ¬ P ω) ⊆ event s (fun ω => ¬uniform d (p ω)) := by
    intro ω hw
    obtain ⟨ha,hb'⟩ := mem_event.mp hw
    exact mem_event.mpr ⟨ha,fun h => hb' (imp ω ha h)⟩
  have h := failure_count est hr hg hb
  have h' := h.trans (mul_le_mul_of_nonneg_left
    (hδ.trans (mul_le_mul_of_nonneg_left ht hd)) (sq_nonneg _))
  have h'' := good_card (P := P) ((Nat.cast_le.mpr (card_le_card sub)).trans h')
  exact (le_div_iff₀ hs).mpr (by linarith only [h''])

theorem full_law [Fintype Ω] [Nonempty Ω] {P : Ω → Prop} {e b : ℝ}
    (h : 1-b ≤ chance s P) (hb : 0 ≤ b)
    (hgeom : (1-e)*Fintype.card Ω ≤ (s.card : ℝ)) :
    1-e-b ≤ chance univ (fun ω => ω ∈ s ∧ P ω) := by
  have he : event univ (fun ω => ω ∈ s ∧ P ω) = event s P := by ext; simp
  unfold chance
  rw [he, card_univ]
  have ht : 0 < (Fintype.card Ω : ℝ) := by exact_mod_cast Fintype.card_pos
  apply (le_div_iff₀ ht).mpr
  have h₁ : (1-b)*s.card ≤ ((event s P).card : ℝ) := by
    rcases (Nat.cast_nonneg s.card : 0 ≤ (s.card : ℝ)).eq_or_lt with h₀|h₀
    · rw [← h₀,mul_zero]; positivity
    exact (le_div_iff₀ h₀).mp h
  have hs : (s.card : ℝ) ≤ Fintype.card Ω := by exact_mod_cast card_le_univ s
  linarith only [hgeom,h₁,mul_le_mul_of_nonneg_left hs hb]

theorem power_cost {k N A B : ℝ} (hN : 0 < N) (hk : 0 ≤ k) (hs : k ≤ A*N)
    (hB : 0 ≤ B) (q : ℕ) :
    2 * k^2 * (B / N^(q+2)) ≤ (2*A^2*B) / N^q := by
  calc
    _ ≤ 2 * (A*N)^2 * (B / N^(q+2)) := by gcongr
    _ = _ := by rw [pow_add]; field_simp; ring
end RandomLift.Continuation
