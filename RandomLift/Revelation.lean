import RandomLift.Model
import Mathlib.Tactic.FieldSimp

/-!
# Revealing a random matching (F.reveal)

At a fixed history, the domains of the prescribed pairs are the finite
sets s e. Their known images are those of a witness ω. This encodes an
arbitrary consistent history. The probability and conditional law we derive
are independent of the witness. In particular these counts apply separately
at every consistent leaf of an adaptive exploration.
-/

noncomputable section
open Finset Equiv

namespace RandomLift

variable {N : ℕ}

/-- Every completion is obtained by a unique permutation of the unused domain. -/
def extensions (p : Perm (Fin N)) (s : Finset (Fin N)) : Finset (Perm (Fin N)) :=
  (permsOfFinset sᶜ).map ⟨fun q => p * q, fun _ _ h => mul_left_cancel h⟩

theorem mem_extensions {p q : Perm (Fin N)} {s : Finset (Fin N)} :
    q ∈ extensions p s ↔ ∀ a ∈ s, q a = p a := by
  rw [extensions, mem_map]
  constructor
  · rintro ⟨τ,hτ,rfl⟩ a ha
    have h : τ a = a := by
      by_contra hn
      exact (mem_compl.mp (mem_perms_of_finset_iff.mp hτ hn)) ha
    change (p * τ) a = p a
    rw [Perm.mul_apply,h]
  · intro h
    refine ⟨p⁻¹ * q, mem_perms_of_finset_iff.mpr ?_, mul_inv_cancel_left p q⟩
    intro a ha
    apply mem_compl.mpr
    intro hs
    apply ha
    rw [Perm.mul_apply, h a hs, Perm.inv_apply_self]

theorem card_extensions (p : Perm (Fin N)) (s : Finset (Fin N)) :
    (extensions p s).card = (N - s.card).factorial := by
  rw [extensions, card_map, card_perms_of_finset, card_compl, Fintype.card_fin]

variable {V : Type*} [LinearOrder V] [Fintype V]
  {H : SimpleGraph V} [DecidableRel H.Adj]

/-- The event that all specified pairs hold simultaneously. -/
def revelations (ω : Lift H N) (s : PosEdge H → Finset (Fin N)) : Finset (Lift H N) :=
  Fintype.piFinset fun e => extensions (ω e) (s e)

theorem mem_revelations {ω τ : Lift H N} {s : PosEdge H → Finset (Fin N)} :
    τ ∈ revelations ω s ↔ ∀ e, ∀ a ∈ s e, τ e a = ω e a := by
  simp only [revelations, Fintype.mem_piFinset, mem_extensions]

theorem card_revelations (ω : Lift H N) (s : PosEdge H → Finset (Fin N)) :
    (revelations ω s).card = ∏ e, (N - (s e).card).factorial := by
  simp only [revelations, Fintype.card_piFinset, card_extensions]

theorem revelations_nonempty (ω : Lift H N) (s : PosEdge H → Finset (Fin N)) :
    (revelations ω s).Nonempty :=
  ⟨ω,mem_revelations.mpr fun _ _ _ => rfl⟩

/-- F.reveal. Independent partial matching counts in the actual sample space. -/
theorem liftProb_revelations (ω : Lift H N) (s : PosEdge H → Finset (Fin N)) :
    liftProb (revelations ω s) =
      ∏ e, ((N - (s e).card).factorial : ℝ) / (N.factorial : ℝ) := by
  simp only [liftProb, card_lift, card_revelations, Nat.cast_prod, Nat.cast_pow,
    prod_div_distrib, prod_const, card_univ]

variable (ω : Lift H N) (s : PosEdge H → Finset (Fin N))
  (e : PosEdge H) {a b : Fin N}

/-- An unused left end may be sent to any unused right end. -/
theorem exists_extension_pair (ha : a ∉ s e) (hb : b ∉ (s e).image (ω e)) :
    ∃ τ ∈ revelations ω s, τ e a = b := by
  let τ := Function.update ω e (swap b (ω e a) * ω e)
  refine ⟨τ, mem_revelations.mpr ?_, by simp [τ]⟩
  intro d x hx
  by_cases h : d = e
  · subst d
    have hxb : ω e x ≠ b := fun he => hb (mem_image.mpr ⟨x,hx,he⟩)
    have hxa : ω e x ≠ ω e a := fun he => ha ((ω e).injective he ▸ hx)
    simp [τ, swap_apply_of_ne_of_ne hxb hxa]
  · simp [τ,h]

theorem filter_revelations {τ : Lift H N} (hτ : τ ∈ revelations ω s) (h : τ e a = b) :
    ((revelations ω s).filter fun ρ => ρ e a = b) =
      revelations τ (Function.update s e (insert a (s e))) := by
  ext ρ
  rw [mem_filter, mem_revelations, mem_revelations]
  have hτ' := mem_revelations.mp hτ
  constructor
  · rintro ⟨hρ,hb⟩ d x hx
    by_cases hd : d = e
    · subst d
      rw [Function.update_self, mem_insert] at hx
      rcases hx with rfl | hx
      · exact hb.trans h.symm
      · exact (hρ _ _ hx).trans (hτ' _ _ hx).symm
    · rw [Function.update_of_ne hd] at hx
      exact (hρ _ _ hx).trans (hτ' _ _ hx).symm
  · intro hρ
    constructor
    · intro d x hx
      refine (hρ d x ?_).trans (hτ' _ _ hx)
      by_cases hd : d = e
      · subst d
        rw [Function.update_self]
        exact mem_insert_of_mem hx
      · rwa [Function.update_of_ne hd]
    · exact (hρ e a (by simp)).trans h

theorem card_filter_revelations (ha : a ∉ s e) (hb : b ∉ (s e).image (ω e)) :
    (revelations ω s).card = (N - (s e).card) *
      ((revelations ω s).filter fun ρ => ρ e a = b).card := by
  obtain ⟨τ,hτ,h⟩ := exists_extension_pair ω s e ha hb
  rw [filter_revelations ω s e hτ h, card_revelations, card_revelations]
  let t := Function.update s e (insert a (s e))
  have hcard : (s e).card + 1 ≤ N := by
    simpa only [card_insert_of_not_mem ha, Fintype.card_fin]
      using card_le_univ (insert a (s e))
  have he : (N - (s e).card).factorial =
      (N - (s e).card) * (N - (t e).card).factorial := by
    simp only [t, Function.update_self, card_insert_of_not_mem ha]
    have hd : N - ((s e).card + 1) + 1 = N - (s e).card := by omega
    simpa only [hd] using Nat.factorial_succ (N - ((s e).card + 1))
  rw [← mul_prod_erase _ _ (mem_univ e),
    ← mul_prod_erase _ (fun d => (N - (t d).card).factorial) (mem_univ e), he, mul_assoc]
  congr 2
  refine prod_congr rfl fun d hd => ?_
  simp only [t, Function.update_of_ne (mem_erase.mp hd).1]

/-- F.reveal. Conditional probability of a specified unused partner, counting
the lifts that satisfy the history. -/
theorem next_partner_uniform (ha : a ∉ s e) (hb : b ∉ (s e).image (ω e)) :
    (((revelations ω s).filter fun ρ => ρ e a = b).card : ℝ) /
      (revelations ω s).card = 1 / ((N - (s e).card : ℕ) : ℝ) := by
  obtain ⟨τ,hτ,h⟩ := exists_extension_pair ω s e ha hb
  have hpos : 0 < ((revelations ω s).filter fun ρ => ρ e a = b).card :=
    card_pos.mpr ⟨τ,mem_filter.mpr ⟨hτ,h⟩⟩
  have hn : (((revelations ω s).filter fun ρ => ρ e a = b).card : ℝ) ≠ 0 :=
    by exact_mod_cast hpos.ne'
  rw [card_filter_revelations ω s e ha hb, Nat.cast_mul, mul_comm, ← div_div]
  rw [div_self hn]

theorem next_partner_uniform_reverse (ha : a ∉ s e) (hb : b ∉ (s e).image (ω e)) :
    (((revelations ω s).filter fun ρ => (ρ e).symm b = a).card : ℝ) /
      (revelations ω s).card = 1 / ((N - (s e).card : ℕ) : ℝ) := by
  have h : ((revelations ω s).filter fun ρ => (ρ e).symm b = a) =
      ((revelations ω s).filter fun ρ => ρ e a = b) := by
    ext ρ
    rw [mem_filter, mem_filter]
    exact and_congr_right' ((ρ e).symm_apply_eq.trans eq_comm)
  rw [h, next_partner_uniform ω s e ha hb]

/-- A reused partner has conditional probability zero. -/
theorem next_partner_taken (ha : a ∉ s e) (hb : b ∈ (s e).image (ω e)) :
    ((revelations ω s).filter fun ρ => ρ e a = b) = ∅ := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hb
  apply filter_eq_empty_iff.mpr
  intro ρ hρ h
  have he := (ρ e).injective (h.trans (mem_revelations.mp hρ e x hx).symm)
  exact ha (he.symm ▸ hx)

end RandomLift
