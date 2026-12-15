import RandomLift.Paper.Theorem

/-! Uniform continuation and the exceptional event for one test point. -/
noncomputable section
open Filter Finset
namespace RandomLift.Local
open Scale Continuation
variable {V : Type} [Fintype V] [LinearOrder V] {H : SimpleGraph V}
    [DecidableRel H.Adj] {m : Physical H} {S : Finset ℝ} {B : Bands}
    {γ β δ J c c₀ C Cℓ : ℝ} {a b₀ N : ℕ}

private theorem outside {s : Finset (Lift H N)} {P Q : Lift H N → Prop} {b : ℝ}
    (hs : 1/2 ≤ liftProb s) (hb : 0 ≤ b)
    (hp : 1-b ≤ chance s P) (hq : ∀ ω, Q ω → ¬P ω) :
    liftProb (event s Q) ≤ b := by
  classical
  have hv : 0 < (Fintype.card (Lift H N):ℝ) := by positivity
  have hu : 0 < (s.card:ℝ) := by linarith only [hv,probability_half hs]
  have h : event s Q ⊆ s \ event s P := by
    intro ω hω
    obtain ⟨h₁,h₂⟩ := mem_event.mp hω
    exact mem_sdiff.mpr ⟨h₁,fun he => hq ω h₂ (mem_event.mp he).2⟩
  have hc : ((s \ event s P).card:ℝ) + (event s P).card = s.card := by
    exact_mod_cast card_sdiff_add_card_eq_card (filter_subset P s)
  have hs' : (s.card:ℝ) ≤ Fintype.card (Lift H N) := by exact_mod_cast card_le_univ s
  apply (div_le_iff₀ hv).mpr
  refine (Nat.cast_le.mpr (card_le_card h)).trans (le_trans ?_ (mul_le_mul_of_nonneg_left hs' hb))
  linarith only [hc,(le_div_iff₀ hu).mp hp]

/-- C.uniform and C.point. The same bound for one point in fact holds
for a failure anywhere in the continuous domain. -/
theorem uniform_law (hd : 3 ≤ H.maxDegree) (deg : ∀ i, 3 ≤ H.degree i)
    (hγ : 0 < γ) (hγ' : γ < 1)
    (reg : Regular m S δ J c) (hc : 0 < c₀)
    (st : BoundedStability m (energies H.maxDegree δ S) B c₀ C)
    (p : Parameters H γ J β Cℓ a b₀) (q : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∃ g : Regime N, Canonical H.maxDegree γ β δ a b₀ S B g ∧
      let r := localRadius H.maxDegree N γ
      let s := goodSet H N γ
      let b := lawConstant H.maxDegree/(N:ℝ)^q
      1 - b ≤ chance s (fun ω => ∀ z, g.d.All z → (g.profile m r ω).Omega (1/2) z) ∧
      liftProb (event s (fun ω => ∃ z, g.d.All z ∧ (g.profile m r ω).Omega 1 z ∧
        ¬(g.profile m r ω).Omega (1/2) z)) ≤ b := by
  obtain ⟨_,_,h⟩ := random_lift hd deg hγ hγ' reg hc st p
  filter_upwards [h q] with N hN
  obtain ⟨g,can,_,hs,h₁,_⟩ := hN
  refine ⟨g,can,h₁.trans (chance_mono _ fun _ hω => hω.2.2.2),
    outside hs (by unfold lawConstant; positivity) h₁ ?_⟩
  rintro ω ⟨z,hz,_,hn⟩ hω
  exact hn (hω.2.2.2 z hz)

end RandomLift.Local
