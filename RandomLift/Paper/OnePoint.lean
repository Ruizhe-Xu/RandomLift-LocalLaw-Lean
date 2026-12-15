import RandomLift.Paper.Theorem

/-! Simultaneous improvement for every ordered pair at a deterministic
energy. There is no Dyson stability premise at this stage. -/
noncomputable section
open Filter Finset
namespace RandomLift.Local
open Scale Continuation
variable {V : Type} [Fintype V] [LinearOrder V] {H : SimpleGraph V}
    [DecidableRel H.Adj] {m : Physical H} {S : Finset ℝ}
    {γ β δ J c Cℓ : ℝ} {a b₀ : ℕ}

private theorem union_bound {N : ℕ} {s : Finset (Lift H N)} {P Q T : Lift H N → Prop}
    {u : ℝ} (hp : liftProb (event s P) ≤ u) (hq : liftProb (event s Q) ≤ u)
    (ht : ∀ ω, T ω → P ω ∨ Q ω) :
    liftProb (event s T) ≤ 2*u := by
  have hc : 0 < (Fintype.card (Lift H N):ℝ) := by positivity
  have h := two ((div_le_iff₀ hc).mp hp) ((div_le_iff₀ hc).mp hq)
  have hs : event s T ⊆ event s (fun ω => P ω ∨ Q ω) := by
    intro ω hω
    obtain ⟨hs,ht'⟩ := mem_event.mp hω
    exact mem_event.mpr ⟨hs,ht ω ht'⟩
  exact (div_le_iff₀ hc).mpr
    ((Nat.cast_le.mpr (card_le_card hs)).trans (h.trans_eq (by ring)))

/-- R.improve and G.improve together. In particular, the Green bound
does not require imposing any additional bound on the residual. -/
theorem one_point (hd : 3 ≤ H.maxDegree) (deg : ∀ i, 3 ≤ H.degree i)
    (reg : Regular m S δ J c) (hγ : 0 < γ) (hγ' : γ < 1)
    (p : Parameters H γ J β Cℓ a b₀) (B : Bands) (q : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ {g : Regime N}, Canonical H.maxDegree γ β δ a b₀ S B g →
      ∀ z, g.d.Inside z → liftProb (event (goodSet H N γ) (fun ω =>
        (g.profile m (localRadius H.maxDegree N γ) ω).Omega 1 z ∧
        (g.eps m z / g.L^3 / 2 < residue ω z ∨
          g.eps m z / g.L < discrepancy ω (localRadius H.maxDegree N γ) z))) ≤
        2/(N:ℝ)^(q+2) := by
  filter_upwards [residual_probability hd deg reg p.compatible a b₀ B q,
    green_probability hd deg reg hγ hγ' p B q,
    (lengthScale_growth hd).eventually (eventually_ge_atTop (8:ℝ))]
    with N hr hg hL g can z hz
  rw [← can.log] at hL
  have he : g.eps m z / g.L^3 = (1/g.L)^3*g.eps m z := by
    rw [div_pow,one_pow,one_div,div_eq_mul_inv,mul_comm]
  rw [show 2/(N:ℝ)^(q+2) = 2*oneError N q by unfold oneError; ring]
  apply union_bound (hr can z hz) (hg can z hz)
  rintro ω ⟨ok,h⟩
  rw [he] at h
  by_cases hρ : (1/g.L)^3*g.eps m z / 2 < residue ω z
  · exact Or.inl ⟨ok,hρ⟩
  refine Or.inr ⟨ok,le_of_not_gt hρ,?_⟩
  rw [max_eq_right hL]
  exact h.resolve_left hρ

end RandomLift.Local
