import RandomLift.Paper.Drawings

/-!
# Freezing for returns to the violating event

Uniform empirical control is used independently at the two graphs.
The frozen field on the restored graph is tested against its physical
extension, even before the switching comparison is applied.
-/
noncomputable section
open Finset Filter
namespace RandomLift.Green
open Local Scale Sampling Continuation

variable {V : Type} [Fintype V] [LinearOrder V] {H : SimpleGraph V} [DecidableRel H.Adj]
    {N r : ℕ} {g : Regime N} {z : ℂ}
    {J c γ β δ : ℝ} {S : Finset ℝ} {B : Bands} {a b₀ : ℕ}

def freezeThreshold (D : ℕ) (M B K : ℝ) := 64*B*M*(4*(D:ℝ)+1+B)*K

theorem freeze_size (d : StubCount H N) {L : ℝ} (hL : 1 ≤ L)
    (h : ((2 * Fintype.card (Groups d.J) * donors d L : ℕ):ℝ) ≤ L^a) :
    modifications d.J (Fin (donors d L+1)) ≤ 4*L^a := by
  have hd : (1:ℝ) ≤ donors d L := by
    exact (one_le_pow₀ hL).trans ((le_max_right (Fintype.card (Groups d.J) : ℝ) (L^8)).trans
      (Nat.le_ceil _))
  unfold modifications
  rw [Fintype.card_fin]
  push_cast at h ⊢
  linarith only [h,mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg (Fintype.card (Groups d.J)) :
    0 ≤ (Fintype.card (Groups d.J) : ℝ))]

theorem freeze_cost (m : Physical H)
    (can : Canonical H.maxDegree γ β δ a b₀ S B g) (hz : g.d.Inside z)
    {M B' K u : ℝ} (hM : 0 ≤ M) (hB : 0 ≤ B') (hK : 0 ≤ K)
    (hL : freezeThreshold H.maxDegree M B' K ≤ g.L)
    (hm : u ≤ 4*g.L^a) (hu : 0 ≤ u) :
    freezeCost N M u B' z * K ≤ g.eps m z / g.L / 16 := by
  obtain ⟨_,hp,hz'⟩ := can.inner hz
  have hn := zero_lt_one.trans_le can.pos
  have hη := (Complex.im_le_norm _).trans hz'
  have hl := g.log_pos
  have hf : freezeCost N M u B' z * K =
      B'*M*(2*z.im + 1 + B')*K*u*(1/((N:ℝ)*z.im)) := by
    unfold freezeCost pairCost vertexCost
    field_simp
    ring
  have hc : (16*(B'*M*(2*z.im+1+B')*K*u))*g.L ≤ g.L^(3*a) := by
    calc
      _ ≤ 16*(B'*M*(4*H.maxDegree+1+B')*K*(4*g.L^a))*g.L := by
        gcongr 16*(B'*M*?_ * K * ?_)*g.L
        linarith
      _ = freezeThreshold H.maxDegree M B' K * g.L^a * g.L := by unfold freezeThreshold; ring
      _ ≤ g.L * g.L^a * g.L := by gcongr
      _ ≤ _ := by
        rw [← pow_succ',← pow_succ]
        have hp' := can.amin
        exact pow_le_pow_right₀ g.hL (by omega)
  rw [hf,le_div_iff₀ (by norm_num : (0:ℝ)<16),le_div_iff₀ hl]
  rw [show ∀ (x y : ℝ), x*y*16*g.L = 16*x*g.L*y from fun _ _ => by ring]
  refine le_trans ?_ (can.eps_lower m z)
  exact mul_le_mul hc (le_add_of_nonneg_left g.ht) (by positivity) (by positivity)


variable {m : Physical H} {ω : Lift H N}

/-- All inputs to the frozen comparison that follow from the two weak
events. The last estimate against the fixed collar is separate. -/
structure Frozen (ω : Lift H N) (r : ℕ) (z : ℂ) (M B K : ℝ)
    (bad : Finset (Lift H N)) : Prop where
  M0 : 0 ≤ M
  B0 : 0 ≤ B
  original : Residual.EntryBound ω z M
  edge : ∀ i j, ‖Qedge ω z i j‖ ≤ B
  returns : ∀ τ ∈ bad, ∀ x y,
    Residual.EntryBound τ z M ∧
    (∀ i, ‖(Qvertex τ z i)⁻¹‖ ≤ B) ∧
    IsUnit (Local.ext τ r x y z (Qedge τ z)) ∧
    IsUnit (Local.ext τ r x y z (Qedge ω z)) ∧
    Mass τ r x y z (Qedge τ z) K ∧ Mass τ r x y z (Qedge ω z) K

theorem frozen_of_paths [NeZero N] {M C D R U : ℝ}
    (sz : Sizes g m M C D R c g.L) (hz : g.d.Inside z)
    {bad : Finset (Lift H N)} (hω : ω ∈ bad)
    (weak : ∀ τ ∈ bad, (g.profile m r τ).Omega 1 z)
    (paths : ∀ τ ∈ bad, Paths g m r τ M C D R)
    (hU : 0 ≤ U)
    (ub : ∀ τ (hτ : τ ∈ bad) x y, ((paths τ hτ).data z hz).W x y x y ≤ U) :
    Frozen ω r z (2*U+1) (1/c+2*M+1) M bad := by
  have ha : g.d.All z := ⟨hz.1,hz.2.1⟩
  have zp := g.d.hb.trans_le ha.2
  have env := g.env_pos m ha
  have he := envelope_one sz ha
  have hM := sz.Mpos
  have hc := sz.cpos
  have hd (τ) (hτ : τ ∈ bad) : directed τ m z ≤ g.envelope m z := by
    have h : directed τ m z ≤ 1*g.envelope m z := (weak τ hτ).2.1
    rwa [one_mul] at h
  have ht (τ) (hτ : τ ∈ bad) := size_test sz ha (by
    linarith only [hd τ hτ,env] : directed τ m z ≤ 3*g.envelope m z)
  have hg (τ) (hτ : τ ∈ bad) : Residual.EntryBound τ z (2*U+1) := by
    intro x y
    have hΛ : discrepancy τ r z ≤ 1 := by
      have hh : residue τ z + discrepancy τ r z ≤ 1*g.eps m z := (weak τ hτ).2.2
      have hr : 0 ≤ residue τ z := max₀_nonneg ..
      have h' : g.eps m z ≤ g.envelope m z := star_lower ..
      linarith only [hh,hr,h',he]
    have h₁ : ‖localEntry τ r x y z (Qedge τ z)‖ ≤ 2*U :=
      (((paths τ hτ).data z hz).compare zp hM sz.Cpos (ht τ hτ) x y).2 x y |>.trans
        (mul_le_mul_of_nonneg_left (ub τ hτ x y) (by norm_num))
    have h₂ := (discrepancy_bound τ r x y z).trans hΛ
    linarith only [h₁,h₂,norm_sub_norm_le (green (adjacency τ) z x y)
      (localEntry τ r x y z (Qedge τ z))]
  refine ⟨by positivity, by positivity, hg ω hω, ?_, ?_⟩
  · intro i j
    by_cases h : H.Adj i j
    · have hh := (directed_bound ω m z i j).trans (hd ω hω)
      have hi : 0 ≤ 1/c := by positivity
      linarith only [he,hM,hh,hi,sz.edge z hz i j h,
        norm_sub_norm_le (Qedge ω z i j) (m.edge z i j)]
    rw [Qedge_of_nonedge ω z h,norm_zero]
    positivity
  intro τ hτ x y
  let p := (paths τ hτ).data z hz
  have ht' := p.compare zp hM sz.Cpos (ht τ hτ) x y
  have hf := p.compare_weights (Qedge ω z) zp hM sz.Cpos (ht ω hω) x y
  refine ⟨hg τ hτ,?_,ht'.1,hf.1,p.mass x y _ ht'.2,p.mass x y _ hf.2⟩
  intro i
  have hdiff := (vertex_error τ m z zp env.le hM (sz.vertex z ha) (hd τ hτ) (sz.shift z ha) i).trans
    (sz.vertexLoss z hz)
  rw [norm_sub_rev] at hdiff
  have hlo : c ≤ ‖Qvertex τ z i‖ := by
    linarith only [sz.vlo z hz i,hc,hdiff,norm_sub_norm_le (m.vertex z i) (Qvertex τ z i)]
  rw [norm_inv,← one_div]
  exact (one_div_le_one_div_of_le hc hlo).trans (by linarith)


theorem freeze_ready (reg : Local.Regular m S δ J c) (hd : 3 ≤ H.maxDegree)
    (deg : ∀ i, 3 ≤ H.degree i) (can : Canonical H.maxDegree γ β δ a b₀ S B g)
    (sz : CostSizes g m γ J c) (hz : g.d.Inside z)
    {I : Type} [Fintype I] {witness : Site V N → Site V N → I → Lift H N → Prop}
    {x y : Site V N} {k : I}
    (hω : ω ∈ violation (goodSet H N γ) (localRadius H.maxDegree N γ)
      m g.B (g.eps m) g.L z witness x y k) :
    Frozen ω (localRadius H.maxDegree N γ) z (2*U₀ (Fintype.card V) J + 1)
      (1/c + 2*M₀ (Fintype.card V) J + 1) (M₀ (Fintype.card V) J)
      (violation (goodSet H N γ) (localRadius H.maxDegree N γ)
        m g.B (g.eps m) g.L z witness x y k) := by
  letI : NeZero N := ⟨by exact_mod_cast (zero_lt_one.trans_le can.pos).ne'⟩
  choose p ub using reg.comparisons hd deg can
  exact frozen_of_paths sz hz hω (fun _ h => (mem_event.mp h).2.1.1)
    (fun τ h => p τ (mem_event.mp h).1)
    ((zero_le_one.trans reg.one).trans (const_order (Fintype.card V) reg.one).1)
    (fun τ h => ub τ (mem_event.mp h).1 z hz)


variable {α κ ν : Type} {A : PosEdge H → Type} [∀ e, Fintype (A e)]
    [∀ e, DecidableEq (A e)] [Fintype α] [DecidableEq α] [Fintype κ] [DecidableEq κ]
    [Fintype ν] [DecidableEq ν] {s : Slots A α N} {rev : Groups A → Bool}
    {x y : Site V N} {M B' K t tol δ' : ℝ} {bad : Finset (Lift H N)}

/-- Instantiate all the return estimates on the very same bad set.
Only the deterministic comparison with the frozen collar remains. -/
def Frozen.sample [NeZero N] (h : Frozen ω r z M B' K bad)
    (P : Sites κ ν ω s rev x y) (p : Separation P z) (b : Bounds P p t δ')
    (hcompare : ∀ σ, let τ := orientedSwitch ω s rev σ
      τ ∈ bad → ‖localEntry τ r x y z (Qedge ω z) - (P.A z)⁻¹ P.u P.t‖ ≤ b.residual)
    (hcost : t + freezeCost N M (modifications A α) B' z * K ≤ tol) :
    Sample ω s rev x y r z tol δ' bad where
  Interior := κ
  Exterior := ν
  P := P
  p := p
  t := t
  bounds := b
  M := M
  B := B'
  L := K
  M0 := h.M0
  B0 := h.B0
  original := h.original
  edge := h.edge
  returns := by
    intro σ τ hτ
    obtain ⟨he,hi,hu,hf,hm,hg⟩ := h.returns τ hτ x y
    exact ⟨he,hi,hu,hf,hm,hg,hcompare σ hτ⟩
  freeze := hcost

end RandomLift.Green
end

