import RandomLift.Full.Change
import RandomLift.Full.Start

/-! C.transport: a complete numerical short step on actual empirical coordinates. -/
noncomputable section
namespace RandomLift.Local
open Continuation Scale
variable {V : Type*} [LinearOrder V] [Fintype V] {H : SimpleGraph V} [DecidableRel H.Adj]
  {N : ℕ} [NeZero N] {ω : Lift H N} {m : Physical H} {r : ℕ} {z w : ℂ}
  {g : Regime N} {M C D R c L : ℝ}

def fullCost (M : ℝ) (z w : ℂ) := 2 * ‖z-w‖ * ((2*M+1)/z.im)
def edgeCost (M c : ℝ) (z w : ℂ) :=
  (fullCost M z w + fullCost M z w*(M+1))/c
def driftCost (M : ℝ) (z w : ℂ) := ‖z-w‖ / min z.im w.im * M

/-- These are scalar inequalities and deterministic bounds for the physical
solution, common to every lift. The grid step can be any sufficiently small
positive number. -/
structure Sizes (g : Regime N) (m : Physical H) (M C D R c L : ℝ) : Prop where
  Mpos : 0 ≤ M
  Cpos : 0 ≤ C
  Dpos : 0 ≤ D
  Rpos : 0 ≤ R
  cpos : 0 < c
  deg : ∀ i, 3 ≤ H.degree i
  vertex : ∀ z, g.d.All z → ∀ i, ‖m.vertex z i‖ ≤ M
  edge : ∀ z, g.d.Inside z → ∀ i j, H.Adj i j → ‖m.edge z i j‖ ≤ M
  vlo : ∀ z, g.d.Inside z → ∀ i, 3*c ≤ ‖m.vertex z i‖
  elo : ∀ z, g.d.Inside z → ∀ i j, H.Adj i j → 3*c ≤ ‖m.edge z i j‖
  shift : ∀ z, g.d.All z → M * (Fintype.card V * g.envelope m z) ≤ 1/2
  startScale : ∀ z, g.d.All z → (1+M)*g.envelope m z ≤ 1
  perturb : ∀ z, g.d.All z → 3*g.envelope m z * (D*C*(M/4)) ≤ 1/2
  close : ∀ z, g.d.Inside z → g.envelope m z ≤ c
  vertexLoss : ∀ z, g.d.Inside z → 2*M^2*Fintype.card V*g.envelope m z ≤ c
  mesh : 30*g.d.step ≤ g.d.bottom
  losses : ∀ z w, g.d.Inside z → g.d.Inside w → ‖z-w‖ ≤ 3*g.d.step →
    fullCost M z w ≤ c ∧ edgeCost M c z w ≤ c ∧
    edgeCost M c z w + driftCost M z w ≤ g.envelope m w / 4 ∧
    edgeCost M c z w/c^2 + ‖z-w‖ + Fintype.card V * edgeCost M c z w ≤
      (1/L)^3 * g.eps m w / 4 ∧
    fullCost M z w + (edgeCost M c z w*M + ‖z-w‖ * R) ≤ g.eps m w/8

structure Paths (g : Regime N) (m : Physical H) (r : ℕ) (ω : Lift H N) (M C D R : ℝ) where
  data : ∀ z, g.d.Inside z → PathData ω r m z M C D
  mass : ∀ z (hz : g.d.Inside z) x y a, a ∈ patch ω r x y →
    4 * ∑ u, ((data z hz).W x y a u)^2 ≤ R
  one : 1 ≤ M
  high : ∀ z, g.d.All z → g.d.top z.re ≤ z.im →
    WalkSeries.High H z H.maxDegree ∧ 2 ≤ ‖z‖ ∧ ∀ i j, ‖m.edge z i j‖ ≤ 1/2

variable (h : Sizes g m M C D R c L) (p : Paths g m r ω M C D R)
include h

theorem envelope_one (hz : g.d.All z) : g.envelope m z ≤ 1 := by
  have ht := g.env_pos m hz
  linarith only [h.startScale z hz,mul_nonneg h.Mpos ht.le]

omit [NeZero N] in
theorem size_test (hz : g.d.All z) (hu : directed ω m z ≤ 3*g.envelope m z) :
    directed ω m z * (D*C*(M/4)) ≤ 1/2 :=
  (mul_le_mul_of_nonneg_right hu
    (mul_nonneg (mul_nonneg h.Dpos h.Cpos) (div_nonneg h.Mpos (by norm_num)))).trans
    (h.perturb _ hz)

include p

theorem bounds : Bounds g m r ω M := by
  have ht {z : ℂ} (hz : g.d.All z) (ok : (g.profile m r ω).Omega (1/2) z) :
      directed ω m z ≤ g.envelope m z := by
    have hu : directed ω m z ≤ 1/2 * g.envelope m z := ok.2.1
    linarith [g.env_pos m hz]
  have low {z : ℂ} (hz : g.d.Inside z) (ok : (g.profile m r ω).Omega (1/2) z) :
      Kernel ω r m z M := by
    have ha : g.d.All z := ⟨hz.1,hz.2.1⟩
    exact (p.data _ hz).kernel (g.d.hb.trans_le ha.2) h.Mpos h.Cpos
      (size_test h ha (by linarith [g.env_pos m ha,ht ha ok]))
  refine ⟨h.Mpos,h.vertex,h.shift,?_,?_,?_⟩
  · intro E hE
    exact h.startScale _ (by simp [Domain.All,hE])
  · intro z hz ok x y
    rcases le_total z.im (g.d.top z.re) with hl|hl
    · have hk := low ⟨hz.1,hz.2,hl⟩ ok
      exact change ω r x y z (ok.1.2 x y) (hk.phys x y) (hk.empirical x y) (hk.mass x y)
        (g.env_pos m hz).le (fun i j => (directed_bound ω m z i j).trans (ht hz ok))
    obtain ⟨hh,hs,hm⟩ := p.high _ hz hl
    have hq (i j : V) : ‖Qedge ω z i j‖ ≤ 1 := by
      have hu : directed ω m z ≤ 1/2 * g.envelope m z := ok.2.1
      linarith only [hu,envelope_one h hz,directed_bound ω m z i j,hm i j,
        norm_sub_norm_le (Qedge ω z i j) (m.edge z i j)]
    exact (extension_change hh hs hq (fun i j => (hm i j).trans (by norm_num))
      (g.env_pos m hz).le (fun i j => (directed_bound ω m z i j).trans (ht hz ok))).trans
      (le_mul_of_one_le_right (g.env_pos m hz).le p.one)
  intro z hz ok x
  rcases le_total z.im (g.d.top z.re) with hl|hl
  · exact (low ⟨hz.1,hz.2,hl⟩ ok).diag x
  obtain ⟨hh,hs,hm⟩ := p.high _ hz hl
  exact (extension_entry hh (fun i j => (hm i j).trans (by norm_num)) x x).trans
    ((div_le_one_of_le₀ hs hh.zpos.le).trans p.one)

omit [NeZero N] in
theorem transport_row_bound (hz : g.d.Inside z) (hu : directed ω m z ≤ 3*g.envelope m z)
    (x y a : Site V N) (hin : a ∈ patch ω r x y) :
    ∑ u, ‖(ext ω r x y z (Qedge ω z))⁻¹ a u‖^2 ≤ R := by
  have ha : g.d.All z := ⟨hz.1,hz.2.1⟩
  have hq := ((p.data _ hz).compare (g.d.hb.trans_le ha.2) h.Mpos h.Cpos
    (size_test h ha hu) x y).2
  have hs := Tree.squareMass (b := fun _ => 1) (fun _ => zero_le_one) hq a
  simp only [one_mul] at hs
  exact hs.trans (p.mass z hz x y a hin)

/-- No condition at the destination is needed beyond membership of the
spectral domain. -/
theorem moves : Moves g m r ω L := by
  intro z w hz hw hd ho
  have az : g.d.All z := ⟨hz.1,hz.2.1⟩
  have aw : g.d.All w := ⟨hw.1,hw.2.1⟩
  have zpos := g.d.hb.trans_le az.2
  have wpos := g.d.hb.trans_le aw.2
  have hnear : 10*‖z-w‖ ≤ min z.im w.im :=
    le_trans (by linarith only [hd,h.mesh] : 10*‖z-w‖ ≤ g.d.bottom) (le_min az.2 aw.2)
  have he := eps_near g m h.deg az aw hnear
  have hs := envelope_near g m h.deg az aw hnear
  have h1 := envelope_one h az
  have hz0 := g.env_pos m az
  have hw0 := g.env_pos m aw
  have hu : directed ω m z ≤ g.envelope m z := by
    have hh : directed ω m z ≤ 1 * g.envelope m z := ho.2.1
    rwa [one_mul] at hh
  have hu3 : directed ω m z ≤ 3*g.envelope m z := by linarith
  have ht := size_test h az hu3
  have hΛ : discrepancy ω r z ≤ 1 := by
    have hsum : residue ω z + discrepancy ω r z ≤ 1 * g.eps m z := ho.2.2
    have hr : 0 ≤ residue ω z := max₀_nonneg ..
    have ht' : g.eps m z ≤ g.envelope m z := star_lower ..
    linarith
  have hdiag (x : Site V N) : (green (adjacency ω) z x x).im ≤ 2*M+1 := by
    have hwgt := ((p.data _ hz).compare zpos h.Mpos h.Cpos ht x x).2 x x
    have hh := (discrepancy_bound ω r x x z).trans hΛ
    have ht' := norm_sub_norm_le (green (adjacency ω) z x x)
      (localEntry ω r x x z (Qedge ω z))
    unfold localEntry at hh ht'
    exact (Complex.im_le_norm _).trans (by linarith only [hwgt,hh,ht',(p.data _ hz).diag x])
  have hg := green_short_step (adjacency_hermitian ω) zpos wpos
    (by linarith [(hnear.trans (min_le_left ..)),norm_nonneg (z-w)] : 2*‖z-w‖ ≤ z.im) hdiag
  have hh := h.Mpos
  have hc := h.cpos
  have hf : 0 ≤ fullCost M z w := by unfold fullCost; positivity
  have hq : 0 ≤ edgeCost M c z w := by unfold edgeCost; positivity
  obtain ⟨hfull,hedge,hU,hρ,hG⟩ := h.losses z w hz hw hd
  have vl (i : V) : c ≤ ‖Qvertex ω w i‖ := by
    have hdiff := (vertex_error ω m z zpos hz0.le hh (h.vertex _ az) hu
      (h.shift _ az) i).trans (h.vertexLoss _ hz)
    rw [norm_sub_rev] at hdiff
    have ha : ‖Qvertex ω w i - Qvertex ω z i‖ ≤ fullCost M z w := (means_step hg).1 i
    rw [norm_sub_rev] at ha
    linarith only [h.vlo _ hz i,hdiff,ha,hfull,
      norm_sub_norm_le (m.vertex z i) (Qvertex ω z i),
      norm_sub_norm_le (Qvertex ω z i) (Qvertex ω w i)]
  have qhi (i j : V) (hij : H.Adj i j) : ‖Qedge ω z i j‖ ≤ M+1 := by
    linarith only [(directed_bound ω m z i j).trans (hu.trans h1),h.edge _ hz i j hij,
      norm_sub_norm_le (Qedge ω z i j) (m.edge z i j)]
  have hqstep : ∀ i j, ‖Qedge ω w i j - Qedge ω z i j‖ ≤ edgeCost M c z w :=
    edge_step zpos wpos hc hf (by positivity) vl qhi hg
  have qlo (i j : V) (hij : H.Adj i j) : 2*c ≤ ‖Qedge ω z i j‖ := by
    have hdiff := (directed_bound ω m z i j).trans (hu.trans (h.close _ hz))
    rw [norm_sub_rev] at hdiff
    linarith only [h.elo _ hz i j hij,hdiff,norm_sub_norm_le (m.edge z i j) (Qedge ω z i j)]
  have qw (i j : V) (hij : H.Adj i j) : c ≤ ‖Qedge ω w i j‖ := by
    have hdiff := (hqstep i j).trans hedge
    rw [norm_sub_rev] at hdiff
    linarith only [qlo i j hij,hdiff,norm_sub_norm_le (Qedge ω z i j) (Qedge ω w i j)]
  have hδ : 0 ≤ driftCost M z w := mul_nonneg
    (div_nonneg (norm_nonneg _) (lt_min zpos wpos).le) hh
  have du := (directed_step hqstep (drift m h.deg zpos wpos hh (h.edge z hz)
    (h.edge w hw)) (add_nonneg hq hδ)).trans (add_le_add le_rfl hU)
  have hv : directed ω m w ≤ 3*g.envelope m w := by linarith only [hu,du,hs,hw0]
  have hv' := size_test h aw hv
  have adm : Admissible ω r w :=
    ⟨fun i j hij => norm_pos_iff.mp (hc.trans_le (qw i j hij)),
      (p.data _ hw).empirical_unit wpos hh h.Cpos hv'⟩
  refine ⟨adm, ?_, hs, du, ?_, ?_⟩
  · change g.eps m z ≤ 3*g.eps m w / 2
    linarith only [he,g.eps_pos m aw]
  · exact (residue_step hc hq (fun i j hij => by linarith [qlo i j hij]) qw hqstep).trans
      (add_le_add le_rfl hρ)
  refine (discrepancy_step hqstep hq hf hh h.Rpos hg ho.1 adm
    ((p.data _ hz).kernel zpos hh h.Cpos ht).empirical
    ((p.data _ hw).kernel wpos hh h.Cpos hv').empirical
    ?_ (fun x y => transport_row_bound h p hw hv x y x (left_mem_pairBall ..))).trans (add_le_add le_rfl hG)
  intro x y
  refine le_trans (le_of_eq ?_) (transport_row_bound h p hz hu3 x y y (right_mem_pairBall ..))
  exact Finset.sum_congr rfl fun u _ => by rw [(ext_symm ω r z x y (Qedge ω z)).apply y u]

end RandomLift.Local
