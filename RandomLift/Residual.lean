import RandomLift.Empirical
import RandomLift.Sampling

/-!
# Residual reduction and bias on a labelled lift

All thresholds in this file are finite-size real numbers. The exceptional
set consists of indices in the tail fibre. The boundary population uses the
same index set, with centering performed before truncation.
-/

noncomputable section

namespace RandomLift.Residual

open Finset RandomLift.Algebra RandomLift.Sampling

private theorem norm_le_of_sub (x y : ℂ) : ‖x‖ ≤ ‖x-y‖ + ‖y‖ := by
  simpa only [sub_add_cancel] using norm_add_le (x-y) y

section Data

variable {V : Type*} [LinearOrder V] [Fintype V] {H : SimpleGraph V} [DecidableRel H.Adj]
  {N : ℕ} (ω : Lift H N) (z : ℂ) (i j : V)

/-- R.data. First diagonal entry of the two-site restriction. -/
def diag (x : Fin N) : ℂ := green (adjacency ω) z (i,x) (i,x)

/-- R.data. Off-diagonal entry, with the head determined by the lift. -/
def middle (x : Fin N) : ℂ := green (adjacency ω) z (i,x) (j,edgePerm ω i j x)

/-- R.data. Second diagonal entry, indexed by the same tail. -/
def headDiag (x : Fin N) : ℂ := diag ω z j (edgePerm ω i j x)

def zeta (x : Fin N) : ℂ := defect (diag ω z i x) (middle ω z i j x) (headDiag ω z i j x)

def edgeR : ℂ := residual (Qedge ω z i j) z (outgoingExcept (Qedge ω z) i j)

def donorValue (x : Fin N) : ℂ :=
  donor (diag ω z i x) (middle ω z i j x) (headDiag ω z i j x)

def population (bad : Finset (Fin N)) : Fin N → ℂ :=
  truncatedDonor bad (diag ω z i) (middle ω z i j) (headDiag ω z i j) (Qedge ω z i j)

def donorAvg (bad : Finset (Fin N)) : ℂ :=
  let U := univ \ bad
  (U.card : ℂ)⁻¹ * ∑ x ∈ U, donorValue ω z i j x

def EntryBound (M : ℝ) : Prop := ∀ x y, ‖green (adjacency ω) z x y‖ ≤ M

def Fluct (bad : Finset (Fin N)) (r M : ℝ) : Prop :=
  Fluctuations (diag ω z i) (middle ω z i j) (headDiag ω z i j)
    (Qvertex ω z i) (pairAvg ω z i j) (Qvertex ω z j) bad r M

theorem mean_diag : mean (diag ω z i) = Qvertex ω z i := by
  simp only [mean, diag, Qvertex, Fintype.card_fin, div_eq_mul_inv, mul_comm]

theorem mean_middle (h : H.Adj i j) : mean (middle ω z i j) = pairAvg ω z i j := by
  simp only [mean, middle, pairAvg, if_pos h, Fintype.card_fin, div_eq_mul_inv, mul_comm]

theorem mean_head : mean (headDiag ω z i j) = Qvertex ω z j := by
  rw [← mean_diag]
  unfold mean headDiag
  rw [Equiv.sum_comp (edgePerm ω i j) (diag ω z j)]

variable {ω z i j} {bad : Finset (Fin N)} {r M : ℝ}

theorem diag_pos (hz : 0 < z.im) (x : Fin N) : 0 < (diag ω z i x).im :=
  green_im_pos (adjacency_hermitian ω) hz (i,x)

theorem diag_ne_zero (hz : 0 < z.im) (x : Fin N) : diag ω z i x ≠ 0 := by
  intro hx
  have hp := diag_pos (ω := ω) (i := i) hz x
  simp [hx] at hp

/-- R.reduce. This coarse bound applies on the exceptional set as well. -/
theorem globalDefect (hM : EntryBound ω z M) (x : Fin N) :
    ‖zeta ω z i j x‖ ≤ M^2 + M + M^2 := by
  have ha : ‖diag ω z i x‖ ≤ M := hM _ _
  have hb : ‖middle ω z i j x‖ ≤ M := hM _ _
  have hc : ‖headDiag ω z i j x‖ ≤ M := hM _ _
  have hM0 := (norm_nonneg _).trans ha
  unfold zeta defect
  apply (norm_sub_le _ _).trans
  rw [norm_mul, sq M]
  apply add_le_add _ (mul_le_mul ha hc (norm_nonneg _) hM0)
  apply (norm_sub_le _ _).trans
  rw [norm_pow, sq]
  exact add_le_add (mul_le_mul hb hb (norm_nonneg _) hM0) hb

variable [NeZero N]

theorem norm_Qvertex (hM : EntryBound ω z M) (i : V) : ‖Qvertex ω z i‖ ≤ M := by
  rw [← mean_diag]
  exact norm_mean_le fun _ => hM _ _

theorem norm_pairAvg (hM : EntryBound ω z M) (h : H.Adj i j) :
    ‖pairAvg ω z i j‖ ≤ M := by
  rw [← mean_middle ω z i j h]
  exact norm_mean_le fun _ => hM _ _

/-- R.entries. The errors from comparison at two roots are paid through
the oscillation. The loss for excluded indices is the true fraction. -/
theorem fluctuations (h : H.Adj i j) (hM : EntryBound ω z M) (hr : 0 ≤ r)
    (ha : ∀ x, x ∉ bad → ∀ y, y ∉ bad → ‖diag ω z i x - diag ω z i y‖ ≤ r)
    (hb : ∀ x, x ∉ bad → ∀ y, y ∉ bad → ‖middle ω z i j x - middle ω z i j y‖ ≤ r)
    (hc : ∀ x, x ∉ bad → ∀ y, y ∉ bad → ‖headDiag ω z i j x - headDiag ω z i j y‖ ≤ r) :
    Fluct ω z i j bad (r + fraction bad * (2*M)) (2*M) := by
  have ha' : ∀ x, ‖diag ω z i x‖ ≤ M := fun _ => hM _ _
  have hb' : ∀ x, ‖middle ω z i j x‖ ≤ M := fun _ => hM _ _
  have hc' : ∀ x, ‖headDiag ω z i j x‖ ≤ M := fun _ => hM _ _
  unfold Fluct
  rw [← mean_diag, ← mean_middle ω z i j h, ← mean_head ω z i j]
  refine ⟨deviation bad hr ha' ha, deviation bad hr hb' hb, deviation bad hr hc' hc,
    ?_, ?_, ?_⟩
  · intro x _
    rw [two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (ha' x) (norm_mean_le ha'))
  · intro x _
    rw [two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (hb' x) (norm_mean_le hb'))
  · intro x _
    rw [two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (hc' x) (norm_mean_le hc'))

/-- R.defect. Both correction terms are complex averages on the tail fibre. -/
theorem signed (hz : 0 < z.im) (h : H.Adj i j) (hp : pairAvg ω z i j ≠ 0) :
    -pairAvg ω z i j * Qvertex ω z j * edgeR ω z i j =
      mean (zeta ω z i j) - mean (fun x => (middle ω z i j x - pairAvg ω z i j)^2)
        + mean (fun x => (diag ω z i x - Qvertex ω z i) *
            (headDiag ω z i j x - Qvertex ω z j)) :=
  signedAverage (mean_diag ω z i) (mean_middle ω z i j h) (mean_head ω z i j)
    (Qvertex_ne_zero ω hz i) (Qvertex_ne_zero ω hz j) hp (reconstruction_head ω hz i j)

/-- R.reduce, retaining the exact denominator and fluctuation errors. -/
theorem reduce (hz : 0 < z.im) (h : H.Adj i j) (hp : pairAvg ω z i j ≠ 0)
    (hf : Fluct ω z i j bad r M) :
    ‖edgeR ω z i j‖ ≤ (meanNorm (zeta ω z i j) + 2 * (r^2 + fraction bad * M^2))
      / (‖pairAvg ω z i j‖ * ‖Qvertex ω z j‖) :=
  reduceResidual (mean_diag ω z i) (mean_middle ω z i j h) (mean_head ω z i j)
    (Qvertex_ne_zero ω hz i) (Qvertex_ne_zero ω hz j) hp
    (reconstruction_head ω hz i j) hf

/-- R.reduce, pointwise estimate on each retained root. -/
theorem goodDefect {B : ℝ} (hz : 0 < z.im) (h : H.Adj i j) (hp : pairAvg ω z i j ≠ 0)
    (hf : Fluct ω z i j bad r M) (hB : EntryBound ω z B) (x : Fin N) (hx : x ∉ bad) :
    ‖zeta ω z i j x‖ ≤ (4*B + 1)*r +
      ‖pairAvg ω z i j‖ * ‖Qvertex ω z j‖ * ‖edgeR ω z i j‖ := by
  have he : ‖zeta ω z i j x - defect (Qvertex ω z i) (pairAvg ω z i j) (Qvertex ω z j)‖
      ≤ (4*B + 1)*r :=
    defect_lipschitz (hB _ _) (hB _ _) (norm_pairAvg hB h) (norm_Qvertex hB j)
      (hf.ain x hx) (hf.bin x hx) (hf.cin x hx)
  rw [← empirical_signedResidual ω hz hp] at he
  have hn := norm_le_of_sub (zeta ω z i j x)
    (-pairAvg ω z i j * Qvertex ω z j * edgeR ω z i j)
  apply hn.trans
  exact add_le_add he (by rw [norm_mul, norm_mul, norm_neg])


/-- B.donor on a good edge. Any positive uniform lower bound on the
diagonal can be substituted into the pointwise estimate. -/
theorem goodDonor {B : ℝ} (hz : 0 < z.im) (h : H.Adj i j) (hp : pairAvg ω z i j ≠ 0)
    (hf : Fluct ω z i j bad r M) (hB : EntryBound ω z B) (x : Fin N) (hx : x ∉ bad) :
    ‖donorValue ω z i j x - Qedge ω z i j‖ ≤
      ((4*B+1)*r + ‖pairAvg ω z i j‖ * ‖Qvertex ω z j‖ * ‖edgeR ω z i j‖
        + r + ‖Qedge ω z i j‖ * r) / ‖diag ω z i x‖ :=
  individualDonor (diag_ne_zero hz x) (pairAvg_eq ω hz i j)
    (goodDefect hz h hp hf hB x hx) (hf.bin x hx) (hf.ain x hx)

variable {B d : ℝ}

omit [NeZero N] in
theorem population_bound (hd : 0 ≤ d)
    (hgood : ∀ x, x ∉ bad → ‖donorValue ω z i j x - Qedge ω z i j‖ ≤ d)
    (x : Fin N) : ‖population ω z i j bad x‖ ≤ d := by
  unfold population truncatedDonor
  by_cases hx : x ∈ bad
  · rw [if_pos hx, norm_zero]
    exact hd
  · rw [if_neg hx]
    exact hgood x hx

/-- The two costs are the centered product and the fluctuation correction.
The global entry envelope is B, the exceptional fluctuation bound is M. -/
def biasError (ω : Lift H N) (z : ℂ) (i j : V) (bad : Finset (Fin N))
    (B r M d : ℝ) : ℝ :=
  (r*d + fraction bad * (B^2 + B + B^2 + M + ‖Qedge ω z i j‖*M)
    + 2 * (r^2 + fraction bad*M^2)) / ‖Qvertex ω z i‖

/-- G.mean for the full-fibre truncated population. -/
theorem empiricalDonor (hz : 0 < z.im) (h : H.Adj i j) (hp : pairAvg ω z i j ≠ 0)
    (hf : Fluct ω z i j bad r M) (hB : EntryBound ω z B) (hr : 0 ≤ r) (hd : 0 ≤ d)
    (hgood : ∀ x, x ∉ bad → ‖donorValue ω z i j x - Qedge ω z i j‖ ≤ d) :
    ‖mean (population ω z i j bad) + Qedge ω z i j * Qvertex ω z j * edgeR ω z i j‖
      ≤ biasError ω z i j bad B r M d :=
  donorEstimate (mean_diag ω z i) (mean_middle ω z i j h) (mean_head ω z i j)
    (Qvertex_ne_zero ω hz i) (Qvertex_ne_zero ω hz j) hp
    (reconstruction_head ω hz i j) rfl hf hr hd (fun x _ => diag_ne_zero hz x)
    hgood (fun x _ => globalDefect hB x)

/-- G.mean with normalization by the number of retained roots. -/
theorem empiricalDonorAvg (hz : 0 < z.im) (h : H.Adj i j) (hp : pairAvg ω z i j ≠ 0)
    (hf : Fluct ω z i j bad r M) (hB : EntryBound ω z B) (hr : 0 ≤ r) (hd : 0 ≤ d)
    (hne : (univ \ bad).Nonempty)
    (hgood : ∀ x, x ∉ bad → ‖donorValue ω z i j x - Qedge ω z i j‖ ≤ d) :
    ‖(donorAvg ω z i j bad - Qedge ω z i j) +
      Qedge ω z i j * Qvertex ω z j * edgeR ω z i j‖
      ≤ fraction bad*d + biasError ω z i j bad B r M d := by
  have h₁ : ‖(donorAvg ω z i j bad - Qedge ω z i j) - mean (population ω z i j bad)‖
      ≤ fraction bad*d :=
    renormalizeDonor (A := diag ω z i) (B := middle ω z i j) (C := headDiag ω z i j)
      (w := Qedge ω z i j) hd hne hgood
  have h₂ := empiricalDonor hz h hp hf hB hr hd hgood
  have h₃ := (norm_add_le _ _).trans (add_le_add h₁ h₂)
  rw [← add_assoc, sub_add_cancel] at h₃
  exact h₃

/-- A residual improvement controls the mean of the data later sampled
without replacement. No independence of coordinates is used. -/
theorem population_mean {T : ℝ} (hz : 0 < z.im) (h : H.Adj i j)
    (hp : pairAvg ω z i j ≠ 0) (hf : Fluct ω z i j bad r M)
    (hB : EntryBound ω z B) (hr : 0 ≤ r) (hd : 0 ≤ d)
    (hgood : ∀ x, x ∉ bad → ‖donorValue ω z i j x - Qedge ω z i j‖ ≤ d)
    (hR : ‖edgeR ω z i j‖ ≤ T) :
    ‖mean (population ω z i j bad)‖ ≤ biasError ω z i j bad B r M d +
      ‖Qedge ω z i j‖ * ‖Qvertex ω z j‖ * T := by
  have h₁ := empiricalDonor hz h hp hf hB hr hd hgood
  apply (norm_le_of_sub _ (-(Qedge ω z i j * Qvertex ω z j * edgeR ω z i j))).trans
  rw [sub_neg_eq_add, norm_neg, norm_mul, norm_mul]
  exact add_le_add h₁ (mul_le_mul_of_nonneg_left hR (by positivity))

end Data

section Single

variable {V : Type*} [LinearOrder V] {H : SimpleGraph V} [DecidableRel H.Adj]
  {N : ℕ} (ω : Lift H N) {i j : V} (h : H.Adj i j) {s : Finset (Fin N)}

/-- Set an oriented matching, respecting the stored orientation. -/
def setEdge (p : Equiv.Perm (Fin N)) : Lift H N :=
  if hlt : i < j then Function.update ω ⟨(i,j),h,hlt⟩ p
  else Function.update ω ⟨(j,i),h.symm,lt_of_le_of_ne (le_of_not_gt hlt) h.ne.symm⟩ p.symm

@[simp] theorem edgePerm_setEdge (p : Equiv.Perm (Fin N)) :
    edgePerm (setEdge ω h p) i j = p := by
  by_cases hlt : i < j
  · simp [setEdge, edgePerm, hlt, h]
  · have hgt := lt_of_le_of_ne (le_of_not_gt hlt) h.ne.symm
    simp [setEdge, edgePerm, hlt, hgt, h.symm]

@[simp] theorem setEdge_id : setEdge ω h (edgePerm ω i j) = ω := by
  by_cases hlt : i < j
  · simp [setEdge, edgePerm, hlt, h]
  · have hgt := lt_of_le_of_ne (le_of_not_gt hlt) h.ne.symm
    simp [setEdge, edgePerm, hlt, hgt, h.symm]

omit [DecidableRel H.Adj] in
@[simp] theorem setEdge_setEdge (p q : Equiv.Perm (Fin N)) :
    setEdge (setEdge ω h p) h q = setEdge ω h q := by
  unfold setEdge
  split <;> simp

theorem edgePerm_setEdge_other (p : Equiv.Perm (Fin N)) {k l : V}
    (hk : (k,l) ≠ (i,j)) (hl : (k,l) ≠ (j,i)) :
    edgePerm (setEdge ω h p) k l = edgePerm ω k l := by
  have hk' : (l,k) ≠ (j,i) := fun hh => hk (congrArg Prod.swap hh)
  have hl' : (l,k) ≠ (i,j) := fun hh => hl (congrArg Prod.swap hh)
  unfold edgePerm
  split
  · unfold setEdge
    split
    · exact Function.update_of_ne (fun he => hk (congrArg Subtype.val he)) _ _
    · exact Function.update_of_ne (fun he => hl (congrArg Subtype.val he)) _ _
  · split
    · unfold setEdge
      split
      · rw [Function.update_of_ne (fun he => hl' (congrArg Subtype.val he))]
      · rw [Function.update_of_ne (fun he => hk' (congrArg Subtype.val he))]
    · rfl

/-- S.single. A uniform permutation acts on exactly the sampled tails. -/
def rematch (σ : Equiv.Perm ↥s) : Lift H N :=
  setEdge ω h ((edgePerm ω i j) * Equiv.Perm.ofSubtype (p := (· ∈ s)) σ)

def slot (i j : V) (s : Finset (Fin N)) : (↥s ⊕ ↥s) → V × Fin N :=
  Sum.elim (fun x => (i,x.val)) (fun x => (j,edgePerm ω i j x.val))

theorem rematch_apply (σ : Equiv.Perm ↥s) (x : ↥s) :
    edgePerm (rematch ω h σ) i j x = edgePerm ω i j (σ x) := by
  rw [rematch, edgePerm_setEdge, Equiv.Perm.mul_apply,
    Equiv.Perm.ofSubtype_apply_of_mem _ x.property]

theorem rematch_outside (σ : Equiv.Perm ↥s) {x : Fin N} (hx : x ∉ s) :
    edgePerm (rematch ω h σ) i j x = edgePerm ω i j x := by
  rw [rematch, edgePerm_setEdge, Equiv.Perm.mul_apply,
    Equiv.Perm.ofSubtype_apply_of_not_mem _ hx]

theorem rematch_other (σ : Equiv.Perm ↥s) {k l : V}
    (hk : (k,l) ≠ (i,j)) (hl : (k,l) ≠ (j,i)) :
    edgePerm (rematch ω h σ) k l = edgePerm ω k l :=
  edgePerm_setEdge_other ω h _ hk hl

@[simp] theorem rematch_id : rematch ω h (1 : Equiv.Perm ↥s) = ω := by
  simp [rematch]

theorem rematch_mul (σ τ : Equiv.Perm ↥s) :
    rematch (rematch ω h σ) h τ = rematch ω h (σ * τ) := by
  simp [rematch, mul_assoc]

theorem rematch_injective : Function.Injective (rematch ω h (s := s)) := by
  intro σ τ hst
  apply Equiv.ext
  intro x
  apply Subtype.ext
  apply (edgePerm ω i j).injective
  rw [← rematch_apply ω h σ x, ← rematch_apply ω h τ x, hst]

end Single

section Erasure

variable {V : Type*} [LinearOrder V] [Fintype V]
  {H : SimpleGraph V} [DecidableRel H.Adj]
  {N : ℕ} (ω : Lift H N) {i j : V} (h : H.Adj i j) {s : Finset (Fin N)}

/-- Represent the erased record by the set of all its compatible lifts.
The stored set contains all completions, including lifts outside good events. -/
def erased (s : Finset (Fin N)) (ω : Lift H N) : Finset (Lift H N) :=
  univ.image (fun σ : Equiv.Perm ↥s => rematch ω h σ)

theorem erased_rematch (σ : Equiv.Perm ↥s) :
    erased h s (rematch ω h σ) = erased h s ω := by
  ext η
  simp only [erased, mem_image, mem_univ, true_and, rematch_mul]
  constructor
  · rintro ⟨τ, rfl⟩
    exact ⟨σ * τ, rfl⟩
  · rintro ⟨τ, rfl⟩
    exact ⟨σ⁻¹ * τ, by rw [mul_inv_cancel_left]⟩

/-- S.single, with no previously selected completion excluded. -/
def completion (s : Finset (Fin N)) :
    Equiv.Perm ↥s ≃ ↥(fiber (erased h s) (erased h s ω) univ) :=
  Equiv.ofBijective
    (fun σ => ⟨rematch ω h σ, mem_fiber.mpr ⟨mem_univ _, erased_rematch ω h σ⟩⟩)
    ⟨fun _ _ he => rematch_injective ω h (congrArg Subtype.val he), by
      intro η
      have hη : η.val ∈ erased h s ω := by
        apply Eq.mp (congrArg (fun T => η.val ∈ T) (mem_fiber.mp η.property).2)
        exact mem_image.mpr ⟨1, mem_univ _, rematch_id _ _⟩
      obtain ⟨σ, _, hσ⟩ := mem_image.mp hη
      exact ⟨σ, Subtype.ext hσ⟩⟩

theorem completion_apply (σ : Equiv.Perm ↥s) :
    (completion ω h s σ).val = rematch ω h σ := rfl

/-- Conditional rarity on an erasure class controls the event for each
fixed sample, by S.transfer with the identity graph map. -/
theorem transfer_fixed (J : Finset (Lift H N)) {δ : ℝ} (hδ : 0 ≤ δ)
    (hrare : ∀ η ∈ J,
      prob (univ.filter fun σ : Equiv.Perm ↥s => rematch η h σ ∈ J) ≤ δ) :
    prob J ≤ δ := by
  have hw : ∀ η : Lift H N,
      ∑ _ ∈ fiber id η univ, (1 : ℝ) = 1 := by
    intro η
    have he : fiber id η univ = {η} := by ext; simp
    simp [he]
  have hh := transfer_via_equiv id (erased h s) J J (fun _ => 1)
    (fun _ => zero_le_one) hw (fun _ _ _ => rfl) (fun _ hx => hx)
    zero_lt_one hδ (fun η hη => by
      have he : fiber id η J = {η} := by
        ext ξ
        simp only [mem_fiber, id_eq, mem_singleton]
        exact ⟨And.right, fun h => ⟨h.symm ▸ hη, h⟩⟩
      simp [he])
    (fun _ => Equiv.Perm ↥s) (fun η => completion η h s)
    (fun η hη _ => hrare η hη)
  rwa [div_one] at hh

/-- Average over the original samples only after transferring within
each fixed sample. The detection probability is a lower bound for every
violating lift, not just an average over the lift distribution. -/
theorem transfer_single (J : Finset (Lift H N))
    (S : Finset (Finset (Fin N))) (tests : Lift H N → Finset (Finset (Fin N)))
    {δ : ℝ} (hδ : 0 ≤ δ) (hS : 0 < (S.card : ℝ))
    (hsub : ∀ η ∈ J, tests η ⊆ S)
    (hdetect : ∀ η ∈ J, 1/2 ≤ ((tests η).card : ℝ) / (S.card : ℝ))
    (hrare : ∀ η ∈ J, ∀ s ∈ tests η, prob (univ.filter fun σ : Equiv.Perm ↥s =>
      rematch η h σ ∈ J ∧ s ∈ tests (rematch η h σ)) ≤ δ) :
    prob J ≤ 2*δ := by
  let A := fun s => J.filter fun η => s ∈ tests η
  have hall : ∀ s, prob (A s) ≤ δ := by
    intro s
    apply transfer_fixed (s := s) h _ hδ
    intro η hη
    obtain ⟨hj,ht⟩ := mem_filter.mp hη
    simpa only [A, mem_filter] using hrare η hj s ht
  let n : ℝ := Fintype.card (Lift H N)
  have hn : 0 < n := by unfold n; positivity
  have hsum : ∑ η ∈ J, ((tests η).card : ℝ) = ∑ s ∈ S, ((A s).card : ℝ) := by
    calc
      _ = ∑ η ∈ J, ∑ s ∈ S, if s ∈ tests η then (1 : ℝ) else 0 := by
        apply sum_congr rfl
        intro η hη
        have he : S.filter (· ∈ tests η) = tests η := by
          ext s
          rw [mem_filter]
          exact and_iff_right_of_imp fun ht => hsub η hη ht
        rw [sum_boole, he]
      _ = _ := by rw [sum_comm]; simp only [sum_boole, A]
  have hcount : (J.card : ℝ) * (1/2 * S.card) ≤ (S.card : ℝ) * (δ * n) := by
    calc
      _ = ∑ _ ∈ J, 1/2 * (S.card : ℝ) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ η ∈ J, ((tests η).card : ℝ) :=
        sum_le_sum (fun η hη => (le_div_iff₀ hS).mp (hdetect η hη))
      _ = _ := hsum
      _ ≤ ∑ _ ∈ S, δ*n :=
        sum_le_sum (fun s _ => (div_le_iff₀ hn).mp (hall s))
      _ = _ := by rw [sum_const, nsmul_eq_mul]
  apply (div_le_iff₀ hn).mpr
  apply le_of_mul_le_mul_left _ hS
  linarith only [hcount]

end Erasure

section Rarity

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- R.cancel. The only first-order cost in the sum is the number of
unchanged pairs, multiplied by the one-pair envelope. -/
theorem sumRematched (σ : Equiv.Perm α) (Y : α → ℝ) {e δ : ℝ}
    (hy : ∀ x, Y x ≤ (if σ x = x then e else 0) + δ) :
    ∑ x, Y x ≤ (fixed σ).card * e + Fintype.card α * δ := by
  apply (sum_le_sum (fun x _ => hy x)).trans_eq
  rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, card_univ,
    nsmul_eq_mul, nsmul_eq_mul, fixed]

/-- R.rare at finite size. The sample may impose further tests without
weakening the bound. The cost δ is paid at every site. -/
theorem rarePermutation (E : Finset (Equiv.Perm α)) (Y : Equiv.Perm α → α → ℝ)
    {e δ t : ℝ} (k : ℕ) (he : 0 ≤ e)
    (hs : (k : ℝ)*e + Fintype.card α * δ ≤ 2*t*Fintype.card α)
    (hY : ∀ σ x, Y σ x ≤ (if σ x = x then e else 0) + δ)
    (ht : ∀ σ ∈ E, 2*t*Fintype.card α < ∑ x, Y σ x) :
    prob E ≤ 1 / (k.factorial : ℝ) := by
  apply prob_le_inv_factorial
  refine le_trans (Nat.mul_le_mul_right _ (card_le_card ?_)) (fixed_card α k)
  intro σ hσ
  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
  by_contra hk
  have hle : ((fixed σ).card : ℝ) ≤ k := by exact_mod_cast le_of_not_ge hk
  have hu := sumRematched σ _ (hY σ)
  exact not_lt_of_ge (hu.trans ((add_le_add (mul_le_mul_of_nonneg_right hle he) le_rfl).trans hs)) (ht σ hσ)

end Rarity

end RandomLift.Residual
