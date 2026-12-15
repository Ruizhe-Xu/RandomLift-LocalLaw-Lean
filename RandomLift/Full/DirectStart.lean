import RandomLift.Full.TreeEntry

/-!
# A finite, two-sided initialization argument

The error satisfies a homogeneous equation at all vertices whose
neighbours remain inside the patch. Contract along the two indices
separately. Neither extension to a cover nor a completed infinite graph is
needed in this argument.
-/

noncomputable section
open SimpleGraph Matrix Finset
open scoped Classical
namespace RandomLift.Local
open WalkSeries
variable {V : Type*} [LinearOrder V] [Fintype V] {H : SimpleGraph V}
  [DecidableRel H.Adj] {N R r : ℕ} {ω : Lift H N} {z : ℂ} {D c β : ℝ}
  {m : Physical H} {x y : Site V N} {q : Weight V}

def entryDiff (ω : Lift H N) (r : ℕ) (x y : Site V N) (z : ℂ) (q : Weight V) :=
  green (adjacency ω) z - (ext ω r x y z q)⁻¹

theorem interior_row {i : Site V N} (hi : i ∈ patch ω r x y)
    (hin : ∀ j, (liftGraph ω).Adj i j → j ∈ patch ω r x y) (j : Site V N) :
    ext ω r x y z q i j = (adjacency ω - Matrix.scalar (Site V N) z) i j := by
  have hs : slots ω r x y i = ∅ := by
    ext ⟨a,b⟩
    simp only [Finset.not_mem_empty, iff_false]
    intro he
    obtain ⟨-,ha,hb,-,hn⟩ := mem_filter.mp he
    exact hn (hin (b, edgePerm ω i.1 b i.2) ⟨hb,rfl⟩)
  have ha : cutMatrix ω r x y i j = adjacency ω i j := by
    rw [cutMatrix, Matrix.of_apply]
    split
    · rfl
    · next h =>
      have hh : ¬ (liftGraph ω).Adj i j := fun h' => h ⟨hi,hin j h'⟩
      simp [adjacency, adjMatrix_apply,hh]
  simp [ext, Tree.extension, Matrix.scalar_apply, diagonal_apply, hs, ha]

theorem entryDiff_row (h : High H z D) (hz : 0 < z.im) (hq : ∀ i j, ‖q i j‖ ≤ 1)
    {i : Site V N} (hi : i ∈ patch ω r x y)
    (hin : ∀ j, (liftGraph ω).Adj i j → j ∈ patch ω r x y) (j : Site V N) :
    z * entryDiff ω r x y z q i j =
      ∑ k ∈ (liftGraph ω).neighborFinset i, entryDiff ω r x y z q k j := by
  let A := ext ω r x y z q
  have hu : IsUnit A := extension_unit h hq
  have hm : ((adjacency ω - Matrix.scalar (Site V N) z) * A⁻¹) i j = (1 : Matrix _ _ ℂ) i j := by
    rw [← Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det _).mp hu),
      Matrix.mul_apply, Matrix.mul_apply]
    exact sum_congr rfl fun k _ => congrArg (· * A⁻¹ k j) (interior_row (q := q) (z := z) hi hin k).symm
  have ht : ((adjacency ω - Matrix.scalar (Site V N) z) * entryDiff ω r x y z q) i j = 0 := by
    rw [entryDiff, Matrix.mul_sub, mul_green (adjacency_hermitian ω) hz,
      Matrix.sub_apply, hm, sub_self]
  rw [Matrix.sub_mul, scalar_eq_smul_one, Matrix.smul_mul, Matrix.one_mul,
    Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, adjacency, adjMatrix_mul_apply] at ht
  exact (sub_eq_zero.mp ht).symm

theorem entryDiff_decay (h : High H z D) (hz : 0 < z.im)
    (hq : ∀ i j, ‖q i j‖ ≤ 1) {C : ℝ} (hC : 0 ≤ C) (j : Site V N)
    (hb : ∀ i ∈ patch ω r x y, ‖entryDiff ω r x y z q i j‖ ≤ C)
    (k : ℕ) (i : Site V N) (hi : ball (liftGraph ω) i k ⊆ patch ω r x y) :
    ‖entryDiff ω r x y z q i j‖ ≤ (D / ‖z‖)^k * C := by
  induction k generalizing i with
  | zero => simpa using hb i (hi (center_mem_ball ..))
  | succ k ih =>
    have h' (u : Site V N) (hu : (liftGraph ω).Adj i u) :
        ball (liftGraph ω) u k ⊆ patch ω r x y := by
      intro v hv
      apply hi
      rw [Nat.add_comm]
      exact ball_trans (adjacent_mem_ball (Or.inr hu)) hv
    apply le_of_mul_le_mul_left _ h.zpos
    rw [← norm_mul, entryDiff_row h hz hq (hi (center_mem_ball ..))
      (fun u hu => h' u hu (center_mem_ball ..))]
    apply (norm_sum_le _ _).trans
    apply (sum_le_sum (fun u hu => ih u (h' u ((mem_neighborFinset _ _ _).mp hu)))).trans
    rw [sum_const, nsmul_eq_mul, card_neighborFinset_eq_degree]
    have hd := (Initial.high_lift ω h).degree i
    have hD := h.positive
    apply (mul_le_mul_of_nonneg_right hd (by positivity)).trans
    rw [pow_succ', mul_assoc (D / ‖z‖), ← mul_assoc ‖z‖,
      mul_div_cancel₀ _ h.zpos.ne']

theorem entryDiff_bound (h : High H z D) (hz : 0 < z.im)
    (hq : ∀ i j, ‖q i j‖ ≤ 1) (x y : Site V N) :
    ‖entryDiff ω r x y z q x y‖ ≤ (D / ‖z‖)^(2*r) * (4 / ‖z‖) := by
  have hD := h.positive
  rw [two_mul,pow_add,mul_assoc]
  apply entryDiff_decay h hz hq (by positivity) y _ r x (fun _ hi => Or.inl hi)
  intro i _
  have hs : (entryDiff ω r x y z q).IsSymm :=
    (green_symm (adjacency_symm ω) z).sub (ext_symm ω r z x y q)
  rw [hs.apply]
  apply entryDiff_decay h hz hq (by positivity) i _ r y (fun _ hi => Or.inr hi)
  intro j _
  rw [entryDiff, Matrix.sub_apply]
  apply (norm_sub_le _ _).trans
  rw [adjacency, green_eq_kernel (Initial.high_lift ω h)]
  exact (add_le_add (kernel_bound (Initial.high_lift ω h) j i)
    (extension_entry h hq j i)).trans_eq (by ring)

/-- C.walk proved for the actual finite weighted matrix, also valid
for nonphysical weights of modulus at most one. -/
theorem finite_walk (h : High H z D) (hz : 0 < z.im)
    (hq : ∀ i j, ‖q i j‖ ≤ 1) (hr : 1 ≤ r) (x y : Site V N) :
    ‖green (adjacency ω) z x y - localEntry ω r x y z q‖ ≤
      16 * D^2 * (1/4:ℝ)^r / ‖z‖^3 := by
  apply (entryDiff_bound (ω := ω) (r := r) h hz hq x y).trans
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  rw [Nat.mul_succ,pow_add]
  have hh := pow_le_pow_left₀ (div_pos h.positive h.zpos).le h.ratio (2*s)
  apply (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hh (sq_nonneg _)) (by positivity)).trans
  rw [pow_mul, show (1/2:ℝ)^2 = 1/4 by norm_num, pow_succ (1/4:ℝ)]
  exact le_of_eq (by ring)

/-- The neighbour sum on the induced graph, written once per slot of
the base. This uses the fact that the lift is locally bijective. -/
theorem induced_sum (ω : Lift H N) (S : Set (Site V N)) (u : S)
    (f : Site V N → ℂ) :
    ∑ w ∈ ((liftGraph ω).induce S).neighborFinset u, f w.val =
      ∑ j ∈ H.neighborFinset u.val.1,
        if (j,edgePerm ω u.val.1 j u.val.2) ∈ S then
          f (j,edgePerm ω u.val.1 j u.val.2) else 0 := by
  rw [← sum_filter]
  apply sum_bij (fun w _ => w.val.1)
  · intro w hw
    have h : (liftGraph ω).Adj u.val w.val :=
      (mem_neighborFinset ((liftGraph ω).induce S) u w).mp hw
    refine mem_filter.mpr ⟨(mem_neighborFinset _ _ _).mpr h.1, ?_⟩
    rw [h.2]
    exact w.property
  · intro w hw a ha he
    have hw' : (liftGraph ω).Adj u.val w.val := (mem_neighborFinset ((liftGraph ω).induce S) u w).mp hw
    have ha' : (liftGraph ω).Adj u.val a.val := (mem_neighborFinset ((liftGraph ω).induce S) u a).mp ha
    apply Subtype.ext
    exact Prod.ext he (by rw [← hw'.2, ← ha'.2, he])
  · intro j hj
    obtain ⟨hh,hi⟩ := mem_filter.mp hj
    exact ⟨⟨_,hi⟩, (mem_neighborFinset _ _ _).mpr
      (show (liftGraph ω).Adj u.val _ from ⟨(mem_neighborFinset _ _ _).mp hh,rfl⟩),rfl⟩
  · intro w hw
    have h : (liftGraph ω).Adj u.val w.val := (mem_neighborFinset ((liftGraph ω).induce S) u w).mp hw
    rw [h.2]


theorem tree_column (hz : 0 < z.im) (u : patch ω r x y) :
    ColumnLaw ((liftGraph ω).induce (patch ω r x y))
      (fun a b => m.edge z a.val.1 b.val.1) (fun a => m.vertex z a.val.1)
      (fun a => (ext ω r x y z (m.edge z))⁻¹ a.val u.val) u := by
  let A := ext ω r x y z (m.edge z)
  let v := A⁻¹ *ᵥ Pi.single u.val 1
  have hu : IsUnit A := physical_unit ω r m z hz x y
  have hv : A *ᵥ v = Pi.single u.val 1 := by
    unfold v
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hu),
      Matrix.one_mulVec]
  have hv' (i) : A⁻¹ i u.val = v i := by
    unfold v
    rw [Matrix.mulVec_single_one, Matrix.transpose_apply]
  intro i _
  change (∑ j ∈ ((liftGraph ω).induce (patch ω r x y)).neighborFinset i,
    (A⁻¹ j.val u.val + m.edge z i.val.1 j.val.1 * A⁻¹ i.val u.val)) +
    (1 / m.vertex z i.val.1) * A⁻¹ i.val u.val = _
  simp only [hv']
  have hrow := extension_row ω r x y z (m.edge z) v i.val
  rw [if_pos i.property] at hrow
  change (A *ᵥ v) i.val + _ = _ at hrow
  simp only [hv, Pi.single_apply, Subtype.val_inj] at hrow
  have hd : ∑ j ∈ H.neighborFinset i.val.1, m.edge z i.val.1 j =
      ∑ j, m.edge z i.val.1 j := by
    rw [neighborFinset_eq_filter, Finset.sum_filter]
    apply sum_congr rfl
    intro j _
    by_cases h : H.Adj i.val.1 j <;> simp [h, m.off z i.val.1 j]
  have he := induced_sum ω (patch ω r x y) i
    (fun a => v a + m.edge z i.val.1 a.1 * v i.val)
  rw [he]
  have hsum :
      (∑ j ∈ H.neighborFinset i.val.1,
        if (j,edgePerm ω i.val.1 j i.val.2) ∈ patch ω r x y then
          v (j,edgePerm ω i.val.1 j i.val.2) + m.edge z i.val.1 j * v i.val else 0) =
      (if i = u then (1:ℂ) else 0) + z * v i.val +
        (∑ j, m.edge z i.val.1 j) * v i.val := by
    rw [hrow, ← hd, sum_mul, ← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    split <;> ring
  rw [hsum]
  have hm := m.vdyson z hz i.val.1
  rw [neg_div] at hm
  linear_combination -v i.val * hm

theorem tree_local (hz : 0 < z.im)
    (ht : ((liftGraph ω).induce (patch ω r x y)).IsAcyclic)
    (hxy : x = y ∨ (liftGraph ω).Adj x y) :
    localGreen ω r x y m z =
      if x = y then m.vertex z x.1 else -m.vertex z x.1 * m.edge z x.1 y.1 := by
  let u : patch ω r x y := ⟨x,left_mem_pairBall ..⟩
  let v : patch ω r x y := ⟨y,right_mem_pairBall ..⟩
  let G := (liftGraph ω).induce (patch ω r x y)
  have ha (a b : patch ω r x y) (h : G.Adj a b) : H.Adj a.val.1 b.val.1 :=
    (show (liftGraph ω).Adj a.val b.val from h).1
  have hc := column_path ht
    (a := fun a b => m.edge z a.val.1 b.val.1) (m := fun a => m.vertex z a.val.1)
    (fun a b h => norm_pos_iff.mp ((m.epos _ hz _ _ (ha a b h)).trans_le (Complex.im_le_norm _)))
    (fun a b h => dyson_head_identity (m := m.vertex z) (mE := m.edge z)
      (i := a.val.1) (j := b.val.1) (m.vdyson z hz b.val.1)
      (m.edyson z hz _ _ (ha a b h)))
    (fun a => norm_pos_iff.mp ((m.vpos _ hz _).trans_le (Complex.im_le_norm _)))
    (tree_column (m := m) hz u) (i := v)
  rw [localGreen, localEntry, (ext_symm ω r z x y (m.edge z)).apply]
  rcases hxy with h | h
  · rw [if_pos h]
    have he : v = u := Subtype.ext h.symm
    rw [he] at hc
    simpa [walkFactor, u, h] using hc .nil (by simp)
  · rw [if_neg h.ne]
    have he : G.Adj v u := h.symm
    have hx := hc (.cons he .nil) (by simp [he.ne])
    simpa [walkFactor, u, v] using hx

/-- The full and local equations use exactly the same neighbour list. -/
theorem parallel_rows (h : High H z D) (hz : 0 < z.im)
    (hq : ∀ i j, ‖q i j‖ ≤ 1) {i : Site V N} (hi : i ∈ patch ω r x y) (j : Site V N) :
    let F := green (adjacency ω) z
    let P := (ext ω r x y z q)⁻¹
    let u := fun a => (a, edgePerm ω i.1 a i.2)
    ((if i = j then (1:ℂ) else 0) + z * F i j =
       ∑ a ∈ H.neighborFinset i.1, F (u a) j) ∧
    ((if i = j then (1:ℂ) else 0) + z * P i j =
       ∑ a ∈ H.neighborFinset i.1, if u a ∈ patch ω r x y then P (u a) j
       else -q i.1 a * P i j) := by
  constructor
  · obtain ⟨i,a⟩ := i
    have he := mul_green (adjacency_hermitian ω) hz
    rw [Matrix.sub_mul, scalar_eq_smul_one, Matrix.smul_mul, Matrix.one_mul] at he
    have hf := congrArg (fun M => M (i,a) j) he
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply,
      adjacency_mul_apply] at hf
    rw [neighborFinset_eq_filter,sum_filter]
    exact (sub_eq_iff_eq_add.mp hf).symm
  · let A := ext ω r x y z q
    have hu : IsUnit A := extension_unit h hq
    have he := extension_row ω r x y z q (A⁻¹ *ᵥ Pi.single j 1) i
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det _).mp hu),
      Matrix.one_mulVec,Pi.single_apply,if_pos hi] at he
    simp only [Matrix.mulVec_single_one, Matrix.transpose_apply] at he
    exact he

omit [LinearOrder V] in
theorem row_bound (h : High H z D) {C : ℝ} (hc : 0 ≤ C) (f : V → ℂ) (i : V)
    (hf : ∀ a, ‖f a‖ ≤ C) : ‖∑ a ∈ H.neighborFinset i, f a‖ ≤ D * C := by
  apply (norm_sum_le _ _).trans
  apply (sum_le_sum (fun a _ => hf a)).trans
  rw [sum_const, nsmul_eq_mul, card_neighborFinset_eq_degree]
  exact mul_le_mul_of_nonneg_right (h.degree i) hc

theorem first_step (h : High H z D) (hz : 0 < z.im) (hq : ∀ i j, ‖q i j‖ ≤ 1)
    {i : Site V N} (hi : i ∈ patch ω r x y) (j : Site V N) :
    ‖entryDiff ω r x y z q i j‖ ≤ 4 * D / ‖z‖^2 := by
  have he := parallel_rows h hz hq hi j
  dsimp only at he
  have hz₀ := h.zpos
  apply le_of_mul_le_mul_left _ hz₀
  rw [← norm_mul, entryDiff, Matrix.sub_apply, mul_sub,
    ← add_sub_add_left_eq_sub _ _ (if i = j then (1:ℂ) else 0), he.1, he.2,
    ← sum_sub_distrib]
  apply (row_bound h (by positivity : 0 ≤ 4 / ‖z‖) _ _ ?_).trans
  · exact le_of_eq (by field_simp; ring)
  intro a
  apply (norm_sub_le _ _).trans
  rw [adjacency, green_eq_kernel (Initial.high_lift ω h)]
  apply le_trans _ (show 2 / ‖z‖ + 2 / ‖z‖ ≤ 4 / ‖z‖ from le_of_eq (by ring))
  apply add_le_add (kernel_bound (Initial.high_lift ω h) _ _)
  split
  · exact extension_entry h hq _ _
  · rw [norm_mul, norm_neg]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hq _ _)).trans (extension_entry h hq _ _)

/-- On an exceptional centre the zero-step and one-step terms still cancel.
The only missing terms at the next step carry a physical cavity weight. -/
theorem second_step (h : High H z D) (hz : 0 < z.im) (hD : 3 ≤ D)
    (hq : ∀ i j, ‖q i j‖ ≤ 1) (hq' : ∀ i j, ‖q i j‖ ≤ 2 / ‖z‖)
    {i j : Site V N} (hi : i ∈ patch ω r x y) (hj : j ∈ patch ω r x y) :
    ‖entryDiff ω r x y z q i j‖ ≤ 4 * D^2 / ‖z‖^3 := by
  have he := parallel_rows h hz hq hi j
  dsimp only at he
  have hz₀ := h.zpos
  have hD₀ := h.positive
  apply le_of_mul_le_mul_left _ hz₀
  rw [← norm_mul, entryDiff, Matrix.sub_apply, mul_sub,
    ← add_sub_add_left_eq_sub _ _ (if i = j then (1:ℂ) else 0), he.1, he.2,
    ← sum_sub_distrib]
  apply (row_bound h (by positivity : 0 ≤ 4 * D / ‖z‖^2) _ _ ?_).trans
  · exact le_of_eq (by field_simp; ring)
  intro a
  split
  · next hu => exact first_step h hz hq hu j
  · next hu =>
    let u := (a, edgePerm ω i.1 a i.2)
    have hne : u ≠ j := fun he => hu (show u ∈ patch ω r x y by rw [he]; exact hj)
    have hf := mul_green (adjacency_hermitian ω) hz
    rw [Matrix.sub_mul, scalar_eq_smul_one, Matrix.smul_mul, Matrix.one_mul] at hf
    have hg := congrArg (fun M => M u j) hf
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply,
      if_neg hne] at hg
    rw [show u = (a, edgePerm ω i.1 a i.2) from rfl, adjacency_mul_apply, ← sum_filter,
        ← neighborFinset_eq_filter] at hg
    have hh : ‖green (adjacency ω) z u j‖ ≤ 2 * D / ‖z‖^2 := by
      apply le_of_mul_le_mul_left _ hz₀
      rw [← norm_mul, ← sub_eq_zero.mp hg]
      apply (row_bound h (by positivity : 0 ≤ 2 / ‖z‖) _ _ ?_).trans
      · exact le_of_eq (by field_simp; ring)
      intro b
      rw [adjacency, green_eq_kernel (Initial.high_lift ω h)]
      exact kernel_bound (Initial.high_lift ω h) _ _
    apply (norm_sub_le _ _).trans
    rw [norm_mul, norm_neg]
    apply (add_le_add hh (mul_le_mul (hq' i.1 a)
      (extension_entry h hq i j) (norm_nonneg _) (by positivity))).trans
    rw [div_mul_div_comm, ← sq ‖z‖, ← add_div]
    exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)

theorem finite_walk_sharp (h : High H z D) (hz : 0 < z.im) (hD : 3 ≤ D)
    (hq : ∀ i j, ‖q i j‖ ≤ 1) (hq' : ∀ i j, ‖q i j‖ ≤ 2 / ‖z‖) (x y : Site V N) :
    ‖green (adjacency ω) z x y - localEntry ω r x y z q‖ ≤
      4 * D^2 * (1/4:ℝ)^r / ‖z‖^3 := by
  have ht : ‖entryDiff ω r x y z q x y‖ ≤
      (D / ‖z‖)^r * ((D / ‖z‖)^r * (4 * D^2 / ‖z‖^3)) := by
    have hD₀ := h.positive
    apply entryDiff_decay h hz hq (by positivity) y _ r x (fun _ hi => Or.inl hi)
    intro i hi
    have hs : (entryDiff ω r x y z q).IsSymm :=
      (green_symm (adjacency_symm ω) z).sub (ext_symm ω r z x y q)
    rw [hs.apply]
    apply entryDiff_decay h hz hq (by positivity) i _ r y (fun _ hi => Or.inr hi)
    exact fun j hj => second_step h hz hD hq hq' hj hi
  apply ht.trans
  rw [← mul_assoc, ← pow_add, ← two_mul]
  apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀
    (div_pos h.positive h.zpos).le h.ratio _) (by positivity)).trans
  rw [pow_mul, show (1/2:ℝ)^2 = 1/4 by norm_num]
  exact le_of_eq (by ring)

theorem patch_zero_tree (ω : Lift H N) (x y : Site V N) :
    ((liftGraph ω).induce (patch ω 0 x y)).IsAcyclic := by
  have he : ∀ i : patch ω 0 x y, i.val = x ∨ i.val = y := by
    rintro ⟨a,ha | ha⟩
    · obtain ⟨p,hp⟩ := mem_ball_iff_walk.mp ha
      exact Or.inl (Walk.eq_of_length_eq_zero (le_antisymm hp (Nat.zero_le _))).symm
    · obtain ⟨p,hp⟩ := mem_ball_iff_walk.mp ha
      exact Or.inr (Walk.eq_of_length_eq_zero (le_antisymm hp (Nat.zero_le _))).symm
  let f : patch ω 0 x y → Bool := fun i => decide (i.val = x)
  have hi : Function.Injective f := by
    intro a b h
    apply Subtype.ext
    rcases he a with ha | ha <;> rcases he b with hb | hb <;>
      simp_all only [f,ha,hb,decide_eq_true_eq,decide_true,true_eq_decide_iff]
  have hc := Fintype.card_le_of_injective f hi
  rw [Fintype.card_bool] at hc
  intro u p hp
  have hh := hp.three_le_length
  cases p with
  | nil => simp at hh
  | cons h p =>
    have hl := ((Walk.cons_isCycle_iff _ _).mp hp).1.length_lt
    rw [Walk.length_cons] at hh
    omega

omit [Fintype V] in
theorem patch_good_tree (hr : r+1 ≤ R) (hxy : x = y ∨ (liftGraph ω).Adj x y)
    (hg : ((liftGraph ω).induce (ball (liftGraph ω) x R)).IsAcyclic) :
    ((liftGraph ω).induce (patch ω r x y)).IsAcyclic := by
  let f : ((liftGraph ω).induce (patch ω r x y)) →g
      ((liftGraph ω).induce (ball (liftGraph ω) x R)) :=
    ⟨fun a => ⟨a.val,pair_subset hxy hr a.property⟩, fun {_ _} h => h⟩
  have hi : Function.Injective f :=
    fun _ _ h => Subtype.ext (congrArg (fun u : ball (liftGraph ω) x R => u.val) h)
  intro u p hp
  exact hg (p.map f) (Walk.IsCycle.map hi hp)

theorem local_test (h : High H z D) (hz : 0 < z.im) (hD : 3 ≤ D)
    (hm : ∀ i j, ‖m.edge z i j‖ ≤ 2 / ‖z‖)
    (ht : ((liftGraph ω).induce (patch ω r x y)).IsAcyclic)
    (hxy : x = y ∨ (liftGraph ω).Adj x y) :
    ‖green (adjacency ω) z x y -
      (if x = y then m.vertex z x.1 else -m.vertex z x.1 * m.edge z x.1 y.1)‖ ≤
      baseError D z * (1/4 : ℝ)^r := by
  have hq (i j) : ‖m.edge z i j‖ ≤ 1 :=
    (hm i j).trans ((div_le_iff₀ h.zpos).mpr (by linarith [h.large]))
  rw [← tree_local hz ht hxy]
  exact (finite_walk_sharp h hz hD hq hm x y).trans_eq (by unfold baseError; ring)

variable [NeZero N]

/-- A single averaging argument for diagonal and adjacent pairs. -/
theorem local_average (h : High H z D) (hz : 0 < z.im) (hD : 3 ≤ D)
    (hm : ∀ i j, ‖m.edge z i j‖ ≤ 2 / ‖z‖)
    (hω : ω ∈ barOmega H N R c) (hr : r+1 ≤ R)
    (hβ : (1/4 : ℝ)^r ≤ β^r) (hc : (N:ℝ)^c ≤ (N:ℝ)*β^r)
    (i : V) (f : Fin N → Site V N) (a : ℂ)
    (hf : ∀ k, (i,k) = f k ∨ (liftGraph ω).Adj (i,k) (f k))
    (ha : ∀ k, (if (i,k) = f k then m.vertex z i else -m.vertex z i * m.edge z i (f k).1) = a) :
    ‖(∑ k, green (adjacency ω) z (i,k) (f k)) / (N : ℂ) - a‖ ≤
      2 * baseError D z * β^r := by
  have hb : 0 ≤ β^r := (by positivity : (0:ℝ) ≤ (1/4 : ℝ)^r).trans hβ
  apply Initial.average_error _ _ _ baseError_nonneg hb ((Initial.badSheets_le hω i).trans hc)
  · intro k
    have he := local_test h hz hD hm (patch_zero_tree ω (i,k) (f k)) (hf k)
    simpa only [ha k, pow_zero, mul_one] using he
  · intro k hk
    have hg : ((liftGraph ω).induce (ball (liftGraph ω) (i,k) R)).IsAcyclic := by
      simpa [Initial.badSheets] using hk
    have he := local_test h hz hD hm (patch_good_tree hr (hf k) hg) (hf k)
    exact (show _ ≤ baseError D z * (1/4 : ℝ)^r by simpa only [ha k] using he).trans
      (mul_le_mul_of_nonneg_left hβ baseError_nonneg)


/-- C.startQ from the tree test on the actual finite lift. -/
theorem direct_Q (h : High H z D) (hz : 0 < z.im) (hD : 3 ≤ D)
    (hm : ∀ i j, ‖m.edge z i j‖ ≤ 2 / ‖z‖)
    (hω : ω ∈ barOmega H N R c) (hr : r+1 ≤ R)
    (hβ : (1/4 : ℝ)^r ≤ β^r) (hc : (N:ℝ)^c ≤ (N:ℝ)*β^r)
    (i j : V) : ‖Qedge ω z i j - m.edge z i j‖ ≤ edgeError D z β r := by
  have hb : 0 ≤ β^r := (by positivity : (0:ℝ) ≤ (1/4 : ℝ)^r).trans hβ
  by_cases hij : H.Adj i j
  case neg =>
    rw [m.off z i j hij, Qedge_of_nonedge ω z hij, sub_zero, norm_zero]
    unfold edgeError
    positivity
  let B := 2 * baseError D z * β^r
  have hv : ‖Qvertex ω z i - m.vertex z i‖ ≤ B :=
    local_average h hz hD hm hω hr hβ hc i (fun k => (i,k)) _
      (fun _ => Or.inl rfl) (fun _ => if_pos rfl)
  have hp : ‖pairAvg ω z i j + m.vertex z i * m.edge z i j‖ ≤ B := by
    rw [← sub_neg_eq_add, ← neg_mul]
    simp only [pairAvg,hij,if_true]
    exact local_average h hz hD hm hω hr hβ hc i (fun k => (j,edgePerm ω i j k)) _
      (fun k => Or.inr ⟨hij,rfl⟩) (fun _ => if_neg (fun e => hij.ne (congrArg Prod.fst e)))
  have hz' := h.zpos
  have he' : ‖m.edge z i j‖ ≤ 4 :=
    (hm i j).trans ((div_le_iff₀ hz').mpr (by linarith [h.large]))
  have hq := Initial.vertex_lower ω h i
  have hqp : 0 < ‖Qvertex ω z i‖ := (by positivity : 0 < 1 / (2 * ‖z‖)).trans_le hq
  have hratio : Qedge ω z i j - m.edge z i j =
      -((pairAvg ω z i j + m.vertex z i * m.edge z i j) +
        (Qvertex ω z i - m.vertex z i) * m.edge z i j) / Qvertex ω z i := by
    unfold Qedge
    have hn := norm_pos_iff.mp hqp
    field_simp
    ring
  rw [hratio, norm_div, norm_neg]
  have hn := norm_add_le (pairAvg ω z i j + m.vertex z i * m.edge z i j)
    ((Qvertex ω z i - m.vertex z i) * m.edge z i j)
  rw [norm_mul] at hn
  have hb' := (norm_nonneg _).trans hv
  apply (div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) hq).trans
  apply (div_le_div_of_nonneg_right
    (hn.trans (add_le_add hp (mul_le_mul hv he' (norm_nonneg _) hb'))) (by positivity)).trans
  unfold B baseError edgeError
  exact le_of_eq (by field_simp; ring)
/-- The finite initial tests need only a large-modulus bound for the Dyson solution. -/
theorem start_finite {B : Scale.Bands} {ε : ℂ → ℝ} {L : ℝ}
    (hz : 0 < z.im) (hD : 3 ≤ D) (hH : High H z D)
    (hω : ω ∈ barOmega H N R c) (hr : r + 1 ≤ R)
    (hβ : (1/4:ℝ)^r ≤ β^r) (hc : (N:ℝ)^c ≤ (N:ℝ) * β^r)
    (hmagnitude : ∀ i j, ‖m.edge z i j‖ ≤ 2 / ‖z‖)
    (hsize : StartSize (Fintype.card V) D β r z L (ε z)) :
    (tests ω r m B ε).Tight L z := by
  have hz₀ := hH.zpos
  have hz' : 6 ≤ ‖z‖ := by linarith [hH.large]
  have hb : 0 ≤ edgeError D z β r := by
    have hh : 0 ≤ β^r := (by positivity : 0 ≤ (1/4:ℝ)^r).trans hβ
    unfold edgeError
    positivity
  have hsmall (i j) : ‖m.edge z i j‖ ≤ 2/3 :=
    (hmagnitude i j).trans ((div_le_iff₀ hz₀).mpr (by linarith))
  have hm (i j) : ‖m.edge z i j‖ ≤ 1 :=
    (hsmall i j).trans (by norm_num)
  have he := direct_Q hH hz hD hmagnitude hω hr hβ hc
  have hq (i j) : ‖Qedge ω z i j‖ ≤ 1 := by
    have hs : 1 / (‖z‖ + Fintype.card V) ≤ 1/2 :=
      (div_le_iff₀ (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card V)])
    linarith only [norm_sub_norm_le (Qedge ω z i j) (m.edge z i j), he i j,
      hsize.small, hs, hsmall i j]
  have hd := residual_control ω hz (by positivity) hb hsize.small
    (fun _ _ => physical_lower hz hz₀ hm) he
  have ht : 0 ≤ 4 * D^2 * (1/4:ℝ)^r / ‖z‖^3 := by positivity
  refine ⟨⟨hd.1, fun _ _ => extension_unit hH hq⟩, ?_, hd.2.trans hsize.residual, ?_⟩
  · change directed ω m z ≤ Scale.star B z (ε z) / 8
    refine (gap_le hb he).trans ?_
    linarith only [ht, hsize.localBound, Scale.star_lower B z (ε z)]
  · apply le_trans _ hsize.localBound
    apply max₀_le (add_nonneg ht hb)
    rintro ⟨x,y⟩ -
    apply (norm_sub_le_norm_sub_add_norm_sub _ (localGreen ω r x y m z) _).trans
    refine add_le_add (finite_walk_sharp hH hz hD hm hmagnitude x y) ?_
    rw [norm_sub_rev]
    exact extension_change hH (by linarith) hq hm hb he

end RandomLift.Local
end

