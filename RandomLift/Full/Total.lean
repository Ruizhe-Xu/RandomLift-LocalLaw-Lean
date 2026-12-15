import RandomLift.Full.ForestFrame

/-!
# Square mass of a Green row on a finite forest

Assign each reachable vertex to its predecessor along the unique path
to the root. The outward squared amplitudes times the incoming potentials
form a nonincreasing sequence of layer masses.
-/

noncomputable section
open Finset Matrix SimpleGraph
open scoped Classical

namespace RandomLift.Local.Forest

variable {V : Type*} [LinearOrder V] [Fintype V] {H : SimpleGraph V} [DecidableRel H.Adj]
    {N : ℕ} {ω : Lift H N} {m : Physical H} {z : ℂ}
    {G : SimpleGraph (Site V N)} [DecidableRel G.Adj]
    {A : Matrix (Site V N) (Site V N) ℂ} {i j k : Site V N}
    {c L M C β K : ℝ}

theorem predecessor (f : Forest ω m z G A) (i y : Site V N) :
    ∃ x : Site V N, G.Reachable i y → y ≠ i →
      G.Adj x y ∧ G.Reachable i x ∧ G.dist i y = G.dist i x + 1 ∧
      A⁻¹ i y = A⁻¹ i x * (-m.edge z x.1 y.1) := by
  by_cases h : G.Reachable i y ∧ y ≠ i
  · obtain ⟨p,hp,hlen⟩ := h.1.symm.exists_path_of_dist
    cases p with
    | nil => exact (h.2 rfl).elim
    | @cons y x i hy p =>
      refine ⟨x, fun _ _ => ⟨hy.symm,p.reachable.symm,?_,?_⟩⟩
      · obtain ⟨q,hq⟩ := p.reachable.exists_walk_length_eq_dist
        have hh := G.dist_le (Walk.cons hy q)
        rw [Walk.length_cons, hq] at hh
        have hl := G.dist_le p
        rw [Walk.length_cons] at hlen
        rw [SimpleGraph.dist_comm (u := i) (v := y), SimpleGraph.dist_comm (u := i) (v := x)]
        omega
      · have hp' := (Walk.cons_isPath_iff _ _).mp hp
        rw [f.path _ hp.reverse, f.path _ hp'.1.reverse]
        simp only [Walk.reverse_cons, treeWeight, walkFactor_append, walkFactor]
        ring
  · exact ⟨i,fun h₁ h₂ => (h ⟨h₁,h₂⟩).elim⟩

theorem child_budget (f : Forest ω m z G A) (i x p : Site V N)
    (S : Finset (Site V N)) (hp : x ≠ i → G.Adj p x)
    (hx : ∀ y ∈ S, G.Adj x y) (hne : x ≠ i → ∀ y ∈ S, p ≠ y) :
    ∑ y ∈ S, (m.edge z x.1 y.1).im ≤
      if x = i then (m.vertex z x.1).im / ‖m.vertex z x.1‖^2
      else (m.edge z p.1 x.1).im / ‖m.edge z p.1 x.1‖^2 := by
  let a := fun y : Site V N => y.1
  have ha : Set.InjOn a S := fun y hy v hv he => by
    by_contra h
    exact distinct_type (f.sub (hx y hy)) (f.sub (hx v hv)) h he
  have hpos (v : V) : 0 ≤ (m.edge z x.1 v).im := by
    by_cases hv : H.Adj x.1 v
    · exact (m.epos _ f.upper _ _ hv).le
    · simp [m.off _ _ _ hv]
  have he : ∑ y ∈ S, (m.edge z x.1 y.1).im =
      ∑ v ∈ S.image a, (m.edge z x.1 v).im := by rw [sum_image ha]
  rw [he]
  split
  · have hh := congrArg Complex.im (m.vdyson z f.upper x.1)
    have ht : (m.vertex z x.1).im / ‖m.vertex z x.1‖^2 =
        z.im + ∑ v, (m.edge z x.1 v).im := by
      simpa [Complex.div_im, neg_div, Complex.normSq_eq_norm_sq, Complex.im_sum] using hh
    rw [ht]
    exact (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun v _ _ => hpos v)).trans
      (le_add_of_nonneg_left f.upper.le)
  · next hi =>
    have hh := congrArg Complex.im (m.edyson z f.upper p.1 x.1 (f.edge (hp hi)))
    have ht : (m.edge z p.1 x.1).im / ‖m.edge z p.1 x.1‖^2 =
        z.im + ∑ v ∈ univ.erase p.1, (m.edge z x.1 v).im := by
      simpa [outgoingExcept, Complex.div_im, neg_div, Complex.normSq_eq_norm_sq,
        Complex.im_sum] using hh
    have hs : S.image a ⊆ univ.erase p.1 := by
      intro v hv
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hv
      exact mem_erase.mpr ⟨(distinct_type (f.sub (hp hi).symm) (f.sub (hx y hy))
        (hne hi y hy)).symm, mem_univ _⟩
    rw [ht]
    exact (sum_le_sum_of_subset_of_nonneg hs (fun v _ _ => hpos v)).trans
      (le_add_of_nonneg_left f.upper.le)


/-- A row supported on a component of diameter d has at most d+1
nonempty layers, each of squared norm at most L². -/
theorem total (f : Forest ω m z G A) (h : Constants m z c L M C β K)
    {d : ℕ} (hd : ∀ i j, G.dist i j ≤ d) (i : Site V N) :
    ∑ j, ‖A⁻¹ i j‖^2 ≤ ((d:ℝ)+1)*L^2 := by
  choose P hp using f.predecessor i
  let U := univ.filter (fun j => G.Reachable i j)
  let S := fun n : ℕ => U.filter (fun j => G.dist i j = n)
  let t := fun x : Site V N => if x = i then (m.vertex z x.1).im / ‖m.vertex z x.1‖^2
    else (m.edge z (P x).1 x.1).im / ‖m.edge z (P x).1 x.1‖^2
  let W := fun x : Site V N => ‖A⁻¹ i x‖^2 * t x
  have hS (n) (x) : x ∈ S n ↔ G.Reachable i x ∧ G.dist i x = n := by
    simp [S,U]
  have hzero : S 0 = {i} := by
    ext x
    rw [hS, mem_singleton]
    exact ⟨fun hh => (hh.1.dist_eq_zero_iff.mp hh.2).symm, by
      rintro rfl; exact ⟨Reachable.rfl,SimpleGraph.dist_self⟩⟩
  have hnext (n) (y) (hy : y ∈ S (n+1)) :
      G.Adj (P y) y ∧ P y ∈ S n ∧ y ≠ i ∧
      A⁻¹ i y = A⁻¹ i (P y) * (-m.edge z (P y).1 y.1) := by
    obtain ⟨hr,hl⟩ := (hS _ _).mp hy
    have hn : y ≠ i := by intro he; have := hr.dist_eq_zero_iff.mpr he.symm; omega
    obtain ⟨ha,hb,hd',he⟩ := hp y hr hn
    exact ⟨ha,(hS _ _).mpr ⟨hb,by omega⟩,hn,he⟩
  have hstep (n) : ∑ y ∈ S (n+1), W y ≤ ∑ x ∈ S n, W x := by
    rw [← sum_fiberwise_of_maps_to (t := S n) (g := P)
      (fun y hy => (hnext n y hy).2.1) W]
    apply sum_le_sum
    intro x hx
    let T := (S (n+1)).filter fun y => P y = x
    have ha (y) (hy : y ∈ T) : G.Adj x y := by
      obtain ⟨hy,he⟩ := mem_filter.mp hy
      exact he ▸ (hnext n y hy).1
    obtain ⟨hr,hl⟩ := (hS _ _).mp hx
    have hne (hn : x ≠ i) (y) (hy : y ∈ T) : P x ≠ y := by
      have hy' := ((hS _ _).mp (mem_filter.mp hy).1).2
      have hh := (hp x hr hn).2.2.1
      intro he
      rw [he] at hh
      omega
    have hc : ∑ y ∈ T, (m.edge z x.1 y.1).im ≤ t x :=
      f.child_budget i x (P x) T (fun hn => (hp x hr hn).1) ha hne
    apply le_trans _ (mul_le_mul_of_nonneg_left hc (sq_nonneg ‖A⁻¹ i x‖))
    rw [mul_sum]
    apply le_of_eq
    apply sum_congr rfl
    intro y hy
    have hn : 0 < ‖m.edge z x.1 y.1‖ :=
      (m.epos _ f.upper _ _ (f.edge (ha y hy))).trans_le (Complex.im_le_norm _)
    obtain ⟨hy',he⟩ := mem_filter.mp hy
    obtain ⟨_,_,hne',hxy⟩ := hnext _ y hy'
    unfold W t
    rw [if_neg hne', hxy, he, norm_mul, norm_neg, mul_pow, mul_assoc,
      mul_div_cancel₀ _ (pow_pos hn 2).ne']
  have hw (n) : ∑ y ∈ S n, W y ≤ c*L^2 := by
    induction n with
    | zero =>
      have hn : 0 < ‖m.vertex z i.1‖ :=
        (m.vpos _ f.upper _).trans_le (Complex.im_le_norm _)
      rw [hzero, sum_singleton]
      unfold W t
      rw [if_pos rfl, f.diag, mul_div_cancel₀ _ (pow_pos hn 2).ne']
      exact h.upper _
    | succ n ih => exact (hstep n).trans ih
  have hrow (n) : ∑ y ∈ S n, ‖A⁻¹ i y‖^2 ≤ L^2 := by
    cases n with
    | zero =>
      rw [hzero, sum_singleton, f.diag]
      exact pow_le_pow_left₀ (norm_nonneg _) (h.vertex _) _
    | succ n =>
      apply le_of_mul_le_mul_left _ h.cpos
      apply le_trans _ (hw (n+1))
      rw [mul_sum]
      refine sum_le_sum ?_
      intro y hy
      obtain ⟨ha,_,hn,_⟩ := hnext n y hy
      unfold W t
      rw [if_neg hn, mul_comm c]
      exact mul_le_mul_of_nonneg_left (h.potential _ _ (f.edge ha)) (sq_nonneg _)
  have hout : ∑ j, ‖A⁻¹ i j‖^2 = ∑ j ∈ U, ‖A⁻¹ i j‖^2 := by
    symm
    apply sum_subset (subset_univ _)
    intro x _ hx
    have hn : ¬ G.Reachable i x := fun hr => hx (mem_filter.mpr ⟨mem_univ _,hr⟩)
    have he := le_antisymm (le_of_not_gt fun h => hn (f.reachable h)) (norm_nonneg _)
    rw [he, zero_pow (by decide : 2 ≠ 0)]
  rw [hout, ← sum_fiberwise_of_maps_to (t := range (d+1)) (g := G.dist i) (s := U)
    (fun y _ => mem_range.mpr (Nat.lt_succ_of_le (hd i y))) (fun y => ‖A⁻¹ i y‖^2)]
  exact (sum_le_sum (fun n _ => hrow n)).trans_eq
    (by rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one])

end RandomLift.Local.Forest
