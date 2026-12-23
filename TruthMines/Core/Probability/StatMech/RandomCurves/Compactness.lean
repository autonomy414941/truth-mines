module

public import TruthMines.Core.Probability.StatMech.RandomCurves.CurveSpace

/-!
# Compact sets of curves

`HasPartition f ℓ N` says that at most `N` points divide the curve `f` into pieces of diameter at
most `ℓ`. The least such `N` is the tortuosity of `f` at the scale `ℓ`.

* `isCompact_closure_image_mk_iff`: in a proper metric space, a set of curves is relatively compact
  modulo reparametrization if and only if its curves stay in a common bounded set, and for each
  scale `ℓ > 0` the curves have partitions with a common number of points.

Reference: M. Aizenman, A. Burchard, *Hölder regularity and dimension bounds for random curves*,
Duke Math. J. 99 (1999) 419–453, Section 2 and Lemma 4.1.
-/

@[expose] public section

namespace TruthMines.Core.Probability.StatMech

open unitInterval Filter Topology

variable {X : Type*} [MetricSpace X] {f g : C(I, X)} {ℓ ℓ' : ℝ} {N N' : ℕ}

/-- At most `N` points divide the curve into pieces of diameter at most `ℓ`. -/
def HasPartition (f : C(I, X)) (ℓ : ℝ) (N : ℕ) : Prop :=
  ∃ s : Finset I, s.card ≤ N ∧ ∀ u v, u ≤ v → (∀ t ∈ s, t ∉ Set.Ioo u v) → dist (f u) (f v) ≤ ℓ

theorem HasPartition.mono (h : HasPartition f ℓ N) (hℓ : ℓ ≤ ℓ') (hN : N ≤ N') :
    HasPartition f ℓ' N' :=
  let ⟨s, hs, h⟩ := h
  ⟨s, hs.trans hN, fun u v huv hs ↦ (h u v huv hs).trans hℓ⟩

/-- Every curve has a partition at every scale. -/
theorem exists_hasPartition (f : C(I, X)) (hℓ : 0 < ℓ) : ∃ N, HasPartition f ℓ N := by
  classical
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous f.continuous) ℓ hℓ
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
  have hn₀ : (0 : ℝ) < n + 1 := by positivity
  let q (j : Fin (n + 2)) : I := ⟨j / (n + 1), by positivity, by
    rw [div_le_one hn₀]
    exact_mod_cast Nat.le_of_lt_succ j.2⟩
  refine ⟨_, Finset.univ.image q, le_rfl, fun u v huv hs ↦ (h ?_).le⟩
  have hu : 0 ≤ (n + 1 : ℝ) * u := mul_nonneg hn₀.le u.2.1
  have hu' : (n + 1 : ℝ) * u ≤ n + 1 := mul_le_of_le_one_right hn₀.le u.2.2
  -- The first point of the grid after `u` does not lie before `v`.
  have key : (v : ℝ) - u ≤ 1 / (n + 1) := by
    rcases hu'.eq_or_lt with h | h
    · have h₁ : (u : ℝ) = 1 := by
        have := mul_left_cancel₀ hn₀.ne' (h.trans (mul_one _).symm)
        exact this
      have := v.2.2
      have : 0 ≤ 1 / (n + 1 : ℝ) := by positivity
      linarith
    · have hj : ⌊(n + 1 : ℝ) * u⌋₊ + 1 < n + 2 := by
        have : ⌊(n + 1 : ℝ) * u⌋₊ < n + 1 := (Nat.floor_lt hu).2 (by exact_mod_cast h)
        omega
      have h₁ := Nat.lt_floor_add_one ((n + 1 : ℝ) * u)
      have h₂ := Nat.floor_le hu
      by_contra! hv
      refine hs (q ⟨_, hj⟩) (by simp) ⟨?_, ?_⟩
      · change (u : ℝ) < ((⌊(n + 1 : ℝ) * u⌋₊ + 1 : ℕ) : ℝ) / (n + 1)
        rw [lt_div_iff₀ hn₀]
        push_cast
        linarith
      · change ((⌊(n + 1 : ℝ) * u⌋₊ + 1 : ℕ) : ℝ) / (n + 1) < (v : ℝ)
        push_cast
        have h₃ : (⌊(n + 1 : ℝ) * u⌋₊ + 1 : ℝ) / (n + 1) ≤ u + 1 / (n + 1) := by
          rw [add_div]
          gcongr
          rwa [div_le_iff₀' hn₀]
        linarith
  rw [Subtype.dist_eq, Real.dist_eq, abs_sub_comm,
    abs_of_nonneg (sub_nonneg.2 (Subtype.coe_le_coe.2 huv))]
  exact key.trans_lt hn

theorem HasPartition.reparam (h : HasPartition f ℓ N) (φ : I ≃o I) :
    HasPartition (reparam φ f) ℓ N := by
  classical
  obtain ⟨s, hs, h⟩ := h
  refine ⟨s.image φ.symm, Finset.card_image_le.trans hs, fun u v huv hs' ↦
    h _ _ (φ.monotone huv) fun t ht ht' ↦ hs' _ (Finset.mem_image_of_mem _ ht) ?_⟩
  exact ⟨φ.lt_symm_apply.2 ht'.1, φ.symm_apply_lt.2 ht'.2⟩

/-- Curves which are close to each other have the same partitions, up to a change of the scale. -/
theorem HasPartition.of_dist_lt {η : ℝ} (h : HasPartition g ℓ N)
    (hfg : dist (CurveSpace.mk f) (CurveSpace.mk g) < η) : HasPartition f (ℓ + 2 * η) N := by
  obtain ⟨φ, hφ⟩ := CurveSpace.dist_mk_lt_iff.1 hfg
  obtain ⟨s, hs, h⟩ := h.reparam φ
  refine ⟨s, hs, fun u v huv hs' ↦ ?_⟩
  have h₁ := (ContinuousMap.dist_apply_le_dist (f := f) (g := StatMech.reparam φ g) u).trans hφ.le
  have h₂ := (ContinuousMap.dist_apply_le_dist (f := f) (g := StatMech.reparam φ g) v).trans hφ.le
  rw [dist_comm] at h₂
  have := dist_triangle4 (f u) (StatMech.reparam φ g u) (StatMech.reparam φ g v) (f v)
  linarith [h u v huv hs']

/-- Two curves with partitions of the same size whose points are close to each other have a small
distance. -/
theorem dist_mk_le_of_partition {s s' : Finset I} {n : ℕ} (hs : s.card = n + 1)
    (hs' : s'.card = n + 1) (h₀ : 0 ∈ s) (h₁ : 1 ∈ s) (h₀' : 0 ∈ s') (h₁' : 1 ∈ s') {η : ℝ}
    (hf : ∀ u v, u ≤ v → (∀ t ∈ s, t ∉ Set.Ioo u v) → dist (f u) (f v) ≤ ℓ)
    (hg : ∀ u v, u ≤ v → (∀ t ∈ s', t ∉ Set.Ioo u v) → dist (g u) (g v) ≤ ℓ)
    (h : ∀ i, dist (f (s.orderEmbOfFin hs i)) (g (s'.orderEmbOfFin hs' i)) ≤ η) :
    dist (CurveSpace.mk f) (CurveSpace.mk g) ≤ ℓ + η + ℓ := by
  obtain ⟨φ, hφ⟩ := exists_orderIso_of_card_eq hs hs' h₀ h₁ h₀' h₁'
  have hℓ : 0 ≤ ℓ := dist_nonneg.trans (hf 0 0 le_rfl fun t _ ht ↦ lt_irrefl _ (ht.1.trans ht.2))
  have hη : 0 ≤ η := dist_nonneg.trans (h 0)
  refine (CurveSpace.dist_mk_le_reparam f g φ).trans
    ((ContinuousMap.dist_le (by positivity)).2 fun t ↦ ?_)
  -- The last point of the partition up to `t`.
  obtain ⟨a, ha, hmax⟩ := (s.filter (· ≤ t)).exists_max_image id
    ⟨0, Finset.mem_filter.2 ⟨h₀, nonneg'⟩⟩
  rw [Finset.mem_filter] at ha
  obtain ⟨i, rfl⟩ : a ∈ Set.range (s.orderEmbOfFin hs) := by simpa using ha.1
  have h₂ : dist (f (s.orderEmbOfFin hs i)) (f t) ≤ ℓ := hf _ _ ha.2 fun u hu hu' ↦
    not_le.2 hu'.1 (hmax u (Finset.mem_filter.2 ⟨hu, hu'.2.le⟩))
  have h₃ : dist (g (s'.orderEmbOfFin hs' i)) (g (φ t)) ≤ ℓ := by
    rw [← hφ i]
    refine hg _ _ (φ.monotone ha.2) fun u hu hu' ↦ ?_
    obtain ⟨j, rfl⟩ : u ∈ Set.range (s'.orderEmbOfFin hs') := by simpa using hu
    rw [← hφ j] at hu'
    exact not_le.2 (φ.lt_iff_lt.1 hu'.1) (hmax _ (Finset.mem_filter.2
      ⟨Finset.orderEmbOfFin_mem s hs j, (φ.lt_iff_lt.1 hu'.2).le⟩))
  rw [dist_comm] at h₂
  exact (dist_triangle4 _ _ _ _).trans (add_le_add (add_le_add h₂ (h i)) h₃)

/-- Curves in a relatively compact set with partitions of bounded size are totally bounded modulo
reparametrization. -/
theorem totallyBounded_image_mk {S : Set C(I, X)} {Λ : Set X} (hΛ : TotallyBounded Λ)
    (hS : ∀ f ∈ S, ∀ t, f t ∈ Λ) (h : ∀ ℓ > 0, ∃ N, ∀ f ∈ S, HasPartition f ℓ N) :
    TotallyBounded (CurveSpace.mk '' S) := by
  classical
  refine Metric.totallyBounded_of_finite_discretization fun ε hε ↦ ?_
  obtain ⟨N, hN⟩ := h (ε / 5) (by positivity)
  obtain ⟨F, hF, hΛF⟩ := Metric.totallyBounded_iff.1 hΛ (ε / 5) (by positivity)
  have hF' (x : X) (hx : x ∈ Λ) : ∃ y : F, dist x y < ε / 5 := by
    obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.1 (hΛF hx)
    exact ⟨⟨y, hy⟩, hxy⟩
  -- Choose a curve in each class, and a partition which contains the end points.
  have hrep (c : CurveSpace.mk '' S) : ∃ f ∈ S, CurveSpace.mk f = c := c.2
  choose f hfS hfc using hrep
  have hpart (c : CurveSpace.mk '' S) : ∃ s : Finset I, s.card ≤ N + 2 ∧ 0 ∈ s ∧ 1 ∈ s ∧
      ∀ u v, u ≤ v → (∀ t ∈ s, t ∉ Set.Ioo u v) → dist (f c u) (f c v) ≤ ε / 5 := by
    obtain ⟨s, hs, h⟩ := hN _ (hfS c)
    refine ⟨insert 0 (insert 1 s), ?_, by simp, by simp, fun u v huv hs' ↦ h u v huv fun t ht ↦
      hs' t (by simp [ht])⟩
    have h₁ := Finset.card_insert_le 0 (insert 1 s)
    have h₂ := Finset.card_insert_le 1 s
    omega
  choose s hs h₀ h₁ hsf using hpart
  have hcard (c) : (s c).card = (s c).card - 1 + 1 :=
    (Nat.sub_add_cancel (Finset.card_pos.2 ⟨0, h₀ c⟩)).symm
  choose y hy using fun (c) (i : Fin ((s c).card - 1 + 1)) ↦
    hF' _ (hS _ (hfS c) ((s c).orderEmbOfFin (hcard c) i))
  have := hF.fintype
  refine ⟨Σ n : Fin (N + 2), Fin (n + 1) → F, inferInstance, fun c ↦
    ⟨⟨(s c).card - 1, by have := hs c; have := hcard c; omega⟩, y c⟩, fun c c' hcc ↦ ?_⟩
  rw [← hfc c, ← hfc c']
  -- Curves with the same data are close to each other.
  have key : ∀ (n n' : ℕ) (hn : (s c).card = n + 1) (hn' : (s c').card = n' + 1)
      (z : Fin (n + 1) → F) (z' : Fin (n' + 1) → F),
      (∀ i, dist (f c ((s c).orderEmbOfFin hn i)) (z i) < ε / 5) →
      (∀ i, dist (f c' ((s c').orderEmbOfFin hn' i)) (z' i) < ε / 5) →
      n = n' → HEq z z' → dist (CurveSpace.mk (f c)) (CurveSpace.mk (f c')) < ε := by
    rintro n _ hn hn' z z' hz hz' rfl hzz
    obtain rfl := eq_of_heq hzz
    have := dist_mk_le_of_partition hn hn' (h₀ c) (h₁ c) (h₀ c') (h₁ c') (η := 2 * (ε / 5))
      (hsf c) (hsf c') fun i ↦ by
        have h₂ := hz' i
        rw [dist_comm] at h₂
        linarith [hz i, dist_triangle (f c ((s c).orderEmbOfFin hn i)) (z i)
          (f c' ((s c').orderEmbOfFin hn' i))]
    linarith
  rw [Sigma.mk.injEq] at hcc
  exact key _ _ (hcard c) (hcard c') (y c) (y c') (hy c) (hy c') (congrArg Fin.val hcc.1) hcc.2

/-- **Compact sets of curves.** In a proper metric space, a set of curves is relatively compact
modulo reparametrization if and only if the curves stay in a common bounded set, and for each scale
`ℓ` they can be divided into pieces of diameter at most `ℓ` by a common number of points. -/
theorem isCompact_closure_image_mk_iff [ProperSpace X] {S : Set C(I, X)} :
    IsCompact (closure (CurveSpace.mk '' S)) ↔
      (∃ Λ : Set X, Bornology.IsBounded Λ ∧ ∀ f ∈ S, ∀ t, f t ∈ Λ) ∧
        ∀ ℓ > 0, ∃ N, ∀ f ∈ S, HasPartition f ℓ N := by
  constructor
  · intro h
    have hcov {η : ℝ} (hη : 0 < η) : ∃ T : Finset C(I, X), ∀ f ∈ S, ∃ g ∈ T,
        dist (CurveSpace.mk f) (CurveSpace.mk g) < η := by
      classical
      obtain ⟨T, hT, hST⟩ := Metric.totallyBounded_iff.1
        (h.totallyBounded.subset subset_closure) η hη
      refine ⟨hT.toFinset.image (Function.surjInv CurveSpace.surjective_mk), fun f hf ↦ ?_⟩
      obtain ⟨c, hc, hfc⟩ := Set.mem_iUnion₂.1 (hST (Set.mem_image_of_mem _ hf))
      refine ⟨_, Finset.mem_image_of_mem _ (hT.mem_toFinset.2 hc), ?_⟩
      rwa [Function.surjInv_eq CurveSpace.surjective_mk]
    refine ⟨?_, fun ℓ hℓ ↦ ?_⟩
    · obtain ⟨T, hT⟩ := hcov one_pos
      refine ⟨Metric.thickening 1 (⋃ g ∈ T, Set.range g), Bornology.IsBounded.thickening
        ((Bornology.isBounded_biUnion_finset T).2 fun g _ ↦
          (isCompact_range g.continuous).isBounded), fun f hf t ↦ ?_⟩
      obtain ⟨g, hg, hfg⟩ := hT f hf
      obtain ⟨φ, hφ⟩ := CurveSpace.dist_mk_lt_iff.1 hfg
      exact Metric.mem_thickening_iff.2 ⟨g (φ t), Set.mem_biUnion hg ⟨_, rfl⟩,
        (ContinuousMap.dist_apply_le_dist (g := reparam φ g) t).trans_lt hφ⟩
    · obtain ⟨T, hT⟩ := hcov (show 0 < ℓ / 4 by positivity)
      choose N hN using fun g : C(I, X) ↦ exists_hasPartition g (show 0 < ℓ / 2 by positivity)
      refine ⟨T.sup N, fun f hf ↦ ?_⟩
      obtain ⟨g, hg, hfg⟩ := hT f hf
      exact ((hN g).of_dist_lt hfg).mono (by linarith) (Finset.le_sup hg)
  · rintro ⟨⟨Λ, hΛ, hS⟩, h⟩
    exact (totallyBounded_image_mk (hΛ.isCompact_closure.totallyBounded.subset subset_closure) hS
      h).closure.isCompact_of_isClosed isClosed_closure

end TruthMines.Core.Probability.StatMech
