module

public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Combinatorics.Pigeonhole
public import Mathlib.MeasureTheory.Measure.Tight
public import TruthMines.Core.NumberTheory.Transcendence.Packing
public import TruthMines.Core.Probability.StatMech.RandomCurves.Compactness

/-!
# Tightness of random curves

`Crosses f x r R k` says that `k` separate segments of the curve `f` cross the annulus with the
radii `r < R` about `x`.

* `isTightMeasureSet_curve_iff`: the laws of a family of random curves modulo reparametrization are
  tight if and only if the curves stay in a bounded set, and for each scale the numbers of points of
  their partitions are bounded, up to small probabilities which are uniform in the family;
* `isTightMeasureSet_of_crosses_away`, `isTightMeasureSet_of_crosses`: the **theorem of Aizenman and
  Burchard**. If for some `k` the probability of `k` crossings of an annulus is at most
  `K (r / R) ^ s` with an exponent `s` larger than the dimension, then the laws are tight. The first
  version needs no bound for the annuli near finitely many exceptional points.

Reference: M. Aizenman, A. Burchard, *Hölder regularity and dimension bounds for random curves*,
Duke Math. J. 99 (1999) 419–453, Theorem 1.2 and Section 4. The hypothesis for a single `k`
is the one in Remark iii after Theorem 1.1. The remark states Hölder continuity with some exponent;
tightness follows from it by their Section 4.
-/

@[expose] public section

namespace TruthMines.Core.Probability.StatMech

open unitInterval Filter Topology MeasureTheory
open scoped ENNReal

variable {X : Type*} [MetricSpace X] {f : C(I, X)} {x : X} {r R ℓ ρ : ℝ} {k : ℕ}

/-! ## Tightness and partitions -/

section

variable [ProperSpace X] {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
  {P : ∀ i, Measure (Ω i)} {f : ∀ i, Ω i → C(I, X)}

/-- **Tight families of random curves.** The laws of random curves modulo reparametrization are
tight if and only if, up to small probabilities which are uniform in the family, the curves stay in
a common bounded set, and for each scale `ℓ` they are divided into pieces of diameter at most `ℓ` by
a common number of points. -/
theorem isTightMeasureSet_curve_iff (hf : ∀ i, AEMeasurable (fun ω ↦ CurveSpace.mk (f i ω)) (P i)) :
    IsTightMeasureSet (Set.range fun i ↦ (P i).map fun ω ↦ CurveSpace.mk (f i ω)) ↔
      (∀ ε : ℝ≥0∞, 0 < ε → ∃ Λ : Set X, Bornology.IsBounded Λ ∧
        ∀ i, P i {ω | ¬ ∀ t, f i ω t ∈ Λ} ≤ ε) ∧
      ∀ ℓ > 0, ∀ ε : ℝ≥0∞, 0 < ε → ∃ N, ∀ i, P i {ω | ¬ HasPartition (f i ω) ℓ N} ≤ ε := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  constructor
  · intro h
    have key (ε : ℝ≥0∞) (hε : 0 < ε) : ∃ S : Set C(I, X),
        IsCompact (closure (CurveSpace.mk '' S)) ∧ ∀ i, P i {ω | f i ω ∉ S} ≤ ε := by
      obtain ⟨K, hK, h⟩ := h ε hε
      refine ⟨CurveSpace.mk ⁻¹' K, ?_, fun i ↦ ?_⟩
      · rwa [Set.image_preimage_eq _ CurveSpace.surjective_mk, hK.isClosed.closure_eq]
      · have := h _ ⟨i, rfl⟩
        rwa [Measure.map_apply_of_aemeasurable (hf i) hK.isClosed.measurableSet.compl] at this
    refine ⟨fun ε hε ↦ ?_, fun ℓ hℓ ε hε ↦ ?_⟩ <;> obtain ⟨S, hS, h⟩ := key ε hε <;>
      obtain ⟨⟨Λ, hΛ, h₁⟩, h₂⟩ := isCompact_closure_image_mk_iff.1 hS
    · refine ⟨Λ, hΛ, fun i ↦ (measure_mono fun ω hω ↦ ?_).trans (h i)⟩
      exact fun hω' ↦ hω (h₁ _ hω')
    · obtain ⟨N, hN⟩ := h₂ ℓ hℓ
      refine ⟨N, fun i ↦ (measure_mono fun ω hω ↦ ?_).trans (h i)⟩
      exact fun hω' ↦ hω (hN _ hω')
  · rintro ⟨h₁, h₂⟩ ε hε
    obtain ⟨Λ, hΛ, h₁⟩ := h₁ (ε / 2) (ENNReal.half_pos hε.ne')
    obtain ⟨u, hu, hu'⟩ := ENNReal.exists_pos_sum_of_countable (ENNReal.half_pos hε.ne').ne' ℕ
    choose N hN using fun n : ℕ ↦ h₂ (1 / (n + 1)) (by positivity) (u n) (by exact_mod_cast hu n)
    let S : Set C(I, X) := {g | (∀ t, g t ∈ Λ) ∧ ∀ n : ℕ, HasPartition g (1 / (n + 1)) (N n)}
    refine ⟨closure (CurveSpace.mk '' S), isCompact_closure_image_mk_iff.2
      ⟨⟨Λ, hΛ, fun g hg ↦ hg.1⟩, fun ℓ hℓ ↦ ?_⟩, ?_⟩
    · obtain ⟨n, hn⟩ := exists_nat_one_div_lt hℓ
      exact ⟨N n, fun g hg ↦ (hg.2 n).mono hn.le le_rfl⟩
    · rintro _ ⟨i, rfl⟩
      rw [Measure.map_apply_of_aemeasurable (hf i) isClosed_closure.measurableSet.compl]
      calc P i ((fun ω ↦ CurveSpace.mk (f i ω)) ⁻¹' (closure (CurveSpace.mk '' S))ᶜ)
          ≤ P i ({ω | ¬ ∀ t, f i ω t ∈ Λ} ∪
              ⋃ n : ℕ, {ω | ¬ HasPartition (f i ω) (1 / (n + 1)) (N n)}) := by
            refine measure_mono fun ω hω ↦ ?_
            by_contra! h
            simp only [Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq, not_or, not_exists,
              not_not] at h
            exact hω (subset_closure (Set.mem_image_of_mem _ h))
        _ ≤ ε / 2 + ∑' n, (u n : ℝ≥0∞) := (measure_union_le _ _).trans <|
            add_le_add (h₁ i) ((measure_iUnion_le _).trans (ENNReal.tsum_le_tsum fun n ↦ hN n i))
        _ ≤ ε := (add_le_add le_rfl hu'.le).trans_eq (ENNReal.add_halves ε)

end

/-! ## Crossings of annuli -/

/-- There are `k` separate segments of the curve which cross the annulus with the radii `r` and `R`
about `x`. -/
def Crosses (f : C(I, X)) (x : X) (r R : ℝ) (k : ℕ) : Prop :=
  ∃ s t : Fin k → I, (∀ i, s i ≤ t i) ∧ (∀ i j, i < j → t i ≤ s j) ∧
    ∀ i, dist (f (s i)) x ≤ r ∧ R ≤ dist (f (t i)) x ∨ dist (f (t i)) x ≤ r ∧ R ≤ dist (f (s i)) x

/-- A curve has a partition with at most `n` points, or it makes `n` steps of a given size. -/
theorem hasPartition_or_exists_steps (f : C(I, X)) (hℓ : 0 ≤ ℓ) (n : ℕ) :
    HasPartition f (2 * ℓ) n ∨
      ∃ τ : ℕ → I, Monotone τ ∧ ∀ i < n, ℓ ≤ dist (f (τ i)) (f (τ (i + 1))) := by
  classical
  -- The partition is constructed up to the time `τ n`.
  suffices h : HasPartition f (2 * ℓ) n ∨ ∃ τ : ℕ → I, Monotone τ ∧
      (∀ i < n, ℓ ≤ dist (f (τ i)) (f (τ (i + 1)))) ∧ ∃ s : Finset I, s.card ≤ n ∧
        ∀ u v, u ≤ v → v ≤ τ n → (∀ t ∈ s, t ∉ Set.Ioo u v) → dist (f u) (f v) ≤ 2 * ℓ from
    h.imp_right fun ⟨τ, hτ, h, _⟩ ↦ ⟨τ, hτ, h⟩
  induction n with
  | zero =>
    refine .inr ⟨fun _ ↦ 0, monotone_const, by simp, ∅, le_rfl, fun u v huv hv _ ↦ ?_⟩
    obtain rfl := le_antisymm hv nonneg'
    obtain rfl := le_antisymm huv nonneg'
    simpa using hℓ
  | succ n ih =>
    rcases ih with ih | ⟨τ, hτ, hstep, s, hs, hs'⟩
    · exact .inl (ih.mono le_rfl n.le_succ)
    have hball {u v : I} (hu : dist (f (τ n)) (f u) ≤ ℓ) (hv : dist (f (τ n)) (f v) ≤ ℓ) :
        dist (f u) (f v) ≤ 2 * ℓ := by
      linarith [dist_triangle_left (f u) (f v) (f (τ n))]
    have hcard : (insert (τ n) s).card ≤ n + 1 := (Finset.card_insert_le _ _).trans (by omega)
    set T : Set I := {t | τ n ≤ t ∧ ℓ ≤ dist (f (τ n)) (f t)} with hT
    rcases T.eq_empty_or_nonempty with hT₀ | hT₀
    · -- The curve does not leave the ball any more.
      refine .inl ⟨insert (τ n) s, hcard, fun u v huv h ↦ ?_⟩
      have hT' (t : I) (ht : τ n ≤ t) : dist (f (τ n)) (f t) ≤ ℓ := by
        by_contra! h
        exact hT₀.le (show t ∈ T from ⟨ht, h.le⟩)
      rcases le_total v (τ n) with hv | hv
      · exact hs' u v huv hv fun t ht ↦ h t (Finset.mem_insert_of_mem ht)
      rcases le_or_gt (τ n) u with hu | hu
      · exact hball (hT' u hu) (hT' v hv)
      rcases hv.eq_or_lt with rfl | hv
      · exact hs' u _ huv le_rfl fun t ht ↦ h t (Finset.mem_insert_of_mem ht)
      · exact absurd ⟨hu, hv⟩ (h _ (Finset.mem_insert_self _ _))
    · -- The next step ends when the curve leaves the ball.
      have hTc : IsCompact T := (isClosed_Ici.inter (isClosed_le (f := fun _ ↦ ℓ)
        (g := fun t ↦ dist (f (τ n)) (f t)) continuous_const (by fun_prop))).isCompact
      obtain ⟨a, ha, hmin⟩ := hTc.exists_isLeast hT₀
      have hb (t : I) (ht : τ n ≤ t) (hta : t < a) : dist (f (τ n)) (f t) ≤ ℓ := by
        by_contra! h
        exact not_le.2 hta (hmin ⟨ht, h.le⟩)
      have hba : dist (f (τ n)) (f a) ≤ ℓ := by
        rcases ha.1.eq_or_lt with h | h
        · rw [h, dist_self]
          exact hℓ
        have hcl : a ∈ closure (Set.Ico (τ n) a) := by
          rw [closure_Ico h.ne]
          exact ⟨ha.1, le_rfl⟩
        exact closure_minimal (t := {t | dist (f (τ n)) (f t) ≤ ℓ}) (fun t ht ↦ hb t ht.1 ht.2)
          (isClosed_le (by fun_prop) continuous_const) hcl
      have hb' (t : I) (ht : τ n ≤ t) (hta : t ≤ a) : dist (f (τ n)) (f t) ≤ ℓ :=
        hta.eq_or_lt.elim (fun h ↦ h ▸ hba) (hb t ht)
      refine .inr ⟨fun i ↦ if i ≤ n then τ i else a, ?_, fun i hi ↦ ?_, insert (τ n) s, hcard,
        fun u v huv hv h ↦ ?_⟩
      · intro i j hij
        simp only
        split_ifs with hi hj hj
        · exact hτ hij
        · exact (hτ hi).trans ha.1
        · omega
        · exact le_rfl
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
        · simpa [hi.le, Nat.succ_le_of_lt hi] using hstep i hi
        · simpa using ha.2
      · simp only [Nat.not_succ_le_self, ite_false] at hv
        rcases le_total v (τ n) with hv' | hv'
        · exact hs' u v huv hv' fun t ht ↦ h t (Finset.mem_insert_of_mem ht)
        rcases le_or_gt (τ n) u with hu | hu
        · exact hball (hb' u hu (huv.trans hv)) (hb' v hv' hv)
        rcases hv'.eq_or_lt with rfl | hv'
        · exact hs' u _ huv le_rfl fun t ht ↦ h t (Finset.mem_insert_of_mem ht)
        · exact absurd ⟨hu, hv'⟩ (h _ (Finset.mem_insert_self _ _))

/-- A segment of a curve with distant end points contains a point away from a finite set. -/
theorem exists_far_point (f : C(I, X)) {u v : I} (huv : u ≤ v) (hℓ : ℓ ≤ dist (f u) (f v))
    (E : Finset X) (hρ : 2 * ρ * (E.card + 1) < ℓ) :
    ∃ w ∈ Set.Icc u v, ∀ e ∈ E, ρ < dist (f w) e := by
  by_contra! h
  have hm : (0 : ℝ) < E.card + 1 := by positivity
  have hℓ₀ : 0 ≤ ℓ := by
    obtain ⟨e, he, h⟩ := h u ⟨le_rfl, huv⟩
    have := dist_nonneg.trans h
    exact (by positivity : 0 ≤ 2 * ρ * (E.card + 1)).trans hρ.le
  -- Points at which the distance to `f u` takes equidistant values.
  have hval (j : Fin (E.card + 1)) : ∃ w ∈ Set.Icc u v,
      dist (f u) (f w) = j * (ℓ / (E.card + 1)) := by
    refine intermediate_value_Icc huv (f := fun w ↦ dist (f u) (f w)) (by fun_prop) ⟨?_, ?_⟩
    · simpa using (by positivity : 0 ≤ (j : ℝ) * (ℓ / (E.card + 1)))
    · refine le_trans ?_ hℓ
      rw [mul_div_assoc', div_le_iff₀ hm, mul_comm]
      have : (j : ℝ) ≤ E.card + 1 := by exact_mod_cast j.2.le
      gcongr
  choose w hw hw' using hval
  choose e he he' using fun j ↦ h (w j) (hw j)
  obtain ⟨i, -, j, -, hij, hee⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := Finset.univ) (t := E) (by simp) (fun j _ ↦ he j)
  wlog hlt : i < j generalizing i j
  · exact this j i hij.symm hee.symm (lt_of_le_of_ne (not_lt.1 hlt) hij.symm)
  have h₁ : dist (f (w i)) (f (w j)) ≤ 2 * ρ := by
    have := he' j
    rw [← hee] at this
    linarith [he' i, dist_triangle_right (f (w i)) (f (w j)) (e i)]
  have h₂ := dist_triangle (f u) (f (w i)) (f (w j))
  rw [hw', hw'] at h₂
  have h₃ : (i : ℝ) + 1 ≤ j := by exact_mod_cast hlt
  have h₄ : 2 * ρ < ℓ / (E.card + 1) := (lt_div_iff₀ hm).2 hρ
  have h₅ : ((i : ℝ) + 1) * (ℓ / (E.card + 1)) ≤ j * (ℓ / (E.card + 1)) := by
    gcongr
  linarith

theorem Crosses.mono {k' : ℕ} (h : Crosses f x r R k) (hk : k' ≤ k) : Crosses f x r R k' :=
  let ⟨s, t, h₁, h₂, h₃⟩ := h
  ⟨s ∘ Fin.castLE hk, t ∘ Fin.castLE hk, fun _ ↦ h₁ _, fun _ _ hij ↦ h₂ _ _ hij, fun _ ↦ h₃ _⟩

/-- If a curve has no partition with few points, then it crosses many times an annulus about a point
of a given net. The annulus can be chosen away from a finite set. -/
theorem hasPartition_or_exists_crosses (f : C(I, X)) {F : Finset X}
    (hF : ∀ t, ∃ x ∈ F, dist (f t) x ≤ r) (E : Finset X) (hρ₀ : 0 ≤ ρ)
    (hρ : 2 * ρ * (E.card + 1) < ℓ) (hrR : R + r ≤ ℓ / 2) (hk : 0 < k) :
    HasPartition f (2 * ℓ) (F.card * k) ∨
      ∃ x ∈ F, (∀ e ∈ E, ρ - r ≤ dist x e) ∧ Crosses f x r R k := by
  classical
  have hℓ : 0 ≤ ℓ := (by positivity : 0 ≤ 2 * ρ * (E.card + 1)).trans hρ.le
  refine (hasPartition_or_exists_steps f hℓ (F.card * k)).imp_right fun ⟨τ, hτ, hstep⟩ ↦ ?_
  -- Each step crosses an annulus about a point of the net.
  have key (i : Fin (F.card * k)) : ∃ x ∈ F, (∀ e ∈ E, ρ - r ≤ dist x e) ∧
      ∃ a b, τ i ≤ a ∧ a ≤ b ∧ b ≤ τ (i + 1) ∧
        (dist (f a) x ≤ r ∧ R ≤ dist (f b) x ∨ dist (f b) x ≤ r ∧ R ≤ dist (f a) x) := by
    obtain ⟨w, hw, hfar⟩ := exists_far_point f (hτ (Nat.le_succ i)) (hstep i i.2) E hρ
    obtain ⟨x, hx, hwx⟩ := hF w
    refine ⟨x, hx, fun e he ↦ ?_, ?_⟩
    · linarith [hfar e he, dist_triangle (f w) x e]
    · have h := dist_triangle_right (f (τ i)) (f (τ (i + 1))) x
      have h' := hstep i i.2
      rcases le_total (ℓ / 2) (dist (f (τ i)) x) with h₁ | h₁
      · exact ⟨τ i, w, le_rfl, hw.1, hw.2, .inr ⟨hwx, by linarith [dist_nonneg.trans hwx]⟩⟩
      · exact ⟨w, τ (i + 1), hw.1, hw.2, le_rfl, .inl ⟨hwx, by linarith [dist_nonneg.trans hwx]⟩⟩
  choose x hx hxE a b ha hab hb hcross using key
  have hFne : F.Nonempty := (hF 0).imp fun _ h ↦ h.1
  obtain ⟨y, hy, hky⟩ := Finset.exists_le_card_fiber_of_mul_le_card_of_maps_to
    (s := Finset.univ) (t := F) (f := x) (n := k) (fun i _ ↦ hx i) hFne (by simp)
  obtain ⟨T, hT, hTk⟩ := Finset.exists_subset_card_eq hky
  let e := T.orderEmbOfFin hTk
  have he (j : Fin k) : x (e j) = y :=
    (Finset.mem_filter.1 (hT (Finset.orderEmbOfFin_mem T hTk j))).2
  refine ⟨y, hy, he ⟨0, hk⟩ ▸ hxE _, a ∘ e, b ∘ e, fun i ↦ hab _, fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · exact (hb _).trans ((hτ (Nat.succ_le_of_lt (e.strictMono hij))).trans (ha _))
  · have := hcross (e i)
    rwa [he i] at this

/-! ## The theorem of Aizenman and Burchard -/

section

variable [ProperSpace X] {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (P n)] {f : ∀ n, Ω n → C(I, X)}

/-- **Tightness from crossing probabilities.** Consider random curves in a bounded set `Λ` which is
covered by `C r ^ (-d)` balls of radius `r`, for `r ≤ 1`. Suppose that for each `ρ > 0` there are a
number `k` of crossings, a radius `R ≤ ρ` and an exponent `s > d` such that `k` segments of the
`n`-th curve cross the annulus with the radii `r` and `R` about `x` with probability at most
`K r ^ s`, for every `r < R`, every `n` which is large enough, and every `x` at distance at least
`ρ` from a fixed finite set `E`. Then the laws of the curves modulo reparametrization are tight. -/
theorem isTightMeasureSet_of_crosses_away
    (hf : ∀ n, AEMeasurable (fun ω ↦ CurveSpace.mk (f n ω)) (P n))
    {Λ : Set X} (hΛ : Bornology.IsBounded Λ) (hfΛ : ∀ n ω t, f n ω t ∈ Λ) {C d : ℝ}
    (hcov : ∀ r : ℝ, 0 < r → r ≤ 1 → ∃ F : Finset X, (F.card : ℝ) ≤ C * r ^ (-d) ∧
      ∀ y ∈ Λ, ∃ x ∈ F, dist y x ≤ r)
    (E : Finset X)
    (h : ∀ ρ > 0, ∃ (k : ℕ) (K s R : ℝ), 0 ≤ K ∧ d < s ∧ 0 < R ∧ R ≤ ρ ∧ ∀ r, 0 < r → r < R →
      ∀ᶠ n in atTop, ∀ x, (∀ e ∈ E, ρ ≤ dist x e) →
        P n {ω | Crosses (f n ω) x r R k} ≤ ENNReal.ofReal (K * r ^ s)) :
    IsTightMeasureSet (Set.range fun n ↦ (P n).map fun ω ↦ CurveSpace.mk (f n ω)) := by
  refine (isTightMeasureSet_curve_iff hf).2 ⟨fun ε _ ↦ ⟨Λ, hΛ, fun n ↦ by simp [hfΛ]⟩, ?_⟩
  intro ℓ hℓ ε hε
  -- It suffices to consider large `n`, because every single law is tight.
  suffices h : ∃ N, ∀ᶠ n in atTop, P n {ω | ¬ HasPartition (f n ω) ℓ N} ≤ ε by
    obtain ⟨N, hN⟩ := h
    obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 hN
    have hsingle (n : ℕ) : ∃ N, P n {ω | ¬ HasPartition (f n ω) ℓ N} ≤ ε := by
      have : IsProbabilityMeasure ((P n).map fun ω ↦ CurveSpace.mk (f n ω)) :=
        (Measure.isProbabilityMeasure_map_iff (hf n)).2 inferInstance
      have h₁ : IsTightMeasureSet (Set.range fun _ : Unit ↦
          (P n).map fun ω ↦ CurveSpace.mk (f n ω)) := by
        rw [Set.range_const]
        exact isTightMeasureSet_singleton
      obtain ⟨N, hN⟩ := ((isTightMeasureSet_curve_iff fun _ ↦ hf n).1 h₁).2 ℓ hℓ ε hε
      exact ⟨N, hN ()⟩
    choose M hM using hsingle
    refine ⟨max N ((Finset.range n₀).sup M), fun n ↦ ?_⟩
    rcases le_or_gt n₀ n with hn | hn
    · refine (measure_mono fun ω hω ↦ ?_).trans (hn₀ n hn)
      exact fun hω' ↦ hω (hω'.mono le_rfl (le_max_left _ _))
    · refine (measure_mono fun ω hω ↦ ?_).trans (hM n)
      exact fun hω' ↦ hω (hω'.mono le_rfl
        ((Finset.le_sup (Finset.mem_range.2 hn)).trans (le_max_right _ _)))
  -- Choose the size of the exceptional balls, and then the inner radius.
  set ρ : ℝ := ℓ / (8 * (E.card + 1)) with hρdef
  have hm : (1 : ℝ) ≤ E.card + 1 := by linarith [(Nat.cast_nonneg E.card : (0 : ℝ) ≤ E.card)]
  have hρ : 0 < ρ := by positivity
  have hρℓ : ρ * (E.card + 1) = ℓ / 8 := by rw [hρdef]; field_simp
  have hρℓ' : ρ ≤ ℓ / 8 := hρℓ ▸ le_mul_of_one_le_right hρ.le hm
  obtain ⟨k, K, s, R, hK, hs, hR, hRρ, h⟩ := h (ρ / 2) (by positivity)
  obtain ⟨r, ⟨hr₀, hrR, hr₁⟩, hr⟩ : ∃ r : ℝ, (0 < r ∧ r < R ∧ r ≤ 1) ∧
      ENNReal.ofReal (|C| * K * r ^ (s - d)) ≤ ε := by
    have h₁ : Tendsto (fun r : ℝ ↦ ENNReal.ofReal (|C| * K * r ^ (s - d))) (𝓝[>] 0) (𝓝 0) := by
      have : Tendsto (fun r : ℝ ↦ |C| * K * r ^ (s - d)) (𝓝[>] 0) (𝓝 (|C| * K * 0 ^ (s - d))) :=
        ((Real.continuousAt_rpow_const 0 (s - d) (.inr (sub_pos.2 hs).le)).tendsto.const_mul
          _).mono_left nhdsWithin_le_nhds
      rw [Real.zero_rpow (sub_pos.2 hs).ne', mul_zero] at this
      simpa using ENNReal.tendsto_ofReal this
    have h₂ : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r ∧ r < R ∧ r ≤ 1 := by
      filter_upwards [Ioo_mem_nhdsGT (lt_min hR one_pos)] with r hr
      exact ⟨hr.1, hr.2.trans_le (min_le_left _ _), hr.2.le.trans (min_le_right _ _)⟩
    exact (h₂.and (h₁.eventually_le_const hε)).exists
  obtain ⟨F, hFcard, hF⟩ := hcov r hr₀ hr₁
  refine ⟨F.card * (k + 1), (h r hr₀ hrR).mono fun n hn ↦ ?_⟩
  calc P n {ω | ¬ HasPartition (f n ω) ℓ (F.card * (k + 1))}
      ≤ P n (⋃ x ∈ F.filter fun x ↦ ∀ e ∈ E, ρ / 2 ≤ dist x e, {ω | Crosses (f n ω) x r R k}) := by
        refine measure_mono fun ω hω ↦ ?_
        have := (hasPartition_or_exists_crosses (ℓ := ℓ / 2) (ρ := ρ) (R := R) (f n ω)
          (fun t ↦ hF _ (hfΛ n ω t)) E hρ.le (by linarith) (by linarith) k.succ_pos).resolve_left
            fun h ↦ hω (h.mono (by linarith) le_rfl)
        obtain ⟨x, hx, hxE, hc⟩ := this
        exact Set.mem_biUnion (Finset.mem_coe.2 (Finset.mem_filter.2 ⟨hx, fun e he ↦ by
          linarith [hxE e he]⟩)) (hc.mono k.le_succ)
    _ ≤ ∑ x ∈ F.filter fun x ↦ ∀ e ∈ E, ρ / 2 ≤ dist x e, ENNReal.ofReal (K * r ^ s) :=
        (measure_biUnion_finset_le _ _).trans <| Finset.sum_le_sum fun x hx ↦
          hn x (Finset.mem_filter.1 hx).2
    _ ≤ F.card * ENNReal.ofReal (K * r ^ s) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        gcongr
        exact Finset.filter_subset _ _
    _ = ENNReal.ofReal (F.card * (K * r ^ s)) := by
        rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal (|C| * K * r ^ (s - d)) := by
        refine ENNReal.ofReal_le_ofReal ?_
        calc (F.card : ℝ) * (K * r ^ s) ≤ |C| * r ^ (-d) * (K * r ^ s) := by
              gcongr
              exact hFcard.trans (by gcongr; exact le_abs_self C)
          _ = |C| * K * r ^ (s - d) := by
              rw [sub_eq_neg_add, Real.rpow_add hr₀]
              ring
    _ ≤ ε := hr

end

/-- A bounded set in a normed space of dimension `d` is covered by `C r ^ (-d)` balls of radius `r`
for `r ≤ 1`. -/
theorem exists_net_of_isBounded {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {Λ : Set F} (hΛ : Bornology.IsBounded Λ) :
    ∃ C : ℝ, ∀ r : ℝ, 0 < r → r ≤ 1 → ∃ T : Finset F,
      (T.card : ℝ) ≤ C * r ^ (-(Module.finrank ℝ F : ℝ)) ∧ ∀ y ∈ Λ, ∃ x ∈ T, dist y x ≤ r := by
  obtain ⟨M, hM⟩ := hΛ.subset_closedBall 0
  refine ⟨(1 + 2 * max M 0) ^ Module.finrank ℝ F, fun r hr hr₁ ↦ ?_⟩
  obtain ⟨T, -, hT, h⟩ := NumberTheory.Transcendence.Packing.exists_net hr (le_max_right M 0) Λ id
    0 fun x hx ↦ (hM hx).trans (le_max_left _ _)
  refine ⟨T, hT.trans ?_, fun y hy ↦ (h y hy).imp fun x hx ↦ ⟨hx.1, hx.2.le⟩⟩
  rw [Real.rpow_neg hr.le, Real.rpow_natCast, ← div_eq_mul_inv, ← div_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ _
  rw [add_div]
  gcongr
  exact (one_le_div hr).2 hr₁

/-- **The theorem of Aizenman and Burchard on tightness.** Consider random curves in a bounded
subset of a normed space of dimension `d`. If for some number `k` there is an exponent `s > d` such
that `k` segments of the `n`-th curve cross the annulus with the radii `r < R ≤ 1` about `x` with
probability at most `K (r / R) ^ s`, for all `n` which are large enough, depending on `r` and `R`,
then the laws of the curves modulo reparametrization are tight. -/
theorem isTightMeasureSet_of_crosses {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {f : ∀ n, Ω n → C(I, F)}
    (hf : ∀ n, AEMeasurable (fun ω ↦ CurveSpace.mk (f n ω)) (P n))
    {Λ : Set F} (hΛ : Bornology.IsBounded Λ) (hfΛ : ∀ n ω t, f n ω t ∈ Λ)
    {k : ℕ} {K s : ℝ} (hK : 0 ≤ K) (hs : Module.finrank ℝ F < s)
    (h : ∀ r R, 0 < r → r < R → R ≤ 1 → ∀ᶠ n in atTop, ∀ x,
      P n {ω | Crosses (f n ω) x r R k} ≤ ENNReal.ofReal (K * (r / R) ^ s)) :
    IsTightMeasureSet (Set.range fun n ↦ (P n).map fun ω ↦ CurveSpace.mk (f n ω)) := by
  have : ProperSpace F := FiniteDimensional.proper_real F
  obtain ⟨C, hcov⟩ := exists_net_of_isBounded hΛ
  refine isTightMeasureSet_of_crosses_away hf hΛ hfΛ hcov ∅ fun ρ hρ ↦ ?_
  have hR : 0 < min ρ 1 := lt_min hρ one_pos
  refine ⟨k, K * (min ρ 1) ^ (-s), s, min ρ 1, by positivity, hs, hR, min_le_left _ _,
    fun r hr hrR ↦ (h r _ hr hrR (min_le_right _ _)).mono fun n hn x _ ↦ (hn x).trans_eq ?_⟩
  rw [Real.div_rpow hr.le hR.le, Real.rpow_neg hR.le]
  ring_nf

end TruthMines.Core.Probability.StatMech
