module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Measure.RegularityCompacts
public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonRectBlockGeometry

/-!
# Rectangular Wilson block chessboard estimates
For L i = 2 * (M i * k i), tensorize the site-slab inequality across
four axes. This implements the continuous-function estimate and the
full Borel block-event estimate of Biskup's Theorem 5.8 on the native
Wilson probability measure. Open thresholds and outer regularity handle
measurable events in the actual internal-link coordinates.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.MeasureTheory.GaugeTheory

open _root_.MeasureTheory Set Finset Matrix Filter
open scoped BigOperators ENNReal Matrix Topology

/-- Reference closed rectangular block links. A link parallel to axis i
has anchor strictly below the upper face in that axis. -/
def IsWilsonClosedBlockLink {L : Fin 4 → ℕ} (k : Fin 4 → ℕ) (e : Link4D L) : Prop :=
  ∀ i, if e.2 = i then (e.1 i).val < k i else (e.1 i).val ≤ k i

/-- Disseminate a local observable using the site reflections on the native
periodic Wilson lattice. -/
noncomputable def wilsonRectBlockPlace {N : ℕ} {L M k : Fin 4 → ℕ}
    (hL : ∀ i, L i = 2 * (M i * k i)) (t : WilsonBlockIndex M)
    (f : GaugeConfig N L → ℝ) (U : GaugeConfig N L) : ℝ :=
  f (wilsonBlockMoveOn hL Finset.univ t U)

private def wilsonBlockSliceEquiv (M : Fin 4 → ℕ) (i : Fin 4) :
    ZMod (2 * M i) × {x : WilsonBlockIndex M // x i = 0} ≃ WilsonBlockIndex M where
  toFun p := Function.update p.2.1 i p.1
  invFun x := (x i, ⟨Function.update x i 0, Function.update_self _ _ _⟩)
  left_inv p := by
    rcases p with ⟨j, ⟨x, hx⟩⟩
    apply Prod.ext
    · exact Function.update_self i j x
    · apply Subtype.ext
      funext a
      by_cases ha : a = i
      · subst a
        simp [hx]
      · simp [Function.update_of_ne ha]
  right_inv x := by
    funext a
    by_cases ha : a = i
    · subst a; simp
    · simp [Function.update_of_ne ha]

private theorem wilsonBlockMoveOn_split {N : ℕ} {L M k : Fin 4 → ℕ}
    (hL : ∀ i, L i = 2 * (M i * k i)) (axis : Fin 4) (y : WilsonBlockIndex M)
    (s : ZMod (2 * M axis)) (U : GaugeConfig N L) :
    wilsonBlockMoveOn hL Finset.univ (Function.update y axis s) U =
      wilsonBlockMoveOn hL (Finset.univ.erase axis) y
        (wilsonBlockMoveOn hL {axis} (Function.update 0 axis s) U) := by
  let I := (Finset.univ : Finset (Fin 4)).erase axis
  have hdisj : Disjoint I {axis} := by simp [I]
  have hIu : I ∪ {axis} = Finset.univ := by
    ext j; by_cases h : j = axis <;> simp [I, h]
  have hy (V : GaugeConfig N L) :
      wilsonBlockMoveOn hL I (Function.update y axis s) V = wilsonBlockMoveOn hL I y V := by
    apply wilsonBlockMoveOn_indexes
    intro j hj
    exact Function.update_of_ne (Finset.mem_erase.mp hj).1 ..
  have hs : wilsonBlockMoveOn hL {axis} (Function.update y axis s) U =
      wilsonBlockMoveOn hL {axis} (Function.update 0 axis s) U := by
    apply wilsonBlockMoveOn_indexes
    intro j hj
    have h : j = axis := Finset.mem_singleton.mp hj
    subst j
    simp only [Function.update_self]
  change _ = wilsonBlockMoveOn hL I y (wilsonBlockMoveOn hL {axis} (Function.update 0 axis s) U)
  calc
    _ = wilsonBlockMoveOn hL (I ∪ {axis}) (Function.update y axis s) U := by rw [hIu]
    _ = _ := by rw [wilsonBlockMoveOn_union hL hdisj, hs, hy]

/-- Biskup's block chessboard inequality on the actual four-dimensional
periodic Wilson measure. Block widths may vary by axis; each direction has an
even number of blocks. This is the powered real-valued form of Eq. (5.34). -/
theorem wilson_rectBlock_chessboard (N : ℕ) (L M k : Fin 4 → ℕ)
    [∀ i, NeZero (L i)] [∀ i, NeZero (M i)]
    (hL : ∀ i, L i = 2 * (M i * k i)) (hk : ∀ i, 0 < k i) (β : ℝ)
    (f : WilsonBlockIndex M → GaugeConfig N L → ℝ)
    (hf_cont : ∀ t, Continuous (f t))
    (hf_supp : ∀ t U₁ U₂,
      (∀ e : Link4D L, IsWilsonClosedBlockLink k e → U₁ e = U₂ e) →
        f t U₁ = f t U₂) :
    |wilsonExpectation N L β (fun U => ∏ s : WilsonBlockIndex M,
      wilsonRectBlockPlace hL s (f s) U)| ^ Fintype.card (WilsonBlockIndex M) ≤
      (∏ t : WilsonBlockIndex M, wilsonExpectation N L β (fun U => ∏ s : WilsonBlockIndex M,
        wilsonRectBlockPlace hL s (f t) U)) ∧
    ∀ t : WilsonBlockIndex M, 0 ≤ wilsonExpectation N L β
      (fun U => ∏ s : WilsonBlockIndex M, wilsonRectBlockPlace hL s (f t) U) := by
  let B := WilsonBlockIndex M
  let Local := { g : GaugeConfig N L → ℝ // Continuous g ∧
    ∀ U₁ U₂, (∀ e : Link4D L, IsWilsonClosedBlockLink k e → U₁ e = U₂ e) → g U₁ = g U₂ }
  let E (F : B → Local) := wilsonExpectation N L β
    (fun U => ∏ s : B, wilsonRectBlockPlace hL s (F s).1 U)
  have haxis (i : Fin 4) (F : B → Local) :
      |E F| ^ (2 * M i) ≤ ∏ t : ZMod (2 * M i), E (fun x => F (Function.update x i t)) ∧
        ∀ t : ZMod (2 * M i), 0 ≤ E (fun x => F (Function.update x i t)) := by
    let I := (Finset.univ : Finset (Fin 4)).erase i
    let g (r : ZMod (2 * M i)) (U : GaugeConfig N L) :=
      ∏ y : {x : B // x i = 0}, (F (Function.update y.1 i r)).1
        (wilsonBlockMoveOn hL I y.1 U)
    have hc (r : ZMod (2 * M i)) : Continuous (g r) :=
      continuous_finsetProd Finset.univ fun y _ =>
        (F (Function.update y.1 i r)).2.1.comp (continuous_wilsonBlockMoveOn hL I y.1)
    have hs (r : ZMod (2 * M i)) (U₁ U₂ : GaugeConfig N L)
        (hU : ∀ e : Link4D L, (if e.2 = i then (e.1 i).val < k i else
          (e.1 i).val ≤ k i) → U₁ e = U₂ e) : g r U₁ = g r U₂ := by
      unfold g
      refine Finset.prod_congr rfl fun y _ => (F (Function.update y.1 i r)).2.2 _ _ ?_
      intro e he
      exact wilsonBlockMoveOn_slab_supp hL (show i ∉ I by simp [I]) y.1 hU (he i)
    have hrew (v : ZMod (2 * M i) → ZMod (2 * M i)) (U : GaugeConfig N L) :
        (∏ s : ZMod (2 * M i), wilsonAxisBlockPlace hL i s (g (v s)) U) =
          ∏ x : B, wilsonRectBlockPlace hL x (F (Function.update x i (v (x i)))).1 U := by
      simp only [wilsonAxisBlockPlace, g, wilsonRectBlockPlace]
      rw [← Fintype.prod_prod_type']
      refine Fintype.prod_equiv (wilsonBlockSliceEquiv M i) _ _ ?_
      rintro ⟨s, ⟨y, hy⟩⟩
      simp only [wilsonBlockSliceEquiv, Equiv.coe_fn_mk, Function.update_self,
        Function.update_idem]
      rw [wilsonBlockMoveOn_split]
    have hleft :
        wilsonExpectation N L β (fun U => ∏ s : ZMod (2 * M i),
          wilsonAxisBlockPlace hL i s (g s) U) = E F := by
      unfold E
      congr 1; funext U
      simpa only [id_eq, Function.update_eq_self] using hrew id U
    have hright (r : ZMod (2 * M i)) :
        wilsonExpectation N L β (fun U => ∏ s : ZMod (2 * M i),
          wilsonAxisBlockPlace hL i s (g r) U) =
          E (fun x => F (Function.update x i r)) := by
      unfold E
      congr 1; funext U
      exact hrew (fun _ => r) U
    simpa only [hleft, hright] using wilson_axisBlock_chessboard hL hk β i g hc hs
  let F (t : B) : Local := ⟨f t, hf_cont t, hf_supp t⟩
  refine ⟨chessboard_tensor4 (m := fun i => 2 * M i) E
    (fun i A => (haxis i A).1) (fun i A => (haxis i A).2) F, fun t => ?_⟩
  exact (haxis 0 (fun _ => F t)).2 0


private noncomputable def blockOpenCut (n : ℕ) (x : ℝ) : ℝ :=
  min 1 ((n : ℝ) * max 0 x)

private theorem continuous_blockOpenCut (n : ℕ) : Continuous (blockOpenCut n) :=
  continuous_const.min (continuous_const.mul (continuous_const.max continuous_id))

private theorem blockOpenCut_nonneg (n : ℕ) (x : ℝ) : 0 ≤ blockOpenCut n x :=
  le_min (by norm_num) (mul_nonneg (Nat.cast_nonneg _) (le_max_left _ _))

private theorem blockOpenCut_le_one (n : ℕ) (x : ℝ) : blockOpenCut n x ≤ 1 :=
  min_le_left _ _

private theorem blockOpenCut_eq_zero (n : ℕ) {x : ℝ} (h : x ≤ 0) : blockOpenCut n x = 0 := by
  simp [blockOpenCut, max_eq_left h]

private theorem blockOpenCut_eventually_eq_one {x : ℝ} (h : 0 < x) :
    ∀ᶠ n : ℕ in atTop, blockOpenCut n x = 1 := by
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / x)
  filter_upwards [eventually_ge_atTop m] with n hn
  have h' : (1 : ℝ) / x ≤ (n : ℝ) := hm.le.trans (Nat.cast_le.mpr hn)
  simp only [blockOpenCut, max_eq_right h.le, min_eq_left ((div_le_iff₀ h).mp h')]

private theorem tendsto_blockOpenCut_prod_integral {Ω ι : Type*} [Fintype ι]
    [TopologicalSpace Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (p : ι → Ω → ℝ)
    (hp : ∀ i, Continuous (p i)) :
    Tendsto (fun n : ℕ => ∫ U, (∏ i : ι, blockOpenCut n (p i U)) ∂μ)
      atTop (𝓝 (μ.real {U | ∀ i, 0 < p i U})) := by
  classical
  let A : Set Ω := {U | ∀ i, 0 < p i U}
  have hA : MeasurableSet A := by
    rw [show A = ⋂ i, {U | 0 < p i U} by ext; simp [A]]
    exact MeasurableSet.iInter fun i => measurableSet_lt measurable_const (hp i).measurable
  have hAint : (∫ U, A.indicator (fun _ => (1 : ℝ)) U ∂μ) = μ.real A := by
    rw [integral_indicator hA, setIntegral_const, smul_eq_mul, mul_one]
  rw [← hAint]
  refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
    (fun n => (continuous_finsetProd Finset.univ fun i _ =>
      (continuous_blockOpenCut n).comp (hp i)).aestronglyMeasurable)
    (integrable_const 1) ?_ ?_
  · intro n
    filter_upwards [] with U
    have hnn : 0 ≤ ∏ i : ι, blockOpenCut n (p i U) :=
      Finset.prod_nonneg fun i _ => blockOpenCut_nonneg n (p i U)
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    calc
      _ ≤ ∏ _i : ι, (1 : ℝ) :=
        Finset.prod_le_prod₀ (fun i _ => blockOpenCut_nonneg n (p i U))
          (fun i _ => blockOpenCut_le_one n (p i U))
      _ = _ := Finset.prod_const_one
  · filter_upwards [] with U
    by_cases hU : U ∈ A
    · have hfin : ∀ᶠ n : ℕ in atTop, ∀ i, blockOpenCut n (p i U) = 1 :=
        eventually_all.mpr fun i => blockOpenCut_eventually_eq_one (hU i)
      rw [Set.indicator_of_mem hU]
      apply tendsto_const_nhds.congr'
      filter_upwards [hfin] with n hn
      simp only [hn, Finset.prod_const_one]
    · have hnall : ¬ ∀ i, 0 < p i U := hU
      obtain ⟨i, hi⟩ := not_forall.mp hnall
      rw [Set.indicator_of_notMem hU]
      apply tendsto_const_nhds.congr'
      exact Eventually.of_forall fun n =>
        (Finset.prod_eq_zero (Finset.mem_univ i) (blockOpenCut_eq_zero n (le_of_not_gt hi))).symm

/-- Open-threshold case of the probability bound in Biskup Eq. (5.35)
for continuous real local thresholds on actual closed Wilson blocks. -/
theorem wilson_rectBlock_openEvents_chessboard (N : ℕ) (L M k : Fin 4 → ℕ)
    [∀ i, NeZero (L i)] [∀ i, NeZero (M i)]
    (hL : ∀ i, L i = 2 * (M i * k i)) (hk : ∀ i, 0 < k i) (β : ℝ)
    (p : WilsonBlockIndex M → GaugeConfig N L → ℝ)
    (hp_cont : ∀ t, Continuous (p t))
    (hp_supp : ∀ t U₁ U₂,
      (∀ e : Link4D L, IsWilsonClosedBlockLink k e → U₁ e = U₂ e) →
        p t U₁ = p t U₂) :
    ((wilsonMeasure N L β).real
      {U | ∀ s : WilsonBlockIndex M, 0 < wilsonRectBlockPlace hL s (p s) U}) ^
        Fintype.card (WilsonBlockIndex M) ≤
      ∏ t : WilsonBlockIndex M, (wilsonMeasure N L β).real
        {U | ∀ s : WilsonBlockIndex M, 0 < wilsonRectBlockPlace hL s (p t) U} := by
  let B := WilsonBlockIndex M
  let μ := wilsonMeasure N L β
  let f (n : ℕ) (s : B) (U : GaugeConfig N L) := blockOpenCut n (p s U)
  have hc (n : ℕ) (s : B) : Continuous (f n s) :=
    (continuous_blockOpenCut n).comp (hp_cont s)
  have hs (n : ℕ) (s : B) (U₁ U₂ : GaugeConfig N L)
      (hU : ∀ e, IsWilsonClosedBlockLink k e → U₁ e = U₂ e) : f n s U₁ = f n s U₂ :=
    congrArg (blockOpenCut n) (hp_supp s U₁ U₂ hU)
  let W (v : B → B) (n : ℕ) := wilsonExpectation N L β (fun U => ∏ s : B,
    wilsonRectBlockPlace hL s (f n (v s)) U)
  let Q (v : B → B) := μ.real {U | ∀ s : B, 0 < wilsonRectBlockPlace hL s (p (v s)) U}
  have hlim (v : B → B) : Tendsto (W v) atTop (𝓝 (Q v)) := by
    have hcv (s : B) : Continuous (wilsonRectBlockPlace hL s (p (v s))) :=
      (hp_cont (v s)).comp (continuous_wilsonBlockMoveOn hL Finset.univ s)
    convert tendsto_blockOpenCut_prod_integral (μ := μ)
      (fun s : B => wilsonRectBlockPlace hL s (p (v s))) hcv using 1
    funext n
    exact (integral_wilsonMeasure β _).symm
  have hL' := ((hlim id).abs).pow (Fintype.card B)
  have hQ : 0 ≤ Q id := ENNReal.toReal_nonneg
  rw [abs_of_nonneg hQ] at hL'
  have hR' := tendsto_finsetProd Finset.univ (fun t : B => fun _ => hlim (fun _ => t))
  exact le_of_tendsto_of_tendsto hL' hR' (Eventually.of_forall fun n =>
    (wilson_rectBlock_chessboard N L M k hL hk β (f n) (hc n) (hs n)).1)


private def blockIntersection {Ω X B : Type*} (place : B → Ω → X)
    (A : B → Set X) (v : B → B) : Set Ω :=
  {U | ∀ s, place s U ∈ A (v s)}

private theorem measurableSet_blockIntersection {Ω X B : Type*}
    [MeasurableSpace Ω] [MeasurableSpace X] [Fintype B]
    (place : B → Ω → X) (hplace : ∀ t, Measurable (place t))
    (A : B → Set X) (hA : ∀ t, MeasurableSet (A t)) (v : B → B) :
    MeasurableSet (blockIntersection place A v) := by
  rw [show blockIntersection place A v = ⋂ s, place s ⁻¹' A (v s) by
    ext U; simp [blockIntersection]]
  exact MeasurableSet.iInter fun s => hplace s (hA (v s))

/-- Open supersets of the block events approximate all the mixed and
homogeneous intersections at once, under the sum of the placement marginals. -/
private theorem blockBorelTransfer {Ω X B : Type*} [MeasurableSpace Ω]
    [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] [Fintype B]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (place : B → Ω → X)
    (hplace : ∀ t, Measurable (place t))
    (hν : (Measure.sum (fun s => Measure.map (place s) μ)).OuterRegular)
    (hOpen : ∀ O : B → Set X, (∀ t, IsOpen (O t)) →
      (μ.real (blockIntersection place O id)) ^ Fintype.card B ≤
        ∏ t : B, μ.real (blockIntersection place O (fun _ => t)))
    (A : B → Set X) (hA : ∀ t, MeasurableSet (A t)) :
    (μ.real (blockIntersection place A id)) ^ Fintype.card B ≤
      ∏ t : B, μ.real (blockIntersection place A (fun _ => t)) := by
  classical
  let μs (s : B) := Measure.map (place s) μ
  let ν := Measure.sum μs
  let _ : ∀ s, IsFiniteMeasure (μs s) := fun s => inferInstanceAs (IsFiniteMeasure (Measure.map (place s) μ))
  let _ : IsFiniteMeasure ν := inferInstanceAs (IsFiniteMeasure (Measure.sum μs))
  let _ : ν.OuterRegular := hν
  let P (v : B → B) := μ.real (blockIntersection place A v)
  let C := (Fintype.card B : ℝ)
  have hBound (ε : ℝ) (hε : 0 < ε) :
      P id ^ Fintype.card B ≤ ∏ t : B, (P (fun _ => t) + C * ε) := by
    choose O hAO hO hOtop hgap using fun t =>
      (hA t).exists_isOpen_sdiff_lt (μ := ν) (measure_ne_top ν _) (ENNReal.ofReal_ne_zero_iff.mpr hε)
    have hSub (v : B → B) : blockIntersection place A v ⊆ blockIntersection place O v :=
      fun _ h s => hAO (v s) (h s)
    have hGap (v : B → B) :
        μ (blockIntersection place O v \ blockIntersection place A v) ≤
          (Fintype.card B : ℝ≥0∞) * ENNReal.ofReal ε := by
      have hS : blockIntersection place O v \ blockIntersection place A v ⊆
          ⋃ s : B, place s ⁻¹' (O (v s) \ A (v s)) := by
        intro U hU
        have hU' : ¬ ∀ s, place s U ∈ A (v s) := hU.2
        obtain ⟨s, hs⟩ := not_forall.mp hU'
        exact mem_iUnion.mpr ⟨s, hU.1 s, hs⟩
      calc
        _ ≤ μ (⋃ s : B, place s ⁻¹' (O (v s) \ A (v s))) := measure_mono hS
        _ ≤ ∑' s : B, μ (place s ⁻¹' (O (v s) \ A (v s))) := measure_iUnion_le _
        _ = ∑ s : B, μ (place s ⁻¹' (O (v s) \ A (v s))) := tsum_fintype _
        _ ≤ ∑ _s : B, ENNReal.ofReal ε := by
          refine Finset.sum_le_sum fun s _ => ?_
          rw [← Measure.map_apply (hplace s) ((hO (v s)).measurableSet.diff (hA (v s)))]
          exact ((Measure.le_sum μs s) _).trans (hgap (v s)).le
        _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hReal (v : B → B) : μ.real (blockIntersection place O v) ≤ P v + C * ε := by
      have hmeas := measurableSet_blockIntersection place hplace A hA v
      have hD := measure_sdiff_add_inter (μ := μ) (blockIntersection place O v) hmeas
      rw [inter_eq_right.mpr (hSub v)] at hD
      have hl : μ (blockIntersection place O v) ≤ μ (blockIntersection place A v) +
          (Fintype.card B : ℝ≥0∞) * ENNReal.ofReal ε := by
        rw [← hD, add_comm]
        exact add_le_add_right (hGap v) _
      have hfin : (Fintype.card B : ℝ≥0∞) * ENNReal.ofReal ε ≠ ∞ :=
        ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top
      have hh := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top μ _, hfin⟩) hl
      rw [ENNReal.toReal_add (measure_ne_top μ _) hfin, ENNReal.toReal_mul,
        ENNReal.toReal_natCast, ENNReal.toReal_ofReal hε.le] at hh
      exact hh
    calc
      _ ≤ (μ.real (blockIntersection place O id)) ^ Fintype.card B :=
        pow_le_pow_left₀ ENNReal.toReal_nonneg (by
          exact ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono (hSub id))) _
      _ ≤ ∏ t : B, μ.real (blockIntersection place O (fun _ => t)) := hOpen O hO
      _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => ENNReal.toReal_nonneg) (fun t _ => hReal (fun _ => t))
  have hc : Continuous (fun ε : ℝ => ∏ t : B, (P (fun _ => t) + C * ε)) :=
    continuous_finsetProd Finset.univ fun t _ =>
      continuous_const.add (continuous_const.mul continuous_id)
  have hlim : Tendsto (fun ε : ℝ => ∏ t : B, (P (fun _ => t) + C * ε))
      (𝓝[>] (0 : ℝ)) (𝓝 (∏ t : B, P (fun _ => t))) := by
    have hh := (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simpa only [mul_zero, add_zero] using hh
  have hpos : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε ∈ Ioi (0 : ℝ) := self_mem_nhdsWithin
  exact le_of_tendsto_of_tendsto tendsto_const_nhds hlim (hpos.mono fun ε hε => hBound ε hε)




instance instDecidablePredIsWilsonClosedBlockLink {L : Fin 4 → ℕ} (k : Fin 4 → ℕ) :
    DecidablePred (IsWilsonClosedBlockLink (L := L) k) := by
  intro e
  unfold IsWilsonClosedBlockLink
  infer_instance

/-- Configurations restricted to the actual closed-block internal links. -/
abbrev WilsonClosedBlockConfig (N : ℕ) (L k : Fin 4 → ℕ) :=
  {e : Link4D L // IsWilsonClosedBlockLink k e} → SUN N

/-- Read the actual coarse placed block in local link coordinates. -/
noncomputable def wilsonRectBlockPlacedConfig {N : ℕ} {L M k : Fin 4 → ℕ}
    (hL : ∀ i, L i = 2 * (M i * k i)) (s : WilsonBlockIndex M) (U : GaugeConfig N L) :
    WilsonClosedBlockConfig N L k :=
  fun e => wilsonBlockMoveOn hL Finset.univ s U e.1

private theorem continuous_wilsonRectBlockPlacedConfig {N : ℕ} {L M k : Fin 4 → ℕ}
    (hL : ∀ i, L i = 2 * (M i * k i)) (s : WilsonBlockIndex M) :
    Continuous (wilsonRectBlockPlacedConfig (N := N) hL s) := by
  apply continuous_pi
  intro e
  exact (continuous_apply e.1).comp (continuous_wilsonBlockMoveOn hL Finset.univ s)

private theorem open_eq_pos_continuous {X : Type*} [TopologicalSpace X] [TopologicalSpace.PseudoMetrizableSpace X]
    {O : Set X} (hO : IsOpen O) :
    ∃ f : X → ℝ, Continuous f ∧ ∀ x, x ∈ O ↔ 0 < f x := by
  let _ : PseudoMetricSpace X := TopologicalSpace.pseudoMetrizableSpacePseudoMetric X
  by_cases h : Oᶜ.Nonempty
  · refine ⟨fun x => Metric.infDist x Oᶜ, Metric.continuous_infDist_pt _, fun x => ?_⟩
    simpa only [Set.mem_compl_iff, not_not] using (hO.isClosed_compl.notMem_iff_infDist_pos h (x := x))
  · have hAll : O = univ := by
      ext x
      simp only [Set.mem_univ, iff_true]
      by_contra hx
      exact h ⟨x, hx⟩
    exact ⟨fun _ => 1, continuous_const, by simp [hAll]⟩

/-- Biskup's event chessboard bound for all Borel events in the native
closed-block link variables. No boundary restrictions beyond the
site-reflection block geometry enter the probability inequality. -/
theorem wilson_rectBlock_events_chessboard (N : ℕ) (L M k : Fin 4 → ℕ)
    [∀ i, NeZero (L i)] [∀ i, NeZero (M i)]
    (hL : ∀ i, L i = 2 * (M i * k i)) (hk : ∀ i, 0 < k i) (β : ℝ)
    (A : WilsonBlockIndex M → Set (WilsonClosedBlockConfig N L k))
    (hA : ∀ t, MeasurableSet (A t)) :
    ((wilsonMeasure N L β).real {U | ∀ s : WilsonBlockIndex M,
      wilsonRectBlockPlacedConfig hL s U ∈ A s}) ^ Fintype.card (WilsonBlockIndex M) ≤
      ∏ t : WilsonBlockIndex M, (wilsonMeasure N L β).real {U | ∀ s : WilsonBlockIndex M,
        wilsonRectBlockPlacedConfig hL s U ∈ A t} := by
  let X := WilsonClosedBlockConfig N L k
  let B := WilsonBlockIndex M
  let Ω := GaugeConfig N L
  let μ := wilsonMeasure N L β
  let P : B → Ω → X := wilsonRectBlockPlacedConfig hL
  have hP (s : B) : Measurable (P s) := (continuous_wilsonRectBlockPlacedConfig hL s).measurable
  have hν : (Measure.sum (fun s => Measure.map (P s) μ)).OuterRegular := inferInstance
  have hO (O : B → Set X) (ho : ∀ s, IsOpen (O s)) :
      (μ.real (blockIntersection P O id)) ^ Fintype.card B ≤
        ∏ t : B, μ.real (blockIntersection P O (fun _ => t)) := by
    choose q hqcont hq using fun t => open_eq_pos_continuous (X := X) (ho t)
    let p (s : B) (U : Ω) : ℝ := q s (fun e => U e.1)
    have hpcont (s : B) : Continuous (p s) :=
      (hqcont s).comp (continuous_pi fun e => continuous_apply e.1)
    have hpsupp (s : B) (U₁ U₂ : Ω)
        (hU : ∀ e, IsWilsonClosedBlockLink k e → U₁ e = U₂ e) : p s U₁ = p s U₂ := by
      unfold p
      exact congrArg (q s) (funext fun e => hU e.1 e.2)
    have ho' (v : B → B) : blockIntersection P O v =
        {U | ∀ s : B, 0 < wilsonRectBlockPlace hL s (p (v s)) U} := by
      ext U
      exact forall_congr' fun s => hq (v s) (P s U)
    simpa only [ho', id_eq] using
      wilson_rectBlock_openEvents_chessboard N L M k hL hk β p hpcont hpsupp
  exact blockBorelTransfer μ P hP hν hO A hA



/-- Insert a closed-block configuration into the full lattice by setting
all remaining links to the identity. -/
noncomputable def extendWilsonClosedBlockConfig {N : ℕ} {L k : Fin 4 → ℕ}
    (V : WilsonClosedBlockConfig N L k) : GaugeConfig N L :=
  fun e => if he : IsWilsonClosedBlockLink k e then V ⟨e, he⟩ else 1

theorem continuous_extendWilsonClosedBlockConfig {N : ℕ} {L k : Fin 4 → ℕ} :
    Continuous (extendWilsonClosedBlockConfig (N := N) (L := L) (k := k)) := by
  apply continuous_pi
  intro e
  by_cases he : IsWilsonClosedBlockLink k e
  · simpa only [extendWilsonClosedBlockConfig, dite_eq_left he] using
      (continuous_apply (⟨e, he⟩ : {e :Link4D L // IsWilsonClosedBlockLink k e}))
  · simpa only [extendWilsonClosedBlockConfig, dite_eq_right he] using
      (continuous_const : Continuous fun _ : WilsonClosedBlockConfig N L k => (1 : SUN N))

private theorem wilsonRectBlockPlace_extend {N : ℕ} {L M k : Fin 4 → ℕ}
    (hL : ∀ i, L i = 2 * (M i * k i)) {p : GaugeConfig N L → ℝ}
    (hp_supp : ∀ U₁ U₂, (∀ e : Link4D L, IsWilsonClosedBlockLink k e → U₁ e = U₂ e) →
      p U₁ = p U₂) (s : WilsonBlockIndex M) (U : GaugeConfig N L) :
    p (extendWilsonClosedBlockConfig (wilsonRectBlockPlacedConfig hL s U)) =
      wilsonRectBlockPlace hL s p U := by
  apply hp_supp
  intro e he
  simp only [extendWilsonClosedBlockConfig, dite_eq_left he, wilsonRectBlockPlacedConfig]

/-- The closed-threshold case of the block-event estimate, directly in
terms of local functions on the full configuration space. -/
theorem wilson_rectBlock_closedEvents_chessboard (N : ℕ) (L M k : Fin 4 → ℕ)
    [∀ i, NeZero (L i)] [∀ i, NeZero (M i)]
    (hL : ∀ i, L i = 2 * (M i * k i)) (hk : ∀ i, 0 < k i) (β : ℝ)
    (p : WilsonBlockIndex M → GaugeConfig N L → ℝ)
    (hp_cont : ∀ t, Continuous (p t))
    (hp_supp : ∀ t U₁ U₂, (∀ e : Link4D L, IsWilsonClosedBlockLink k e → U₁ e = U₂ e) →
      p t U₁ = p t U₂) :
    ((wilsonMeasure N L β).real {U | ∀ s : WilsonBlockIndex M,
      0 ≤ wilsonRectBlockPlace hL s (p s) U}) ^ Fintype.card (WilsonBlockIndex M) ≤
      ∏ t : WilsonBlockIndex M, (wilsonMeasure N L β).real {U | ∀ s : WilsonBlockIndex M,
        0 ≤ wilsonRectBlockPlace hL s (p t) U} := by
  let A (t : WilsonBlockIndex M) : Set (WilsonClosedBlockConfig N L k) :=
    {V | 0 ≤ p t (extendWilsonClosedBlockConfig V)}
  have hA (t : WilsonBlockIndex M) : MeasurableSet (A t) :=
    measurableSet_le measurable_const ((hp_cont t).comp continuous_extendWilsonClosedBlockConfig).measurable
  have hlocal (t s : WilsonBlockIndex M) (U : GaugeConfig N L) :
      p t (extendWilsonClosedBlockConfig (wilsonRectBlockPlacedConfig hL s U)) =
        wilsonRectBlockPlace hL s (p t) U := by
    exact wilsonRectBlockPlace_extend hL (hp_supp t) s U
  simpa only [A, Set.mem_ofPred_eq, hlocal] using
    wilson_rectBlock_events_chessboard N L M k hL hk β A hA


/-- The block Peierls input: an arbitrary prescribed set of placements
is controlled by the probability of the fully disseminated event. -/
theorem wilson_rectBlock_event_contour_pow_le (N : ℕ) (L M k : Fin 4 → ℕ)
    [∀ i, NeZero (L i)] [∀ i, NeZero (M i)]
    (hL : ∀ i, L i = 2 * (M i * k i)) (hk : ∀ i, 0 < k i) (β : ℝ)
    (A : Set (WilsonClosedBlockConfig N L k)) (hA : MeasurableSet A)
    (S : Finset (WilsonBlockIndex M)) :
    ((wilsonMeasure N L β).real {U | ∀ s ∈ S,
      wilsonRectBlockPlacedConfig hL s U ∈ A}) ^ Fintype.card (WilsonBlockIndex M) ≤
      ((wilsonMeasure N L β).real {U | ∀ s : WilsonBlockIndex M,
        wilsonRectBlockPlacedConfig hL s U ∈ A}) ^ S.card := by
  classical
  let B := WilsonBlockIndex M
  let μ := wilsonMeasure N L β
  let A' (t : B) := if t ∈ S then A else Set.univ
  have hA' (t : B) : MeasurableSet (A' t) := by
    by_cases ht : t ∈ S <;> simp only [A', ht, ↓reduceIte, hA, MeasurableSet.univ]
  have h := wilson_rectBlock_events_chessboard N L M k hL hk β A' hA'
  have hleft : {U | ∀ s : B, wilsonRectBlockPlacedConfig hL s U ∈ A' s} =
      {U | ∀ s ∈ S, wilsonRectBlockPlacedConfig hL s U ∈ A} := by
    ext U
    constructor
    · intro hU s hs
      simpa only [A', hs, ↓reduceIte] using hU s
    · intro hU s
      by_cases hs : s ∈ S
      · simpa only [A', hs, ↓reduceIte] using hU s hs
      · simp only [A', hs, ↓reduceIte, Set.mem_univ]
  have hright (t : B) : μ.real {U | ∀ s : B, wilsonRectBlockPlacedConfig hL s U ∈ A' t} =
      if t ∈ S then μ.real {U | ∀ s : B, wilsonRectBlockPlacedConfig hL s U ∈ A} else 1 := by
    by_cases ht : t ∈ S
    · simp only [A', ht, ↓reduceIte]
    · simp [A', ht, Measure.real]
  change (μ.real {U | ∀ s : B, wilsonRectBlockPlacedConfig hL s U ∈ A' s}) ^
    Fintype.card B ≤ ∏ t : B, μ.real {U | ∀ s : B, wilsonRectBlockPlacedConfig hL s U ∈ A' t} at h
  simp_rw [hleft, hright] at h
  have hfilter : (Finset.univ : Finset B).filter (fun t => t ∈ S) = S := by ext; simp
  rwa [← Finset.prod_filter, hfilter, Finset.prod_const] at h

/-- The strict open-threshold specialization of the contour estimate,
using a continuous local function on the full configuration. -/
theorem wilson_rectBlock_openEvent_contour_pow_le (N : ℕ) (L M k : Fin 4 → ℕ)
    [∀ i, NeZero (L i)] [∀ i, NeZero (M i)]
    (hL : ∀ i, L i = 2 * (M i * k i)) (hk : ∀ i, 0 < k i) (β : ℝ)
    (p : GaugeConfig N L → ℝ) (hp_cont : Continuous p)
    (hp_supp : ∀ U₁ U₂,
      (∀ e : Link4D L, IsWilsonClosedBlockLink k e → U₁ e = U₂ e) → p U₁ = p U₂)
    (S : Finset (WilsonBlockIndex M)) :
    ((wilsonMeasure N L β).real {U | ∀ s ∈ S, 0 < wilsonRectBlockPlace hL s p U}) ^
        Fintype.card (WilsonBlockIndex M) ≤
      ((wilsonMeasure N L β).real {U | ∀ s : WilsonBlockIndex M,
        0 < wilsonRectBlockPlace hL s p U}) ^ S.card := by
  let A : Set (WilsonClosedBlockConfig N L k) := {V | 0 < p (extendWilsonClosedBlockConfig V)}
  have hA : MeasurableSet A :=
    measurableSet_lt measurable_const (hp_cont.comp continuous_extendWilsonClosedBlockConfig).measurable
  simpa only [A, Set.mem_ofPred_eq, wilsonRectBlockPlace_extend hL hp_supp] using
    wilson_rectBlock_event_contour_pow_le N L M k hL hk β A hA S

/-- The contour estimate for a non-strict threshold on a continuous local
function, including the conventional closed large-field event. -/
theorem wilson_rectBlock_closedEvent_contour_pow_le (N : ℕ) (L M k : Fin 4 → ℕ)
    [∀ i, NeZero (L i)] [∀ i, NeZero (M i)]
    (hL : ∀ i, L i = 2 * (M i * k i)) (hk : ∀ i, 0 < k i) (β : ℝ)
    (p : GaugeConfig N L → ℝ) (hp_cont : Continuous p)
    (hp_supp : ∀ U₁ U₂,
      (∀ e : Link4D L, IsWilsonClosedBlockLink k e → U₁ e = U₂ e) → p U₁ = p U₂)
    (S : Finset (WilsonBlockIndex M)) :
    ((wilsonMeasure N L β).real {U | ∀ s ∈ S, 0 ≤ wilsonRectBlockPlace hL s p U}) ^
        Fintype.card (WilsonBlockIndex M) ≤
      ((wilsonMeasure N L β).real {U | ∀ s : WilsonBlockIndex M,
        0 ≤ wilsonRectBlockPlace hL s p U}) ^ S.card := by
  let A : Set (WilsonClosedBlockConfig N L k) := {V | 0 ≤ p (extendWilsonClosedBlockConfig V)}
  have hA : MeasurableSet A :=
    measurableSet_le measurable_const (hp_cont.comp continuous_extendWilsonClosedBlockConfig).measurable
  simpa only [A, Set.mem_ofPred_eq, wilsonRectBlockPlace_extend hL hp_supp] using
    wilson_rectBlock_event_contour_pow_le N L M k hL hk β A hA S

end TruthMines.Core.MeasureTheory.GaugeTheory
