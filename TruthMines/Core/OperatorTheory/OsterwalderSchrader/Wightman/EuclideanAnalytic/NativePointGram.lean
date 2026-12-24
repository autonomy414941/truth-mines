module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.RealDensity
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.SchwartzIntegration.NormalizedBump
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.GrowthNormBudget
public import Mathlib.MeasureTheory.Integral.PeakFunction

/-! Actual positive point configurations and independently regularized reflected Hilbert Gram limits. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory Function
open scoped Topology SchwartzMap BigOperators ContDiff NNReal ENNReal InnerProductSpace
open TruthMines.Core.OperatorTheory.OsterwalderSchrader
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.TimeTube
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.AbsoluteNormalization
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.RelativeCoordinates
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut.Wick
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.RotatedCut
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.ForwardAtlas
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.SchwartzIntegration

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.BoundaryGram

variable {I H : Type*} {l : Filter I} [l.NeBot]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- If the actual mixed-regulator reflected diagonal converges as both
heights vanish independently, the regulated words converge in the
original Hilbert space in norm. Same-regulator convergence is not enough. -/
theorem has_norm_limit_of_double_gram (v : I → H) (K : ℂ)
    (hK : Tendsto (fun p : I×I => inner ℂ (v p.1) (v p.2)) (l ×ˢ l) (𝓝 K)) :
    ∃ V : H, Tendsto v l (𝓝 V) := by
  apply cauchy_map_iff_exists_tendsto.mp
  apply cauchy_map_iff'.mpr
  rw [Metric.uniformity_basis_dist.tendsto_right_iff]
  intro ε hε
  have hre : Tendsto (fun p : I×I => (inner ℂ (v p.1) (v p.2)).re) (l ×ˢ l) (𝓝 K.re) :=
    Complex.continuous_re.continuousAt.tendsto.comp hK
  have h₁ : Tendsto (fun p : I×I => (inner ℂ (v p.1) (v p.1)).re) (l ×ˢ l) (𝓝 K.re) :=
    hre.comp (tendsto_fst.prodMk tendsto_fst)
  have h₂ : Tendsto (fun p : I×I => (inner ℂ (v p.2) (v p.2)).re) (l ×ˢ l) (𝓝 K.re) :=
    hre.comp (tendsto_snd.prodMk tendsto_snd)
  have hh := ((h₁.sub (tendsto_const_nhds.mul hre)).add h₂ :
    Tendsto _ _ (𝓝 (K.re-2*K.re+K.re)))
  have h0 : Tendsto (fun p : I×I => ‖v p.1-v p.2‖^2) (l ×ˢ l) (𝓝 (0:ℝ)) := by
    rw [show (0:ℝ) = K.re-2*K.re+K.re by ring]
    apply hh.congr'
    apply Filter.Eventually.of_forall
    intro p
    change (inner ℂ (v p.1) (v p.1)).re - 2*(inner ℂ (v p.1) (v p.2)).re +
      (inner ℂ (v p.2) (v p.2)).re = ‖v p.1-v p.2‖^2
    rw [norm_sub_sq (𝕜 := ℂ), inner_self_eq_norm_sq_to_K (𝕜 := ℂ), inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]
    simp only [← RCLike.ofReal_pow]
    rfl
  filter_upwards [h0.eventually (gt_mem_nhds (sq_pos_of_pos hε))] with p hp
  rw [dist_eq_norm]
  exact (sq_lt_sq₀ (norm_nonneg _) hε.le).mp hp

/-- The crossed cut limits live in the very same OS Hilbert space, with
their original mixed Schwinger matrix elements. -/
theorem realize_boundary_gram {B : Type*} (v : B → I → H) (K : B → B → ℂ)
    (hK : ∀ x y, Tendsto (fun p : I×I => inner ℂ (v x p.1) (v y p.2)) (l ×ˢ l) (𝓝 (K x y))) :
    ∃ V : B → H, (∀ x, Tendsto (v x) l (𝓝 (V x))) ∧ ∀ x y, inner ℂ (V x) (V y) = K x y := by
  choose V hV using (fun x => has_norm_limit_of_double_gram (v x) (K x x) (hK x x))
  refine ⟨V,hV,fun x y => ?_⟩
  have h : Tendsto (fun p : I×I => inner ℂ (v x p.1) (v y p.2)) (l ×ˢ l)
      (𝓝 (inner ℂ (V x) (V y))) := ((hV x).comp tendsto_fst).inner ((hV y).comp tendsto_snd)
  exact tendsto_nhds_unique h (hK x y)

/-- Joint continuity of the genuine mixed Gram implies strong
continuity on the same Hilbert space, also on a restricted domain. -/
theorem continuousOn_of_mixed_gram_on {X : Type*} [TopologicalSpace X]
    {S : Set X} {D : Set (X×X)} (v : X → H) (K : X × X → ℂ)
    (hD : IsOpen D) (hDiag : ∀ x∈S,(x,x)∈D)
    (hK : ContinuousOn K ((S ×ˢ S)∩D))
    (hG : ∀ x y, x ∈ S → y ∈ S → (x,y)∈D → inner ℂ (v x) (v y) = K (x,y)) :
    ContinuousOn v S := by
  intro x hx
  let l : Filter X := 𝓝[S] x
  haveI : l.NeBot := mem_closure_iff_nhdsWithin_neBot.mp (subset_closure hx)
  have hDp : D∈𝓝[S×ˢ S] (x,x) :=
    mem_nhdsWithin_of_mem_nhds (hD.mem_nhds (hDiag x hx))
  have hDp' : D∈l ×ˢ l := by
    rw [←nhdsWithin_prod_eq]
    exact hDp
  have hKT : Tendsto K (l ×ˢ l) (𝓝 (K (x,x))) := by
    rw [←nhdsWithin_prod_eq,←nhdsWithin_inter_of_mem' hDp]
    exact hK _ ⟨⟨hx,hx⟩,hDiag x hx⟩
  have hEq : K =ᶠ[l ×ˢ l] (fun w => inner ℂ (v w.1) (v w.2)) := by
    filter_upwards [hDp',tendsto_fst.eventually_mem (self_mem_nhdsWithin : S ∈ l),
      tendsto_snd.eventually_mem (self_mem_nhdsWithin : S ∈ l)] with w wd wp wq
    exact (hG w.1 w.2 wp wq wd).symm
  obtain ⟨y,hy⟩ := has_norm_limit_of_double_gram v (K (x,x)) (hKT.congr' hEq)
  have hY : Tendsto v (pure x) (𝓝 y) := hy.mono_left (pure_le_nhdsWithin hx)
  have hX : Tendsto v (pure x) (𝓝 (v x)) := by
    change Filter.map v (pure x) ≤ _
    rw [Filter.map_pure]
    exact (show (pure : H → Filter H) ≤ 𝓝 from pure_le_nhds) (v x)
  change Tendsto v l (𝓝 (v x))
  rw [←tendsto_nhds_unique hY hX]
  exact hy


theorem continuousOn_of_mixed_gram {X : Type*} [TopologicalSpace X]
    {S : Set X} (v : X → H) (K : X × X → ℂ)
    (hK : ContinuousOn K (S ×ˢ S))
    (hG : ∀ x y, x ∈ S → y ∈ S → inner ℂ (v x) (v y) = K (x,y)) :
    ContinuousOn v S :=
  continuousOn_of_mixed_gram_on (D:=univ) v K isOpen_univ (fun _ _ => mem_univ _)
    (by simpa only [inter_univ] using hK) (fun x y hx hy _ => hG x y hx hy)

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.BoundaryGram
namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.PointGramGeometry

theorem reflected_cut_mass_factorizes {m n : ℕ} (a : Flat m → ℝ) (b : Flat n → ℝ) :
    (∫ y : Flat (m+n), a (flat m (cutL ((flat (m+n)).symm y))) *
      b (flat n (cutR ((flat (m+n)).symm y)))) = (∫ u, a u)*(∫ v, b v) := by
  calc
    _ = ∫ q : WithLp 2 (Flat m × Flat n), a q.fst * b q.snd :=
      (flatGramCut m n).measurePreserving.integral_comp (flatGramCut m n).toHomeomorph.measurableEmbedding _
    _ = ∫ z : Flat m × Flat n, a z.1 * b z.2 :=
      (WithLp.volume_preserving_ofLp (Flat m) (Flat n)).integral_comp
        (MeasurableEquiv.toLp 2 (Flat m × Flat n)).symm.measurableEmbedding
        (fun z : Flat m × Flat n => a z.1 * b z.2)
    _ = _ := integral_prod_mul a b

theorem normalized_positive_word_masks {n : ℕ} (X : Tuples n) (hX : PositiveTimeChamber X) :
    ∃ (a : ℕ → Test n) (r : ℕ → ℝ),
      (∀ k, 0 < r k) ∧ Tendsto r atTop (𝓝 0) ∧
      (∀ k, PositiveOrdered (a k)) ∧
      (∀ k y, 0 ≤ ((a k) ((flat n).symm y)).re) ∧
      (∀ k y, ((a k) ((flat n).symm y)).im = 0) ∧
      (∀ k, tsupport (fun y : Flat n => (a k) ((flat n).symm y)) ⊆ Metric.closedBall (flat n X) (r k)) ∧
      (∀ k, ∫ y : Flat n, ((a k) ((flat n).symm y)).re = 1) := by
  let U : Set (Flat n) := (flat n).symm ⁻¹' chamber n
  have hU : IsOpen U := (positiveChamber_open n).preimage (flat n).symm.continuous
  have hX' : flat n X ∈ U := by simpa [U,chamber] using hX
  obtain ⟨ε,hε,hεS⟩ := Metric.isOpen_iff.1 hU _ hX'
  let r (k : ℕ) : ℝ := ε / (2*((k:ℝ)+1))
  have hr (k : ℕ) : 0 < r k := by dsimp [r]; positivity
  let f (k : ℕ) := radiusBump (flat n X) (r k) (hr k)
  let a : ℕ → Test n := fun k => SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (flat n) (normalizedComplexBump (f k))
  have hfa (k : ℕ) (y : Flat n) : a k ((flat n).symm y) = (f k).normed volume y := by
    change normalizedComplexBump (f k) (flat n ((flat n).symm y)) = _
    rw [ContinuousLinearEquiv.apply_symm_apply]
    rfl
  have hfs (k : ℕ) : tsupport (fun y : Flat n => a k ((flat n).symm y)) =
      Metric.closedBall (flat n X) (r k) := by
    have he : (fun y : Flat n => a k ((flat n).symm y)) =
        (normalizedComplexBump (f k) : Flat n → ℂ) := by
      funext y
      exact hfa k y
    rw [he,normalizedComplexBump_tsupport]
    rfl
  refine ⟨a,r,hr,?_,?_,?_,?_,fun k => (hfs k).le,?_⟩
  · have ht : Tendsto (fun k : ℕ => (1:ℝ)/((k:ℝ)+1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hp : Tendsto (fun n : ℕ => (ε/2)*(1/((n:ℝ)+1))) atTop (𝓝 ((ε/2)*0)) :=
      tendsto_const_nhds.mul ht
    simp only [mul_zero] at hp
    refine hp.congr (fun k => ?_)
    dsimp [r]
    field_simp
  · intro k
    apply positiveOrdered_of_tsupport
    have hh : tsupport (a k : Tuples n → ℂ) =
        (flat n) ⁻¹' (tsupport (fun y : Flat n => a k ((flat n).symm y))) := by
      have he : Function.support (a k : Tuples n → ℂ) =
          (flat n).toHomeomorph ⁻¹' Function.support (fun y : Flat n => a k ((flat n).symm y)) := by
        ext x
        change a k x ≠ 0 ↔ a k ((flat n).symm (flat n x)) ≠ 0
        rw [ContinuousLinearEquiv.symm_apply_apply]
      rw [tsupport,he,← (flat n).toHomeomorph.preimage_closure]
      rfl
    rw [hh,hfs]
    intro x hx
    have hc : r k < ε := by
      dsimp only [r]
      apply (div_lt_iff₀ (by positivity)).2
      nlinarith [show 0 ≤ (k:ℝ) by positivity]
    have hu : flat n x ∈ U := hεS (Metric.closedBall_subset_ball hc hx)
    simpa [U] using hu
  · intro k y
    rw [hfa,Complex.ofReal_re]
    exact (f k).nonneg_normed y
  · intro k y
    rw [hfa,Complex.ofReal_im (r := (f k).normed volume y)]
  · intro k
    simp_rw [hfa, Complex.ofReal_re]
    exact (f k).integral_normed

/-- The Mathlib peak-function theorem on a compact neighbourhood
applies to arbitrary independent regulators: eventually their full mass
lies in that neighbourhood, and their values vanish off any smaller
neighbourhood. No same-regulator substitution is used. -/
theorem shrinking_kernel_evaluation {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsLocallyFiniteMeasure μ]
    {I : Type*} {l : Filter I} {x : E}
    (u : I → E → ℝ) (g : E → ℂ) (hg : Continuous g)
    (hu : ∀ i, Integrable (u i) μ) (hpos : ∀ i y, 0 ≤ u i y)
    (hmass : ∀ i, ∫ y, u i y ∂μ = 1)
    (hs : ∀ ε > 0, ∀ᶠ i in l, Function.support (u i) ⊆ Metric.ball x ε) :
    Tendsto (fun i => ∫ y, u i y • g y ∂μ) l (𝓝 (g x)) := by
  let S := Metric.closedBall x 1
  have hS : IsCompact S := isCompact_closedBall _ _
  have hSM : MeasurableSet S := hS.isClosed.measurableSet
  have hL : ∀ᶠ i in l, Function.support (u i) ⊆ S :=
    (hs 1 zero_lt_one).mono fun i hi => hi.trans Metric.ball_subset_closedBall
  have hZ (i : I) (hi : Function.support (u i) ⊆ S) (y : E) (hy : y ∉ S) :
      u i y = 0 := by
    by_contra hn
    exact hy (hi hn)
  have hM : Tendsto (fun i => ∫ y in S, u i y ∂μ) l (𝓝 1) := by
    refine tendsto_const_nhds.congr' (hL.mono fun i hi => ?_)
    change (1:ℝ) = ∫ y in S, u i y ∂μ
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (hZ i hi),hmass]
  have hAway (U : Set E) (hU : IsOpen U) (hx : x ∈ U) :
      TendstoUniformlyOn u 0 l (S \ U) := by
    obtain ⟨r,hr,hR⟩ := Metric.isOpen_iff.mp hU x hx
    apply Metric.tendstoUniformlyOn_iff.2
    intro ε hε
    filter_upwards [hs r hr] with i hi y hy
    have h0 : u i y = 0 := by
      by_contra hn
      exact hy.2 (hR (hi hn))
    simpa [h0] using hε
  have hLim := tendsto_setIntegral_peak_smul_of_integrableOn_of_tendsto
    (μ := μ) (g := g) (φ := u) (a := g x) (x₀ := x) hSM hSM
    Subset.rfl self_mem_nhdsWithin (ne_of_lt hS.measure_lt_top)
    (Eventually.of_forall fun i y _ => hpos i y) hAway hM
    (Eventually.of_forall fun i => (hu i).aestronglyMeasurable.restrict)
    (hg.continuousOn.integrableOn_compact hS) hg.continuousAt.continuousWithinAt
  refine hLim.congr' (hL.mono fun i hi => ?_)
  exact setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => by rw [hZ i hi y hy,zero_smul])

def gluedPoint {m n : ℕ} (x : Tuples m) (y : Tuples n) : Tuples (m+n) :=
  (joined (m := m) (n := n)).symm (WithLp.toLp 2 (flat m x,flat n y))

theorem gluedPoint_left_eval {m n : ℕ} (x : Tuples m) (y : Tuples n) (i : Fin m) :
    gluedPoint x y (Fin.castAdd n i)=timeFlip (x i.rev) := by
  change Fin.append (fun k => timeFlip ((flat m).symm (flat m x) k.rev))
    ((flat n).symm (flat n y)) (Fin.castAdd n i) = _
  rw [Fin.append_left,ContinuousLinearEquiv.symm_apply_apply]

theorem gluedPoint_right_eval {m n : ℕ} (x : Tuples m) (y : Tuples n) (i : Fin n) :
    gluedPoint x y (Fin.natAdd m i)=y i := by
  change Fin.append (fun k => timeFlip ((flat m).symm (flat m x) k.rev))
    ((flat n).symm (flat n y)) (Fin.natAdd m i) = _
  rw [Fin.append_right,ContinuousLinearEquiv.symm_apply_apply]

theorem gluedPoint_chronological {m n : ℕ} {x : Tuples m} {y : Tuples n}
    (hx : PositiveTimeChamber x) (hy : PositiveTimeChamber y) :
    StrictMono (fun i => gluedPoint x y i 0) := by
  intro i j
  refine Fin.addCases ?_ ?_ i
  · intro i
    refine Fin.addCases ?_ ?_ j
    · intro j hij
      change (gluedPoint x y (Fin.castAdd n i)) 0 < (gluedPoint x y (Fin.castAdd n j)) 0
      rw [gluedPoint_left_eval,gluedPoint_left_eval]
      simp only [timeFlip_apply, eq_self, ite_true, neg_lt_neg_iff]
      have hij' : i < j := show i.val < j.val from hij
      exact hx.2 (Fin.rev_lt_rev.2 hij')
    · intro j _
      change (gluedPoint x y (Fin.castAdd n i)) 0 < (gluedPoint x y (Fin.natAdd m j)) 0
      rw [gluedPoint_left_eval,gluedPoint_right_eval]
      simp only [timeFlip_apply, eq_self, ite_true]
      exact (neg_lt_zero.mpr (hx.1 i.rev)).trans (hy.1 j)
  · intro i
    refine Fin.addCases ?_ ?_ j
    · intro j hij
      have hh : (Fin.castAdd n j).val < (Fin.natAdd m i).val := by
        have := j.isLt
        change j.val < m+i.val
        omega
      have hhi : (Fin.natAdd m i).val < (Fin.castAdd n j).val := hij
      omega
    · intro j hij
      change (gluedPoint x y (Fin.natAdd m i)) 0 < (gluedPoint x y (Fin.natAdd m j)) 0
      rw [gluedPoint_right_eval,gluedPoint_right_eval]
      apply hy.2
      have hi : m+i.val < m+j.val := hij
      exact show i.val < j.val by omega

/-- Actual normalized reflected tensor distinguished from a point field. -/
def realCutKernel {m n : ℕ} (a : Test m) (b : Test n) (z : Flat (m+n)) : ℝ :=
  (a (cutL ((flat (m+n)).symm z))).re * (b (cutR ((flat (m+n)).symm z))).re

private theorem prodLp_norm_le_add {A B : Type*} [NormedAddCommGroup A]
    [NormedAddCommGroup B] (z : WithLp 2 (A × B)) : ‖z‖ ≤ ‖z.fst‖+‖z.snd‖ := by
  have h := congrArg (fun f : AddMonoid.End (WithLp 2 (A × B)) => f z)
    (WithLp.idemFst_add_idemSnd (p := 2) (α := A) (β := B))
  change WithLp.idemFst z + WithLp.idemSnd z = z at h
  calc
    _ = ‖WithLp.idemFst z + WithLp.idemSnd z‖ := by rw [h]
    _ ≤ _ := by
      apply (norm_add_le _ _).trans_eq
      rw [WithLp.idemFst_apply,WithLp.idemSnd_apply,WithLp.norm_toLp_fst,WithLp.norm_toLp_snd]

private theorem flatGramCut_at_gluedPoint {m n : ℕ} (X : Tuples m) (Y : Tuples n) :
    flatGramCut m n (flat _ (gluedPoint X Y)) = WithLp.toLp 2 (flat m X, flat n Y) := by
  change joined ((flat _).symm (flat _ (gluedPoint X Y))) = _
  rw [ContinuousLinearEquiv.symm_apply_apply,gluedPoint,ContinuousLinearEquiv.apply_symm_apply]

theorem reflected_kernel_tsupport_radius {m n : ℕ} (X : Tuples m) (Y : Tuples n)
    (a : Test m) (b : Test n) {r s : ℝ}
    (ha : tsupport (fun x : Flat m => a ((flat m).symm x)) ⊆ Metric.closedBall (flat m X) r)
    (hb : tsupport (fun y : Flat n => b ((flat n).symm y)) ⊆ Metric.closedBall (flat n Y) s) :
    tsupport (realCutKernel a b) ⊆ Metric.closedBall (flat (m+n) (gluedPoint X Y)) (r+s) := by
  refine closure_minimal ?_ Metric.isClosed_closedBall
  intro z hz
  let q := flatGramCut m n z
  have hL : q.fst = flat m (cutL ((flat (m+n)).symm z)) := rfl
  have hR : q.snd = flat n (cutR ((flat (m+n)).symm z)) := rfl
  change (a (cutL ((flat (m+n)).symm z))).re * (b (cutR ((flat (m+n)).symm z))).re ≠ 0 at hz
  have ha' : q.fst ∈ tsupport (fun x : Flat m => a ((flat m).symm x)) := by
    apply subset_tsupport
    simp only [Function.mem_support,hL,ContinuousLinearEquiv.symm_apply_apply]
    intro h0
    exact hz (by rw [h0,Complex.zero_re,zero_mul])
  have hb' : q.snd ∈ tsupport (fun y : Flat n => b ((flat n).symm y)) := by
    apply subset_tsupport
    simp only [Function.mem_support,hR,ContinuousLinearEquiv.symm_apply_apply]
    intro h0
    exact hz (by rw [h0,Complex.zero_re,mul_zero])
  have hl := Metric.mem_closedBall.1 (ha ha')
  have hr := Metric.mem_closedBall.1 (hb hb')
  rw [Metric.mem_closedBall,dist_eq_norm,← (flatGramCut m n).norm_map, map_sub,
    flatGramCut_at_gluedPoint]
  exact (prodLp_norm_le_add _).trans (add_le_add
    (by convert hl using 1; rw [dist_eq_norm]; rfl)
    (by convert hr using 1; rw [dist_eq_norm]; rfl))

/-- Actual mixed-regulator limit with independent rates for the two point
states, in the original flat-volume normalization. -/
theorem reflected_kernel_integral_tendsto {m n : ℕ} (X : Tuples m) (Y : Tuples n)
    (a : ℕ → Test m) (b : ℕ → Test n) (r s : ℕ → ℝ)
    (hr : Tendsto r atTop (𝓝 0)) (hs : Tendsto s atTop (𝓝 0))
    (ha : ∀ i, tsupport (fun x : Flat m => a i ((flat m).symm x)) ⊆ Metric.closedBall (flat m X) (r i))
    (hb : ∀ i, tsupport (fun y : Flat n => b i ((flat n).symm y)) ⊆ Metric.closedBall (flat n Y) (s i))
    (hap : ∀ i x, 0 ≤ (a i ((flat m).symm x)).re) (hbp : ∀ i y, 0 ≤ (b i ((flat n).symm y)).re)
    (haI : ∀ i, ∫ x : Flat m, (a i ((flat m).symm x)).re = 1)
    (hbI : ∀ i, ∫ y : Flat n, (b i ((flat n).symm y)).re = 1)
    (g : Flat (m+n) → ℂ) (hg : Continuous g) :
    Tendsto (fun i : ℕ × ℕ => ∫ z, (realCutKernel (a i.1) (b i.2) z) • g z) (atTop ×ˢ atTop)
      (𝓝 (g (flat (m+n) (gluedPoint X Y)))) := by
  let u (i : ℕ × ℕ) := realCutKernel (a i.1) (b i.2)
  have hL : Continuous (cutL (m := m) (n := n)) :=
    cutL_cont
  have hR : Continuous (cutR (m := m) (n := n)) :=
    cutR_cont
  have hC (i : ℕ × ℕ) : Continuous (u i) := by
    dsimp [u,realCutKernel]
    exact (Complex.continuous_re.comp ((a i.1).continuous.comp (hL.comp
      (flat _).symm.continuous))).mul (Complex.continuous_re.comp ((b i.2).continuous.comp
      (hR.comp (flat _).symm.continuous)))
  have hSupp (i : ℕ × ℕ) : HasCompactSupport (u i) :=
    (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _)
      (reflected_kernel_tsupport_radius X Y (a i.1) (b i.2) (ha i.1) (hb i.2))
  apply shrinking_kernel_evaluation u g hg
    (fun i => (hC i).integrable_of_hasCompactSupport (hSupp i))
  · intro i z
    exact mul_nonneg
      (by simpa [ContinuousLinearEquiv.symm_apply_apply] using hap i.1 (flat m (cutL ((flat _).symm z))))
      (by simpa [ContinuousLinearEquiv.symm_apply_apply] using hbp i.2 (flat n (cutR ((flat _).symm z))))
  · intro i
    let l (x : Flat m) := (a i.1 ((flat m).symm x)).re
    let r (y : Flat n) := (b i.2 ((flat n).symm y)).re
    have he := reflected_cut_mass_factorizes l r
    have hf : (fun z => u i z) =
        fun z => l (flat m (cutL ((flat (m+n)).symm z))) * r (flat n (cutR ((flat (m+n)).symm z))) := by
      funext z
      simp [u,realCutKernel,l,r]
    rw [hf,he]
    change (∫ x, l x)*(∫ y, r y) = 1
    rw [haI i.1,hbI i.2,one_mul]
  · intro ε hε
    have hlim : Tendsto (fun i : ℕ × ℕ => r i.1 + s i.2) (atTop ×ˢ atTop) (𝓝 0) := by
      simpa only [Function.comp_def,add_zero] using (hr.comp tendsto_fst).add (hs.comp tendsto_snd)
    filter_upwards [hlim.eventually (gt_mem_nhds hε)] with i hi
    exact (subset_closure.trans (reflected_kernel_tsupport_radius X Y (a i.1) (b i.2)
      (ha i.1) (hb i.2))).trans (Metric.closedBall_subset_ball hi)



/-- A positive insertion configuration, retaining the actual time chamber
and its degree. The zero-degree vacuum is available separately. -/
def PointWord := Σ n : ℕ, {x : Tuples (n+1) // PositiveTimeChamber x}

def PointWord.config (w : PointWord) : Tuples (w.1+1) := w.2.val

def cutCenter (w v : PointWord) : Flat ((w.1+1)+(v.1+1)) :=
  flat _ (gluedPoint w.config v.config)

def flatSchwinger (F : Family PUnit) (n : ℕ) : 𝓢(Flat n,ℂ) →L[ℂ] ℂ :=
  (F n (fun _ => PUnit.unit)).comp (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (flat n))

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.PointGramGeometry
namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.PointGramGeometry

private theorem reflected_pair_flat_real {m n : ℕ} (a : Test m) (b : Test n)
    (ha : ∀ u : Flat m, (a ((flat m).symm u)).im = 0)
    (hb : ∀ v : Flat n, (b ((flat n).symm v)).im = 0) (z : Flat (m+n)) :
    reflectedTestPair timeFlip a b ((flat (m+n)).symm z) = (realCutKernel a b z : ℂ) := by
  have ha' := ha (flat m (cutL ((flat (m+n)).symm z)))
  have hb' := hb (flat n (cutR ((flat (m+n)).symm z)))
  simp only [ContinuousLinearEquiv.symm_apply_apply] at ha' hb'
  rw [reflectedTestPair_apply]
  change star (a (cutL ((flat (m+n)).symm z))) * b (cutR ((flat (m+n)).symm z)) = _
  dsimp only [realCutKernel]
  rw [Complex.ofReal_mul]
  congr 1
  · apply Complex.ext <;> simp [ha']
  · apply Complex.ext <;> simp [hb']

structure PointMasks {n : ℕ} (X : Tuples n) where
  test : ℕ → Test n
  radius : ℕ → ℝ
  radiusTendsto : Tendsto radius atTop (𝓝 0)
  forward : ∀ k, PositiveOrdered (test k)
  pos : ∀ k y, 0 ≤ (test k ((flat n).symm y)).re
  real : ∀ k y, (test k ((flat n).symm y)).im = 0
  support : ∀ k, tsupport (fun y : Flat n => test k ((flat n).symm y)) ⊆
    Metric.closedBall (flat n X) (radius k)
  mass : ∀ k, ∫ y : Flat n, (test k ((flat n).symm y)).re = 1

def PointMasks.const {n : ℕ} (X : Tuples n) (hX : PositiveTimeChamber X) : PointMasks X :=
  Classical.choice (show Nonempty (PointMasks X) from by
    obtain ⟨f,r,hr,hlim,hord,hp,hre,hs,hm⟩ := normalized_positive_word_masks X hX
    exact ⟨⟨f,r,hlim,hord,hp,hre,hs,hm⟩⟩)

def shiftedPoint {n : ℕ} (X : Tuples n) (t : ℝ≥0) : Tuples n :=
  X + (fun _ => timeVector t)

theorem shiftedPoint_chamber {n : ℕ} {X : Tuples n}
    (hX : PositiveTimeChamber X) (t : ℝ≥0) : PositiveTimeChamber (shiftedPoint X t) := by
  have ht (i : Fin n) : (shiftedPoint X t i) 0 = (X i) 0 + (t : ℝ) := by
    change ((X i) 0 + (timeVector t) 0) = _
    simp
  constructor
  · intro i
    rw [ht]
    exact add_pos_of_pos_of_nonneg (hX.1 i) t.property
  · intro i j hij
    simp only [ht]
    linarith [hX.2 hij]

def PointWord.advance (w : PointWord) (t : ℝ≥0) : PointWord :=
  ⟨w.1,⟨shiftedPoint w.config t,shiftedPoint_chamber w.2.property t⟩⟩

/-- Normalize and translate the same point masks under a displacement
that preserves the forward test chamber. This includes nonnegative
time advances and all zero-time spatial displacements. -/
def PointMasks.translate {n : ℕ} {X : Tuples n} (A : PointMasks X) (a : Euclidean4)
    (hFuture : ∀ f : Test n, PositiveOrdered f → PositiveOrdered (translationTest n (-a) f)) :
    PointMasks (X+(fun _=>a)) := by
  let c : Tuples n := fun _=>a
  let d : Flat n := flat n c
  let test (k : ℕ) : Test n := translationTest n (-a) (A.test k)
  have hval (k : ℕ) (y : Flat n) : test k ((flat n).symm y) = A.test k ((flat n).symm (y-d)) := by
    change translationTest n (-a) (A.test k) ((flat n).symm y) = _
    rw [translationTest_apply,map_sub,show (flat n).symm d = c from (flat n).symm_apply_apply c]
    congr 1
  refine ⟨test,A.radius,A.radiusTendsto,fun k => hFuture (A.test k) (A.forward k),
    fun k y => hval k y ▸ A.pos k (y-d),fun k y => hval k y ▸ A.real k (y-d),?_,?_⟩
  · intro k
    apply closure_minimal _ Metric.isClosed_closedBall
    intro y hy
    have hmem : y-d ∈ Function.support (fun z : Flat n => A.test k ((flat n).symm z)) := by
      simp only [Function.mem_support, hval] at hy ⊢
      exact hy
    have hB := A.support k (subset_closure hmem)
    rw [Metric.mem_closedBall,dist_eq_norm] at hB ⊢
    convert hB using 2
    simp only [map_add]
    dsimp [c,d]
    abel
  · intro k
    change (∫ y : Flat n, (test k ((flat n).symm y)).re) = 1
    simp_rw [hval,sub_eq_add_neg]
    exact (integral_add_right_eq_self (fun z : Flat n => (A.test k ((flat n).symm z)).re) (-d)).trans (A.mass k)

def PointMasks.advance {n : ℕ} {X : Tuples n} (A : PointMasks X) (t : ℝ≥0) :
    PointMasks (shiftedPoint X t) :=
  A.translate (timeVector t) (fun _ hf=>translationTest_future t hf)

def maskVector {F : Family PUnit} (h : ReflectedOSTimeData F) {n : ℕ} {X : Tuples n}
    (A : PointMasks X) (k : ℕ) : Hilb h :=
  FormDomain.quantize (schwingerForm F h.reflected) (wordPolynomial (makeWord (A.test k) (A.forward k)))

private theorem maskVector_advance {F : Family PUnit} (h : ReflectedOSTimeData F) {n : ℕ}
    {X : Tuples n} (A : PointMasks X) (t : ℝ≥0) (k : ℕ) :
    maskVector h (A.advance t) k = intrinsicT_reflected h t (maskVector h A k) := by
  simp only [maskVector,intrinsicT_q_reflected,wordPolynomial,advancePolynomial,realizePolynomial_single,one_smul]
  rfl

/-- The canonical configuration states are independent of the two
independently chosen real compact approximate identities used at the cut. -/
theorem actual_mask_pair_tendsto {F : Family PUnit} (h : ReflectedOSTimeData F)
    (K : PointWord → PointWord → ℂ) (w v : PointWord)
    (U : Set (Flat ((w.1+1)+(v.1+1)))) (g : Flat ((w.1+1)+(v.1+1)) → ℂ)
    (hU : IsOpen U) (hcen : cutCenter w v ∈ U) (hg : Continuous g) (hK : g (cutCenter w v) = K w v)
    (hRep : ∀ f : 𝓢(Flat ((w.1+1)+(v.1+1)),ℂ),
      tsupport (f : Flat ((w.1+1)+(v.1+1)) → ℂ) ⊆ U →
      flatSchwinger F _ f = ∫ z, g z * f z)
    (a : PointMasks w.config) (b : PointMasks v.config) :
    Tendsto (fun i : ℕ × ℕ => inner ℂ (maskVector h a i.1) (maskVector h b i.2))
      (atTop ×ˢ atTop) (𝓝 (K w v)) := by
  let m := w.1+1
  let n := v.1+1
  have hA := reflected_kernel_integral_tendsto w.config v.config a.test b.test a.radius b.radius
    a.radiusTendsto b.radiusTendsto a.support b.support a.pos b.pos a.mass b.mass g hg
  rw [show g (flat (m+n) (gluedPoint w.config v.config)) = K w v from hK] at hA
  refine hA.congr' ?_
  obtain ⟨ε,hε,hεU⟩ := Metric.isOpen_iff.1 hU _ hcen
  have hRad : Tendsto (fun i : ℕ × ℕ => a.radius i.1 + b.radius i.2) (atTop ×ˢ atTop) (𝓝 0) := by
    simpa only [Function.comp_def,add_zero] using
      (a.radiusTendsto.comp tendsto_fst).add (b.radiusTendsto.comp tendsto_snd)
  filter_upwards [hRad.eventually (gt_mem_nhds hε)] with i hi
  let P := reflectedTestPair timeFlip (a.test i.1) (b.test i.2)
  let f := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (flat (m+n)).symm P
  have hf (z : Flat (m+n)) : f z = (realCutKernel (a.test i.1) (b.test i.2) z : ℂ) :=
    reflected_pair_flat_real _ _ (a.real i.1) (b.real i.2) z
  have hs : tsupport (f : Flat (m+n) → ℂ) ⊆ U := by
    have he : Function.support (f : Flat (m+n) → ℂ) =
        Function.support (realCutKernel (a.test i.1) (b.test i.2)) := by
      ext z
      simp only [Function.mem_support,hf,Complex.ofReal_ne_zero]
    exact (closure_mono he.le).trans
      ((reflected_kernel_tsupport_radius w.config v.config _ _ (a.support _) (b.support _)).trans
        ((Metric.closedBall_subset_ball hi).trans hεU))
  have hD : flatSchwinger F (m+n) f = F (m+n) (fun _ => PUnit.unit) P := by
    change F (m+n) (fun _ => PUnit.unit) (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (flat _) f) = _
    congr 1
  change (∫ z, realCutKernel (a.test i.1) (b.test i.2) z • g z) =
    inner ℂ (maskVector h a i.1) (maskVector h b i.2)
  dsimp only [maskVector]
  rw [quantize_word_pair h,← hD,hRep f hs]
  apply integral_congr_ae
  filter_upwards [] with z
  rw [hf, Complex.real_smul]
  exact mul_comm _ _

/-- The real-time Euclidean semigroup shifts the right physical point
configuration itself, not an auxiliary coefficient germ. -/
theorem realize_advance_covariant_point_states {F : Family PUnit} (h : ReflectedOSTimeData F)
    (K : PointWord → PointWord → ℂ)
    (hGerm : ∀ w v : PointWord, ∃ (U : Set (Flat ((w.1+1)+(v.1+1))))
      (g : Flat ((w.1+1)+(v.1+1)) → ℂ), IsOpen U ∧ cutCenter w v ∈ U ∧
      Continuous g ∧ g (cutCenter w v) = K w v ∧
      ∀ f : 𝓢(Flat ((w.1+1)+(v.1+1)),ℂ), tsupport (f : Flat ((w.1+1)+(v.1+1)) → ℂ) ⊆ U →
        flatSchwinger F _ f = ∫ z, g z*f z) :
    ∃ V : PointWord → Hilb h, (∀ w v, inner ℂ (V w) (V v) = K w v) ∧
      (∀ w (B : PointMasks w.config), Tendsto (maskVector h B) atTop (𝓝 (V w))) ∧
      ∀ (w : PointWord) (t : ℝ≥0), intrinsicT_reflected h t (V w) = V (w.advance t) := by
  let A (w : PointWord) := PointMasks.const w.config w.2.property
  have hA (w v : PointWord) (a : PointMasks w.config) (b : PointMasks v.config) :
      Tendsto (fun i : ℕ × ℕ => inner ℂ (maskVector h a i.1) (maskVector h b i.2))
        (atTop ×ˢ atTop) (𝓝 (K w v)) := by
    obtain ⟨U,g,hU,hX,hg,hgK,hRep⟩ := hGerm w v
    exact actual_mask_pair_tendsto h K w v U g hU hX hg hgK hRep a b
  obtain ⟨V,hV,hG⟩ := TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.BoundaryGram.realize_boundary_gram
    (l := atTop) (fun w k => maskVector h (A w) k) K (fun w v => hA w v (A w) (A v))
  have hAll (w : PointWord) (B : PointMasks w.config) :
      Tendsto (maskVector h B) atTop (𝓝 (V w)) := by
    obtain ⟨v,hB⟩ := BoundaryGram.has_norm_limit_of_double_gram
      (maskVector h B) (K w w) (hA w w B B)
    have hlim {u z : Hilb h} (C D : PointMasks w.config)
        (hC : Tendsto (maskVector h C) atTop (𝓝 u)) (hD : Tendsto (maskVector h D) atTop (𝓝 z)) :
        inner ℂ u z = K w w :=
      tendsto_nhds_unique ((hC.comp tendsto_fst).inner (hD.comp tendsto_snd)) (hA w w C D)
    have hh : inner ℂ (v-V w) (v-V w) = 0 := by
      rw [inner_sub_left,inner_sub_right,inner_sub_right,hlim B B hB hB,
        hlim B (A w) hB (hV w),hlim (A w) B (hV w) hB,hG w w,sub_self]
    have he : v = V w := sub_eq_zero.mp (inner_self_eq_zero.mp hh)
    rwa [he] at hB
  refine ⟨V,hG,hAll,fun w t => ?_⟩
  let w' := w.advance t
  let B : PointMasks w'.config := (A w).advance t
  have ht : Tendsto (maskVector h B) atTop (𝓝 (intrinsicT_reflected h t (V w))) := by
    have hT := ((intrinsicT_reflected h t).continuous.tendsto (V w)).comp (hV w)
    refine hT.congr (fun k => ?_)
    exact (maskVector_advance h (A w) t k).symm
  exact tendsto_nhds_unique ht (hAll w' B)

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.PointGramGeometry


namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.PointGramGeometry

/-- The genuine native mixed reflected point states have the unique chosen A0
density as their Gram kernel, with the exact OS time advance. -/
theorem corrected_OS_advance_covariant_real_point_states {F : ScalarFamily} (h : ScalarOSAnalyticInput F) :
    ∃ V : PointWord → FormDomain.PhysicalHilbert (schwingerForm F h.reflected),
      (∀ w v, inner ℂ (V w) (V v) =
        correctedPhysicalDensity h ((w.1+1)+(v.1+1)) (gluedPoint w.config v.config)) ∧
      (∀ w (B : PointMasks w.config), Tendsto (maskVector h.reflectedTimeData B) atTop (𝓝 (V w))) ∧
      ∀ w t, intrinsicT_reflected h.reflectedTimeData t (V w) = V (w.advance t) := by
  let K (w v : PointWord) := correctedPhysicalDensity h ((w.1+1)+(v.1+1)) (gluedPoint w.config v.config)
  have hGerm (w v : PointWord) : ∃ (A : Set (Flat ((w.1+1)+(v.1+1))))
      (b : Flat ((w.1+1)+(v.1+1)) → ℂ), IsOpen A ∧ cutCenter w v ∈ A ∧
      Continuous b ∧ b (cutCenter w v) = K w v ∧
      ∀ f : 𝓢(Flat ((w.1+1)+(v.1+1)),ℂ), tsupport (f : Flat ((w.1+1)+(v.1+1)) → ℂ) ⊆ A →
        flatSchwinger F _ f = ∫ z, b z * f z := by
    let n := (w.1+1)+(v.1+1)
    let X := gluedPoint w.config v.config
    let y := canonicalAbsoluteCoords n X
    have hy : strictChronological ((canonicalAbsoluteCoords n).symm y) := by
      dsimp only [y]
      rw [ContinuousLinearEquiv.symm_apply_apply]
      exact gluedPoint_chronological w.2.property v.2.property
    obtain ⟨U,g,hU,hX,hG,_,hEval⟩ := canonical_OS_analytic_germ h (show 0<n by dsimp [n]; omega) y hy
    have hEq := canonicalRealDensity_eq_local h hU hG.continuousOn hEval
    let E : Flat n ≃ₗᵢ[ℝ] Eucl (n*4) := cutCoordIsometry n
    let b : Flat n → ℂ := g ∘ E
    refine ⟨E ⁻¹' U,b,hU.preimage E.continuous,hX,hG.comp E.continuous,?_,fun f hf => ?_⟩
    · change g y = canonicalRealDensity h n y
      exact (hEq ⟨hy,hX⟩).symm
    let φ := affinePull E.symm.toContinuousLinearEquiv 0 f
    have hφ (y : Eucl (n*4)) : φ y = f (E.symm y) := by
      simp only [φ,affinePull_apply, LinearIsometryEquiv.coe_toContinuousLinearEquiv,add_zero]
    have hS : tsupport (φ : Eucl (n*4) → ℂ) ⊆ U := by
      rw [affinePull_tsupport]
      intro y hy
      have hy' : E.symm y ∈ tsupport (f : Flat n → ℂ) := by
        simpa only [mem_preimage,LinearIsometryEquiv.coe_toContinuousLinearEquiv,add_zero] using hy
      have he := hf hy'
      change E (E.symm y) ∈ U at he
      rwa [LinearIsometryEquiv.apply_symm_apply] at he
    have he : canonicalAbsoluteDistribution F n φ = flatSchwinger F n f := by
      change F n _ (affinePull (canonicalAbsoluteCoords n) 0 φ) =
        F n _ (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (flat n) f)
      congr 1
      ext y
      rw [affinePull_apply,add_zero,hφ,SchwartzMap.compCLMOfContinuousLinearEquiv_apply]
      change f (E.symm (E (flat n y))) = f (flat n y)
      rw [LinearIsometryEquiv.symm_apply_apply]
    rw [← he,hEval φ hS]
    refine ((E.measurePreserving.integral_comp E.toHomeomorph.measurableEmbedding
      (fun y => g y * φ y)).symm).trans ?_
    congr 1
    funext z
    rw [hφ,LinearIsometryEquiv.symm_apply_apply]
    rfl
  exact realize_advance_covariant_point_states h.reflectedTimeData K hGerm

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.PointGramGeometry
