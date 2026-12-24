module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.SchwingerPhysicalCut
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.SchwingerOSII
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Complex.Liouville

@[expose] public section

set_option autoImplicit false

/-! Uniqueness, weakly holomorphic distribution-valued charts, and Cauchy's
estimate for the intrinsic Schwinger central gap. -/

noncomputable section

open Filter Set FourierTransform
open TruthMines.Core.OperatorTheory.OsterwalderSchrader
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.ComplexTime
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut.Wick
open scoped FourierTransform SchwartzMap NNReal Topology

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut

open TruthMines.Core.OperatorTheory.OsterwalderSchrader.ComplexTime

/-- Independence of every auxiliary cut mask and periodization cell, and
the scalar identity needed to glue the physical extension charts. -/
theorem eqOn_openHalf_of_eq_positive {F G : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F openHalf) (hG : DifferentiableOn ℂ G openHalf)
    (h : ∀ t : ℝ, 0 < t → F (t : ℂ) = G (t : ℂ)) :
    EqOn F G openHalf := by
  have hov : IsOpen openHalf := isOpen_lt continuous_const Complex.continuous_re
  have hconv : Convex ℝ openHalf := (convex_Ioi (0:ℝ)).linear_preimage Complex.reCLM.toLinearMap
  refine (hF.analyticOnNhd hov).eqOn_of_preconnected_of_mem_closure
    (hG.analyticOnNhd hov) hconv.isPreconnected (z₀ := (1:ℂ)) (by simp [openHalf]) ?_
  let s (n : ℕ) : ℝ := 1/(n+1)
  have hS : Tendsto s atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let r (n : ℕ) : ℂ := ((1+s n:ℝ):ℂ)
  have hR : Tendsto r atTop (𝓝 1) := by
    have hr : Tendsto (fun n => (1:ℝ)+s n) atTop (𝓝 (1+0)) := tendsto_const_nhds.add hS
    have hc : Tendsto (Complex.ofReal ∘ fun n => (1:ℝ)+s n) atTop (𝓝 (1:ℂ)) := by
      simpa only [add_zero, Complex.ofReal_one] using (Complex.continuous_ofReal.tendsto (1+0:ℝ)).comp hr
    exact hc.congr' (Eventually.of_forall fun _ => rfl)
  apply mem_closure_of_tendsto hR
  apply Eventually.of_forall
  intro n
  have hs0 : 0 < s n := by dsimp [s]; positivity
  refine ⟨h _ (by linarith), ?_⟩
  intro hn
  have hh : 1+s n = 1 := by
    simpa only [Set.mem_singleton_iff,r,Complex.ofReal_re,Complex.one_re] using congrArg Complex.re (Set.mem_singleton_iff.mp hn)
  linarith


open TruthMines.Core.OperatorTheory.OsterwalderSchrader.ComplexTime

private theorem openHalf_subset_closedHalf : openHalf ⊆ closedHalf := by
  intro z hz
  change 0 ≤ z.re
  exact (show 0 < z.re from hz).le

private theorem eqOn_closedHalf_of_eq_positive {F G : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F openHalf) (hG : DifferentiableOn ℂ G openHalf)
    (hFc : ContinuousOn F closedHalf) (hGc : ContinuousOn G closedHalf)
    (h : ∀ t : ℝ, 0 < t → F (t : ℂ) = G (t : ℂ)) :
    EqOn F G closedHalf :=
  (eqOn_openHalf_of_eq_positive hF hG h).of_subset_closure hFc hGc
    openHalf_subset_closedHalf
    (show closedHalf ⊆ closure openHalf by rw [show closure openHalf = closedHalf from
      Complex.closure_setOfPred_lt_re 0])

theorem cauchy_derivative_real_cut_center {H : ℂ → ℂ} (hH : DifferentiableOn ℂ H openHalf)
    {r t M : ℝ} (hr : 0 < r) (hrt : r < t) (hM : ∀ z ∈ closedHalf, ‖H z‖ ≤ M)
    (p : ℕ) :
    ‖iteratedDeriv p H (t:ℂ)‖ ≤ p.factorial*M/r^p := by
  have hc : Metric.closedBall (t:ℂ) r ⊆ openHalf := by
    intro z hz
    have hdist : ‖z-(t:ℂ)‖ ≤ r := by simpa only [Metric.mem_closedBall, dist_eq_norm] using hz
    have hre := (abs_le.mp ((Complex.abs_re_le_norm (z-(t:ℂ))).trans hdist)).1
    rw [Complex.sub_re,Complex.ofReal_re] at hre
    change 0 < z.re
    linarith
  apply Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le p hr (hH.diffContOnCl_ball hc)
  intro z hz
  apply hM z
  change 0 ≤ z.re
  exact (show 0 < z.re from hc (Metric.sphere_subset_closedBall hz)).le



/-- The submodule counterpart of `SchwartzIntegration.SupportedTests`:
the genuine closed fixed-support Schwartz tests of a physical chart. -/
def cutTests {m n : ℕ} (K : Set (Tuples (m+n))) (hK : IsClosed K) :
    Submodule ℂ (Test (m+n)) where
  carrier := {f | tsupport (f : Tuples (m+n) → ℂ) ⊆ K}
  zero_mem' := by
    apply closure_minimal ?_ hK
    simp
  add_mem' {a b} ha hb := by
    apply closure_minimal ?_ hK
    intro x hx
    by_contra hk
    have h₁ : a x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hk (ha h))
    have h₂ : b x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hk (hb h))
    exact hx (by change a x+b x=0; rw [h₁,h₂,add_zero])
  smul_mem' c x hx := by
    apply closure_minimal ?_ hK
    intro t ht
    by_contra hnot
    have h0 : x t = 0 := image_eq_zero_of_notMem_tsupport (fun hb => hnot (hx hb))
    exact ht (by change c • x t = 0; rw [h0,smul_zero])

theorem cutCost_continuous {d : ℕ} (p : ℕ) :
    Continuous (fun f : 𝓢(Eucl d,ℂ) => weightedTorusCost f p) := by
  have hq (k : ℕ) :
      Continuous (fun f : 𝓢(Eucl d,ℂ) => SchwartzMap.seminorm ℂ k 0 f) :=
    (schwartz_withSeminorms ℂ (Eucl d) ℂ).continuous_seminorm (k,0)
  have hFourier : Continuous (fun f : 𝓢(Eucl d,ℂ) => 𝓕 f) := continuous_fourier
  unfold weightedTorusCost
  exact continuous_const.mul (((hq 0).comp hFourier).add ((hq _).comp hFourier))

theorem cutCost_zero {d : ℕ} (p : ℕ) : weightedTorusCost (0 : 𝓢(Eucl d,ℂ)) p = 0 := by
  simp [weightedTorusCost]

/-- A weakly holomorphic continuous-linear distribution family on a fixed
physical cut, with the exact original real representative. Linearity is
not assumed of arbitrary choices of scalar holomorphic continuations;
it follows by uniqueness and the real cut identity. -/
theorem continuous_linear_analytic_cut {F : Family PUnit} (h : ReflectedOSTimeData F)
    {m n : ℕ} (K : Set (Tuples (m+n))) (hK : IsCompact K)
    (hKU : ∀ x ∈ K, PositiveTimeChamber (cutL x) ∧ PositiveTimeChamber (cutR x)) :
    ∃ (p : ℕ) (C : ℝ), 0 ≤ C ∧
      ∃ A : Test (m+n) →L[ℂ] 𝓢(Eucl ((m+n)*4),ℂ),
      ∃ B : (z : ℂ) → (cutTests (m := m) (n := n) K hK.isClosed →L[ℂ] ℂ),
        (∀ φ, DifferentiableOn ℂ (fun z => B z φ) openHalf) ∧
        (∀ φ, ContinuousOn (fun z => B z φ) closedHalf) ∧
        (∀ (t : ℝ≥0) φ,
          B (realComplex t) φ = F (m+n) (fun _ => PUnit.unit) (jointAdvance m n t φ.val)) ∧
        (∀ z ∈ closedHalf, ∀ φ, ‖B z φ‖ ≤ C * weightedTorusCost (A φ.val) p) := by
  classical
  obtain ⟨p,C,hC,A,hA⟩ := compact_physical_gap_uniform h K hK hKU
  let U : Submodule ℂ (Test (m+n)) := cutTests (m := m) (n := n) K hK.isClosed
  choose H hHol hCont hReal hBound using fun φ : U => hA φ.val (show tsupport (φ.val : Tuples (m+n) → ℂ) ⊆ K from φ.property)
  let T (t : ℝ≥0) : Test (m+n) →L[ℂ] ℂ :=
    (F (m+n) (fun _ => PUnit.unit)).comp (jointAdvance m n t)
  have h_add (φ ψ : U) (z : ℂ) (hz : z ∈ closedHalf) :
      H (φ+ψ) z = H φ z + H ψ z := by
    apply eqOn_closedHalf_of_eq_positive (hHol (φ+ψ)) ((hHol φ).add (hHol ψ))
      (hCont (φ+ψ)) ((hCont φ).add (hCont ψ)) _ hz
    intro t ht
    let s : ℝ≥0 := ⟨t,ht.le⟩
    change H (φ+ψ) (realComplex s) = H φ (realComplex s)+H ψ (realComplex s)
    rw [hReal,hReal,hReal]
    change T s (φ.val+ψ.val) = T s φ.val+T s ψ.val
    exact map_add (T s) _ _
  have h_smul (c : ℂ) (φ : U) (z : ℂ) (hz : z ∈ closedHalf) :
      H (c • φ) z = c • H φ z := by
    apply eqOn_closedHalf_of_eq_positive (hHol (c • φ)) ((hHol φ).const_smul c)
      (hCont (c • φ)) ((hCont φ).const_smul c) _ hz
    intro t ht
    let s : ℝ≥0 := ⟨t,ht.le⟩
    change H (c • φ) (realComplex s) = c • H φ (realComplex s)
    rw [hReal,hReal]
    change T s (c • φ.val) = c • T s φ.val
    exact map_smul (T s) _ _
  let L (z : ℂ) : U →ₗ[ℂ] ℂ :=
    if hz : z ∈ closedHalf then
      { toFun := fun φ => H φ z
        map_add' := fun φ ψ => h_add φ ψ z hz
        map_smul' := fun c φ => h_smul c φ z hz }
    else 0
  have L_eq (z : ℂ) (hz : z ∈ closedHalf) (φ : U) : L z φ = H φ z := by
    simp [L,hz]
  let Lc (z : ℂ) : U →L[ℂ] ℂ :=
    ⟨L z, by
      by_cases hz : z ∈ closedHalf
      · apply continuous_of_tendsto_nhds_zero (L z).toAddMonoidHom
        apply Metric.tendsto_nhds.2
        intro ε hε
        have hcost : Continuous (fun φ : U => C*weightedTorusCost (A φ.val) p) :=
          continuous_const.mul ((cutCost_continuous p).comp (A.continuous.comp continuous_subtype_val))
        have ht : Tendsto (fun φ : U => C*weightedTorusCost (A φ.val) p) (𝓝 (0 : U)) (𝓝 0) := by
          simpa only [Submodule.coe_zero,map_zero,cutCost_zero,mul_zero] using hcost.tendsto (0:U)
        filter_upwards [ht.eventually (Iio_mem_nhds hε)] with φ hφ
        change dist (L z φ) 0 < ε
        rw [dist_zero_right,L_eq z hz]
        exact (hBound φ z hz).trans_lt hφ
      · change Continuous (L z)
        rw [show L z = 0 by simp [L,hz]]
        exact continuous_const⟩
  refine ⟨p,C,hC,A,Lc,?_,?_,?_,?_⟩
  · intro φ
    exact (hHol φ).congr (fun z hz => L_eq z (openHalf_subset_closedHalf hz) φ)
  · intro φ
    exact (hCont φ).congr (fun z hz => L_eq z hz φ)
  · intro t φ
    have hz : realComplex t ∈ closedHalf := t.property
    change L (realComplex t) φ = _
    rw [L_eq _ hz, hReal]
  · intro z hz φ
    change ‖L z φ‖ ≤ _
    rw [L_eq z hz]
    exact hBound φ z hz


/-- The central-gap continuation of corrected scalar OS data for an
arbitrary compact joint Schwartz cut. The full compact-support
subspace has a continuous linear family of tested holomorphic
extensions; the Cauchy bounds are uniform in a fixed Schwartz
seminorm on the original tests. No analyticity of the input
Schwinger distributions is assumed. -/
theorem corrected_OS_compact_cut {F : ScalarFamily} (h : ScalarOSAnalyticInput F)
    {m n : ℕ} (K : Set (Tuples (m+n))) (hK : IsCompact K)
    (hKU : ∀ x ∈ K, PositiveTimeChamber (cutL x) ∧ PositiveTimeChamber (cutR x)) :
    ∃ (p : ℕ) (C : ℝ), 0 ≤ C ∧
      ∃ A : Test (m+n) →L[ℂ] 𝓢(Eucl ((m+n)*4),ℂ),
      ∃ B : (z : ℂ) → (cutTests (m := m) (n := n) K hK.isClosed →L[ℂ] ℂ),
        (∀ φ, DifferentiableOn ℂ (fun z => B z φ) openHalf) ∧
        (∀ φ, ContinuousOn (fun z => B z φ) closedHalf) ∧
        (∀ (t : ℝ≥0) φ,
          B (realComplex t) φ = F (m+n) (fun _ => PUnit.unit) (jointAdvance m n t φ.val)) ∧
        (∀ z ∈ closedHalf, ∀ φ, ‖B z φ‖ ≤ C * weightedTorusCost (A φ.val) p) ∧
        (∀ φ (t r : ℝ), 0 < r → r < t → ∀ j : ℕ,
          ‖iteratedDeriv j (fun z => B z φ) (t:ℂ)‖ ≤
            j.factorial * (C * weightedTorusCost (A φ.val) p) / r^j) := by
  obtain ⟨p,C,hC,A,B,hHol,hCont,hReal,hBound⟩ :=
    continuous_linear_analytic_cut h.reflectedTimeData K hK hKU
  exact ⟨p,C,hC,A,B,hHol,hCont,hReal,hBound,
    fun φ _ _ hp hlt j=>cauchy_derivative_real_cut_center (hHol φ) hp hlt
      (fun z hz=>hBound z hz φ) j⟩

/-- A real advance of a compact reflected cut is still collision-flat:
both chronological blocks remain strict and lie on opposite sides of the
reflection plane. This is why the continued real trace does not depend
on the ambient values at contact terms. -/
theorem jointAdvance_collisionFlat {m n : ℕ} {K : Set (Tuples (m+n))}
    (hK : IsClosed K)
    (hKU : ∀ x ∈ K, PositiveTimeChamber (cutL x) ∧ PositiveTimeChamber (cutR x))
    (φ : cutTests (m := m) (n := n) K hK) (t : ℝ≥0) :
    CollisionFlat (jointAdvance m n t φ.val) := by
  intro x hx
  let c := shiftSecondBlock m n (t : ℝ)
  let y := x-c
  have hy : y ∉ tsupport (φ.val : Tuples (m+n) → ℂ) := by
    intro hs
    obtain ⟨hL,hR⟩ := hKU y (φ.property hs)
    have hLe : cutL x = cutL y := by
      funext i
      simp [cutL,y,c,shiftSecondBlock]
    have hRt (j : Fin n) : (cutR y j) 0 = (cutR x j) 0 - (t : ℝ) := by
      simp [cutR,y,c,shiftSecondBlock]
    have hRx : PositiveTimeChamber (cutR x) := by
      refine ⟨fun j => ?_, fun i j hij => ?_⟩
      · have h := hR.1 j
        rw [hRt] at h
        exact lt_of_le_of_lt t.property (sub_pos.mp h)
      · have h := hR.2 hij
        change (cutR y i) 0 < (cutR y j) 0 at h
        rw [hRt,hRt] at h
        change (cutR x i) 0 < (cutR x j) 0
        linarith
    have hLx : PositiveTimeChamber (cutL x) := hLe.symm ▸ hL
    exact collisionFree_reflected_chambers hLx hRx hx
  have e : (jointAdvance m n t φ.val : Tuples (m+n) → ℂ) =
      fun z => φ.val (z-c) := by
    funext z
    rw [jointAdvance,TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.suffixTranslation,
      SchwartzMap.compSubConstCLM_apply]
    rfl
  rw [e]
  refine ⟨image_eq_zero_of_notMem_tsupport hy, fun r => ?_⟩
  rw [iteratedFDeriv_comp_sub]
  apply image_eq_zero_of_notMem_tsupport
  intro h
  exact hy (tsupport_iteratedFDeriv_subset r h)

/-- OS I section 4.1, equations (4.10)–(4.11), with OS II's corrected
collision-flat domain: arbitrary compact joint Schwartz cuts have
continuous-linear, weakly holomorphic right-half-plane extensions of
their actual advanced Euclidean distribution, including Cauchy bounds.
Hahn–Banach and the native reflected semigroup are constructed, not
assumed; the real trace uses only the original data. -/
theorem primitive_OS_compact_cut {S : FlatScalarFamily} (h : FlatScalarOSAnalyticInput S)
    {m n : ℕ} (K : Set (Tuples (m+n))) (hK : IsCompact K)
    (hKU : ∀ x ∈ K, PositiveTimeChamber (cutL x) ∧ PositiveTimeChamber (cutR x)) :
    ∃ (p : ℕ) (C : ℝ), 0 ≤ C ∧
      ∃ A : Test (m+n) →L[ℂ] 𝓢(Eucl ((m+n)*4),ℂ),
      ∃ B : (z : ℂ) → (cutTests (m := m) (n := n) K hK.isClosed →L[ℂ] ℂ),
        (∀ φ, DifferentiableOn ℂ (fun z => B z φ) openHalf) ∧
        (∀ φ, ContinuousOn (fun z => B z φ) closedHalf) ∧
        (∀ (t : ℝ≥0) φ,
          B (realComplex t) φ = S (m+n)
            ⟨jointAdvance m n t φ.val,jointAdvance_collisionFlat hK.isClosed hKU φ t⟩) ∧
        (∀ z ∈ closedHalf, ∀ φ, ‖B z φ‖ ≤ C * weightedTorusCost (A φ.val) p) ∧
        (∀ φ (t r : ℝ), 0 < r → r < t → ∀ j : ℕ,
          ‖iteratedDeriv j (fun z => B z φ) (t:ℂ)‖ ≤
            j.factorial * (C * weightedTorusCost (A φ.val) p) / r^j) ∧
        (∀ B' : (z : ℂ) → (cutTests (m := m) (n := n) K hK.isClosed →L[ℂ] ℂ),
          (∀ φ, DifferentiableOn ℂ (fun z => B' z φ) openHalf) →
          (∀ φ, ContinuousOn (fun z => B' z φ) closedHalf) →
          (∀ (t : ℝ≥0) φ, B' (realComplex t) φ = S (m+n)
            ⟨jointAdvance m n t φ.val,jointAdvance_collisionFlat hK.isClosed hKU φ t⟩) →
          ∀ z ∈ closedHalf, B' z = B z) := by
  obtain ⟨F,hExt,hF⟩ := h.exists_tempered_extension
  obtain ⟨p,C,hC,A,B,hHol,hCont,hReal,hBound,hCauchy⟩ :=
    corrected_OS_compact_cut hF K hK hKU
  have hRaw (t : ℝ≥0) (φ : cutTests (m := m) (n := n) K hK.isClosed) :
      B (realComplex t) φ = S (m+n)
        ⟨jointAdvance m n t φ.val,jointAdvance_collisionFlat hK.isClosed hKU φ t⟩ :=
    (hReal t φ).trans (hExt _ (fun _ => PUnit.unit)
      ⟨_,jointAdvance_collisionFlat hK.isClosed hKU φ t⟩)
  refine ⟨p,C,hC,A,B,hHol,hCont,hRaw,hBound,hCauchy,fun B' hB' hB'c hB'r z hz => ?_⟩
  ext φ
  apply eqOn_closedHalf_of_eq_positive (hB' φ) (hHol φ) (hB'c φ) (hCont φ) _ hz
  intro t ht
  exact (hB'r ⟨t,ht.le⟩ φ).trans (hRaw ⟨t,ht.le⟩ φ).symm

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut
