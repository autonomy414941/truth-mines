module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.BochnerTube.NativePackets.ScalarJets
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Calculus.FDeriv.Pow
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.InnerProductSpace.Continuous

/-! Hilbert Taylor convergence and physical state continuation, with the actual scalar Gram. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

open Filter Set MeasureTheory Complex
open scoped Topology BigOperators InnerProductSpace Interval NNReal
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.TimeTube

noncomputable section
open Filter Set
open scoped InnerProductSpace BigOperators Topology
namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.BochnerTube.NativePackets.VectorSeries
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

abbrev MultiIndex (d : ℕ) := Fin d → ℕ

def deg {d : ℕ} (a : MultiIndex d) : ℕ := ∑ i, a i

def monomial {d : ℕ} (a : MultiIndex d) (z : Fin d → ℂ) : ℂ :=
  ∏ i, z i ^ a i

def jetSum {d : ℕ} (c : MultiIndex d → H) (z : Fin d → ℂ) : H :=
  ∑' a, monomial a z • c a

private theorem summable_degree_geometric {d : ℕ} {r : ℝ} (hr₀ : 0 ≤ r) (hr : r < 1) :
    Summable (fun a : MultiIndex d => r ^ deg a) := by
  simpa only [deg,Finset.prod_pow_eq_pow_sum] using
    TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.BochnerTube.NativePackets.ComplexJets.summable_coordinate_geometric (fun _ : Fin d => r) (fun _ => hr₀) (fun _ => hr)

private theorem monomial_norm_le {d : ℕ} (a : MultiIndex d) {z : Fin d → ℂ} {r : ℝ}
    (_hr : 0 ≤ r) (hz : ‖z‖ ≤ r) : ‖monomial a z‖ ≤ r ^ deg a := by
  rw [monomial,norm_prod,deg,← Finset.prod_pow_eq_pow_sum]
  simp_rw [norm_pow]
  apply Finset.prod_le_prod₀ (fun _ _ => by positivity)
  intro i _
  exact pow_le_pow_left₀ (norm_nonneg _) ((norm_le_pi_norm _ i).trans hz) _

/-- A uniform Cauchy bound on the rescaled actual Hilbert Taylor jets
implies absolute norm summability on every smaller open polydisc. -/
theorem jetSum_summable {d : ℕ} (c : MultiIndex d → H) {C : ℝ}
    (_hC : 0 ≤ C) (hc : ∀ a, ‖c a‖ ≤ C) {z : Fin d → ℂ} (hz : ‖z‖ < 1) :
    Summable (fun a => monomial a z • c a) := by
  apply Summable.of_norm
  refine ((summable_degree_geometric (norm_nonneg z) hz).mul_left C).of_nonneg_of_le
    (fun _ => norm_nonneg _) (fun a => ?_)
  rw [norm_smul,mul_comm C]
  exact mul_le_mul (monomial_norm_le a (norm_nonneg z) le_rfl) (hc a)
    (norm_nonneg _) (pow_nonneg (norm_nonneg z) _)

private def monomialDerivative {d : ℕ} (a : MultiIndex d) (z : Fin d → ℂ) :
    (Fin d → ℂ) →L[ℂ] ℂ :=
  ∑ i : Fin d, (∏ j ∈ Finset.univ.erase i, z j ^ a j) •
    (((a i : ℂ) * z i ^ (a i - 1)) • ContinuousLinearMap.proj i)

private theorem hasFDerivAt_monomial {d : ℕ} (a : MultiIndex d) (z : Fin d → ℂ) :
    HasFDerivAt (monomial a) (monomialDerivative a z) z := by
  have h (i : Fin d) : HasFDerivAt (fun q : Fin d → ℂ => q i ^ a i)
      (((a i : ℂ) * z i ^ (a i-1)) • (ContinuousLinearMap.proj i : (Fin d → ℂ) →L[ℂ] ℂ)) z := by
    let L : (Fin d → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj i
    have hL : HasFDerivAt L L z := L.hasFDerivAt
    simpa only [L,nsmul_eq_mul,ContinuousLinearMap.proj_apply] using hL.pow (a i)
  exact HasFDerivAt.finsetProd (fun i _ => h i)

private theorem monomialDerivative_norm_le {d : ℕ} (a : MultiIndex d)
    {z : Fin d → ℂ} {r : ℝ} (hr : 0 < r) (hz : ‖z‖ ≤ r) :
    ‖monomialDerivative a z‖ ≤ (deg a : ℝ) * r ^ (deg a-1) := by
  classical
  calc
    _ ≤ ∑ i : Fin d, ‖(∏ j ∈ Finset.univ.erase i, z j ^ a j) •
        (((a i : ℂ)*z i ^ (a i-1)) • (ContinuousLinearMap.proj i : (Fin d → ℂ) →L[ℂ] ℂ))‖ :=
      norm_sum_le _ _
    _ ≤ ∑ i : Fin d, (a i : ℝ)*r^(deg a-1) := by
      apply Finset.sum_le_sum
      intro i hi
      rw [norm_smul,norm_smul,norm_mul,Complex.norm_natCast,norm_pow,norm_prod]
      simp_rw [norm_pow]
      by_cases h0 : a i = 0
      · simp [h0]
      have hd : (∑ j ∈ Finset.univ.erase i, a j) + (a i-1) = deg a-1 := by
        have ha := Finset.sum_erase_add Finset.univ a (Finset.mem_univ i)
        unfold deg
        omega
      have hP : (∏ j ∈ Finset.univ.erase i, ‖z j‖ ^ a j) ≤
          r^(∑ j ∈ Finset.univ.erase i, a j) := by
        rw [← Finset.prod_pow_eq_pow_sum]
        exact Finset.prod_le_prod₀ (fun _ _ => by positivity) (fun j _ =>
          pow_le_pow_left₀ (norm_nonneg _) ((norm_le_pi_norm _ j).trans hz) _)
      have hZ := pow_le_pow_left₀ (norm_nonneg (z i)) ((norm_le_pi_norm _ i).trans hz) (a i-1)
      have hL : ‖(ContinuousLinearMap.proj i : (Fin d → ℂ) →L[ℂ] ℂ)‖ ≤ 1 := by
        apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
        intro q
        simpa only [ContinuousLinearMap.proj_apply,one_mul] using norm_le_pi_norm q i
      calc
        _ ≤ r^(∑ j ∈ Finset.univ.erase i, a j)*(((a i : ℝ)*r^(a i-1))*1) := by
          gcongr
        _ = (a i : ℝ)*r^(deg a-1) := by rw [mul_one,← hd,pow_add]; ring
    _ = _ := by rw [← Finset.sum_mul,deg,Nat.cast_sum]

/-- Actual Fréchet holomorphy, using the summed mixed-coordinate
derivatives on a smaller genuine polydisc; separate holomorphy is not
assumed to be joint holomorphy. -/
theorem jetSum_holomorphic {d : ℕ} (c : MultiIndex d → H) {C : ℝ}
    (hC : 0 ≤ C) (hc : ∀ a, ‖c a‖ ≤ C) {z : Fin d → ℂ} (hz : ‖z‖ < 1) :
    DifferentiableAt ℂ (jetSum c) z := by
  obtain ⟨r,hzr,hrs⟩ := exists_between hz
  obtain ⟨s,hrs',hs⟩ := exists_between hrs
  have hr : 0 < r := (norm_nonneg z).trans_lt hzr
  have hs₀ : 0 < s := hr.trans hrs'
  let b := r/s
  have hb : 0 ≤ b := div_nonneg hr.le hs₀.le
  have hb₁ : ‖b‖ < 1 := by
    rw [Real.norm_of_nonneg hb]
    exact (div_lt_one hs₀).2 hrs'
  have hSum : Summable (fun n : ℕ => (n:ℝ)*b^n) := by
    simpa only [pow_one] using summable_pow_mul_geometric_of_norm_lt_one 1 hb₁
  let B := ∑' n : ℕ, (n:ℝ)*b^n
  have hB : 0 ≤ B := tsum_nonneg (fun _ => by positivity)
  have hBpow (n : ℕ) : (n:ℝ)*r^(n-1) ≤ (B/r)*s^n := by
    by_cases hn : n = 0
    · subst n
      exact (by simpa using div_nonneg hB hr.le)
    have hbound : (n:ℝ)*b^n ≤ B :=
      hSum.le_tsum n (fun _ _ => by positivity)
    have hpow : r^(n-1)*r = r^n := by
      rw [← pow_succ]
      congr 1
      omega
    have he : (n:ℝ)*r^n ≤ B*s^n := by
      dsimp only [b] at hbound
      rw [div_pow,← mul_div_assoc] at hbound
      exact (div_le_iff₀ (pow_pos hs₀ _)).1 hbound
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ hr).2
    rw [mul_assoc,hpow]
    exact he
  let U := Metric.ball (0 : Fin d → ℂ) r
  have hS : Summable (fun a : MultiIndex d => (C*(B/r))*s^(deg a)) :=
    (summable_degree_geometric (d := d) hs₀.le hs).mul_left (C*(B/r))
  have hZ : z ∈ U := by simpa [U,dist_zero_right] using hzr
  have h0 : (0 : Fin d → ℂ) ∈ U := Metric.mem_ball_self hr
  refine (hasFDerivAt_tsum_of_isPreconnected (x₀ := 0) hS Metric.isOpen_ball
    (convex_ball (0 : Fin d → ℂ) r).isPreconnected
    (fun a w _ => (hasFDerivAt_monomial a w).smul_const (c a)) ?_ h0
    (jetSum_summable c hC hc (by simp)) hZ).differentiableAt
  intro a w hw
  have hw' : ‖w‖ ≤ r := (show ‖w‖ < r by simpa [U,dist_zero_right] using hw).le
  calc
    _ ≤ ((deg a : ℝ)*r^(deg a-1))*C := by
      have h₁ : ‖(monomialDerivative a w).smulRight (c a)‖ ≤ ‖monomialDerivative a w‖*‖c a‖ := by
        apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
        intro x
        rw [ContinuousLinearMap.smulRight_apply,norm_smul]
        exact (mul_le_mul_of_nonneg_right ((monomialDerivative a w).le_opNorm x) (norm_nonneg _)).trans_eq
          (by ring)
      exact h₁.trans
        (mul_le_mul (monomialDerivative_norm_le a hr hw') (hc a) (norm_nonneg _) (by positivity))
    _ ≤ ((B/r)*s^(deg a))*C := mul_le_mul_of_nonneg_right (hBpow (deg a)) hC
    _ = (C*(B/r))*s^(deg a) := by ring

omit [CompleteSpace H] in
/-- The exact twice-summed Gram is valid for norm-convergent Hilbert
series, retaining conjugation on the left component. -/
theorem inner_jetSum {d e : ℕ} (c : MultiIndex d → H) (f : MultiIndex e → H)
    {z : Fin d → ℂ} {w : Fin e → ℂ}
    (hz : Summable (fun a => monomial a z • c a))
    (hw : Summable (fun b => monomial b w • f b)) :
    inner ℂ (jetSum c z) (jetSum f w) = ∑' a, ∑' b,
      star (monomial a z)*monomial b w*inner ℂ (c a) (f b) := by
  have hLeft := (innerSLFlip ℂ (jetSum f w)).map_tsum hz
  rw [jetSum] at hLeft ⊢
  refine hLeft.trans ?_
  apply tsum_congr
  intro a
  have hRight := (innerSL ℂ (monomial a z • c a)).map_tsum hw
  refine hRight.trans ?_
  apply tsum_congr
  intro b
  simp only [innerSL_apply_apply,inner_smul_left,inner_smul_right,starRingEnd_apply]
  ring

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.BochnerTube.NativePackets.VectorSeries

noncomputable section
open Set Filter
open scoped Topology BigOperators InnerProductSpace
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.BochnerTube.NativePackets.VectorSeries
namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.BochnerTube.NativePackets.ComplexJets

section ActualMixedRestriction

variable {E H W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [NormedSpace ℝ W] [IsScalarTower ℝ ℂ W]

private theorem realJet_eq_kernelJet (K : E×E → ℂ) (ds : List (E×E)) :
    realJet K ds = TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.BochnerTube.NativePackets.RealJets.kernelJet K ds := by
  induction ds with
  | nil => rfl
  | cons e es ih =>
    simp only [realJet,TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.BochnerTube.NativePackets.RealJets.kernelJet,ih]
    rfl

private theorem realJet_eqOn {U : Set (E×E)} (hU : IsOpen U)
    {K L : E×E → ℂ} (h : EqOn K L U) (ds : List (E×E)) :
    EqOn (realJet K ds) (realJet L ds) U := by
  induction ds with
  | nil => exact h
  | cons e es ih =>
    intro p hp
    have he : realJet K es =ᶠ[𝓝 p] realJet L es := by
      filter_upwards [hU.mem_nhds hp] with q hq
      exact ih hq
    rw [realJet,realJet,realPartial,realPartial,he.fderiv_eq]

/-- Actual complex mixed Gram coefficients are the inner products of
the strong real OS state jets on every genuinely contained doubled
chart. The affine map is the real restriction of that chart: no
independent positivity or artificial complex point state is assumed. -/
theorem actual_cut_complexJet_eq_stateGram (I : E×E →L[ℝ] W) (c : W)
    {S : Set W} (hS : IsOpen S) {K : W → ℂ} (hK : AnalyticOnNhd ℂ K S)
    {U : Set E} (hU : IsOpen U) {u v : E → H}
    (hGram : AnalyticOnNhd ℝ (TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.BochnerTube.NativePackets.RealJets.stateGram u v) (U ×ˢ U))
    (hu : AnalyticOnNhd ℝ (TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.BochnerTube.NativePackets.RealJets.stateGram u u) (U ×ˢ U))
    (hv : AnalyticOnNhd ℝ (TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.BochnerTube.NativePackets.RealJets.stateGram v v) (U ×ˢ U))
    (hIn : ∀ p ∈ U ×ˢ U, I p+c ∈ S)
    (hEq : EqOn (fun p => K (I p+c)) (TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.BochnerTube.NativePackets.RealJets.stateGram u v) (U ×ˢ U))
    (ds es : List E) {x y : E} (hx : x ∈ U) (hy : y ∈ U) :
    complexJet K (((ds.map fun e => (e,0)) ++ (es.map fun e => (0,e))).map I) (I (x,y)+c) =
      inner ℂ (TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.BochnerTube.NativePackets.RealJets.stateJet u ds x) (TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.BochnerTube.NativePackets.RealJets.stateJet v es y) := by
  let L : List (E×E) := (ds.map fun e => (e,0)) ++ (es.map fun e => (0,e))
  have hxy : (x,y) ∈ U ×ˢ U := ⟨hx,hy⟩
  change complexJet K (L.map I) (I (x,y)+c) = _
  have hA := realJet_affine_eq_complexJet I c hS hK L (hIn (x,y) hxy)
  change realJet (fun p => K (I p+c)) L (x,y) =
    complexJet K (L.map I) (I (x,y)+c) at hA
  rw [← hA,realJet_eqOn (hU.prod hU) hEq L hxy,realJet_eq_kernelJet]
  exact (TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.BochnerTube.NativePackets.RealJets.stateGram_jet_eq hU hGram hu hv ds es hxy).symm

end ActualMixedRestriction

section ActualDoubleSum

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private def factorialProduct {d : ℕ} (a : Fin d → ℕ) : ℝ :=
  ∏ i, ((a i).factorial : ℝ)

private theorem factorialProduct_pos {d : ℕ} (a : Fin d → ℕ) :
    0 < factorialProduct a := by unfold factorialProduct; positivity

private theorem normalizedMonomial_center_zero {d : ℕ} (a : Fin d → ℕ) (z : Fin d → ℂ) :
    normalizedMonomial a z 0 = monomial a z / (factorialProduct a : ℂ) := by
  simp only [normalizedMonomial,monomial,factorialProduct,Pi.zero_apply,sub_zero,
    Finset.prod_div_distrib,Complex.ofReal_prod,Complex.ofReal_natCast]

private theorem monomial_point_conj {d : ℕ} (a : Fin d → ℕ) (z : Fin d → ℂ) :
    monomial a (fun i => star (z i)) = star (monomial a z) := by
  unfold monomial
  change (∏ i, ((starRingEnd ℂ) (z i))^(a i)) = (starRingEnd ℂ) _
  rw [map_prod]
  simp only [map_pow]

/-- The exact doubled-packet scalar Taylor expansion is the full norm
sum Gram of the actual strong-state coefficients. The only coefficient
input is their equality with mixed scalar jets, as supplied by the
real-restriction theorem on one concrete doubled chart. -/
private theorem actual_cut_vector_series_gram {m n : ℕ} {U : Set (Fin (m+n) → ℂ)}
    (hU : IsOpen U) {K : (Fin (m+n) → ℂ) → ℂ} (hK : AnalyticOnNhd ℂ K U)
    (hB : polyBox (0 : Fin (m+n) → ℂ) (fun _ => 1) ⊆ U)
    (u : (Fin m → ℕ) → H) (v : (Fin n → ℕ) → H)
    (hCoeff : ∀ (a : Fin m → ℕ) (b : Fin n → ℕ),
      complexJet K
       ((polydiscDirections (Function.Embedding.refl (Fin m)) a).map (leftPad (n := n)) ++
        (polydiscDirections (Function.Embedding.refl (Fin n)) b).map (rightPad (m := m)))
        0 = inner ℂ (u a) (v b))
    {z : Fin m → ℂ} {w : Fin n → ℂ} (hz₀ : ∀ i, ‖z i‖ < 1) (hw₀ : ∀ i, ‖w i‖ < 1)
    (hz : Summable (fun a => monomial a z • ((1/(factorialProduct a:ℂ)) • u a)))
    (hw : Summable (fun b => monomial b w • ((1/(factorialProduct b:ℂ)) • v b))) :
    inner ℂ (jetSum (fun a => (1/(factorialProduct a:ℂ)) • u a) z)
       (jetSum (fun b => (1/(factorialProduct b:ℂ)) • v b) w) =
      K (Fin.append (fun i => star (z i)) w) := by
  let V (a : Fin m → ℕ) := (1/(factorialProduct a:ℂ)) • u a
  let W (b : Fin n → ℕ) := (1/(factorialProduct b:ℂ)) • v b
  let P (ab : (Fin m → ℕ) × (Fin n → ℕ)) : ℂ :=
    star (monomial ab.1 z) * monomial ab.2 w * inner ℂ (V ab.1) (W ab.2)
  have hzero : Fin.append (0 : Fin m → ℂ) (0 : Fin n → ℂ) = 0 := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp
  have hB' : polyBox (Fin.append (0 : Fin m → ℂ) (0 : Fin n → ℂ)) (fun _ => 1) ⊆ U := by rwa [hzero]
  have h := unit_polydisc_cut_hasSum hU hK hB'
    (x := fun i => star (z i)) (y := w)
    (fun i => by simpa only [Pi.zero_apply,sub_zero,norm_star] using hz₀ i)
    (fun i => by simpa only [Pi.zero_apply,sub_zero] using hw₀ i)
  let S (ab : (Fin m → ℕ) × (Fin n → ℕ)) : ℂ :=
    complexJet K
       ((polydiscDirections (Function.Embedding.refl (Fin m)) ab.1).map (leftPad (n := n)) ++
        (polydiscDirections (Function.Embedding.refl (Fin n)) ab.2).map (rightPad (m := m)))
        (Fin.append (0 : Fin m → ℂ) (0 : Fin n → ℂ)) *
       (normalizedMonomial ab.1 (fun i => star (z i)) 0 * normalizedMonomial ab.2 w 0)
  have hh : HasSum S (K (Fin.append (fun i => star (z i)) w)) := h
  have hSP : S = P := by
    funext ab
    have hInv (r : ℝ) : star (1/(r:ℂ)) = 1/(r:ℂ) := by
      rw [star_div₀,star_one]
      change (1 : ℂ) / ((starRingEnd ℂ) (r:ℂ)) = 1/(r:ℂ)
      rw [Complex.conj_ofReal]
    simp only [S,hzero,hCoeff,normalizedMonomial_center_zero,monomial_point_conj,P,V,W,
      inner_smul_left,inner_smul_right,starRingEnd_apply,hInv]
    ring
  have hSum : HasSum P (K (Fin.append (fun i => star (z i)) w)) := hSP ▸ hh
  have hFiber (a : Fin m → ℕ) : Summable (fun b => P (a,b)) := by
    have hL := (innerSL ℂ (monomial a z • V a)).summable (show Summable (fun b => monomial b w • W b) from hw)
    convert hL using 1
    funext b
    simp only [Function.comp_apply,P,innerSL_apply_apply,inner_smul_left,inner_smul_right,starRingEnd_apply]
    ring
  calc
    _ = ∑' a, ∑' b, P (a,b) := inner_jetSum V W hz hw
    _ = ∑' ab, P ab := (hSum.summable.tsum_prod' hFiber).symm
    _ = _ := hSum.tsum_eq

end ActualDoubleSum
end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.BochnerTube.NativePackets.ComplexJets


noncomputable section
open Set Filter
open scoped Topology BigOperators InnerProductSpace
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.BochnerTube.NativePackets.VectorSeries
namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.BochnerTube.NativePackets.ComplexJets

def realPair (d : ℕ) : ((Fin d → ℝ) × (Fin d → ℝ)) →L[ℝ] (Fin (d+d) → ℂ) :=
  ContinuousLinearMap.pi fun j => Fin.addCases
    (fun i => Complex.ofRealCLM.comp ((ContinuousLinearMap.proj i).comp
      (ContinuousLinearMap.fst ℝ (Fin d → ℝ) (Fin d → ℝ))))
    (fun i => Complex.ofRealCLM.comp ((ContinuousLinearMap.proj i).comp
      (ContinuousLinearMap.snd ℝ (Fin d → ℝ) (Fin d → ℝ)))) j

theorem realPair_append {d : ℕ} (p : (Fin d → ℝ) × (Fin d → ℝ)) :
    realPair d p = Fin.append (realVectorCutoff p.1) (realVectorCutoff p.2) := by
  funext j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · simp only [realPair,ContinuousLinearMap.pi_apply,Fin.addCases_left,ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply,Fin.append_left]
    rfl
  · simp only [realPair,ContinuousLinearMap.pi_apply,Fin.addCases_right,ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply,Fin.append_right]
    rfl

private def realStep {d : ℕ} (i : Fin d) : Fin d → ℝ :=
  fun j => if j = i then 1 else 0

private theorem realCoordinate_step {d : ℕ} (i : Fin d) :
    realVectorCutoff (realStep i) = coordinateStep i := by
  funext j
  by_cases h : j = i <;> simp [realVectorCutoff,realStep,coordinateStep,h]

private def realDirections {d : ℕ} (a : Fin d → ℕ) : List (Fin d → ℝ) :=
  ((List.ofFn fun i => List.replicate (a i) (realStep i)).reverse).flatten

private theorem mapped_realDirections {d : ℕ} {Y : Type*} (f : (Fin d → ℝ) → Y) (a : Fin d → ℕ) :
    (realDirections a).map f =
      ((List.ofFn fun i => List.replicate (a i) (f (realStep i))).reverse).flatten := by
  simp only [realDirections,map_flatten_for_dirs,List.map_reverse,List.map_ofFn,
    Function.comp_def,List.map_replicate]

private def leftEmbedding (d : ℕ) : Fin d ↪ Fin (d+d) :=
  ⟨Fin.castAdd d, fun _ _ h => Fin.ext (congrArg (fun j : Fin (d+d) => j.val) h)⟩

@[simp] private theorem realVectorCutoff_zero' (d : ℕ) :
    realVectorCutoff (0 : Fin d → ℝ)=0 := by
  funext i
  simp [realVectorCutoff]

private theorem realPair_dirs_left {d : ℕ} (a : Fin d → ℕ) :
    ((realDirections a).map fun e => (e,0)).map (realPair d) =
      (polydiscDirections (Function.Embedding.refl (Fin d)) a).map (leftPad (n := d)) := by
  rw [List.map_map,mapped_realDirections,map_polydiscDirections]
  simp [realPair_append,realCoordinate_step,leftPad]

private theorem realPair_dirs_right {d : ℕ} (a : Fin d → ℕ) :
    ((realDirections a).map fun e => (0,e)).map (realPair d) =
      (polydiscDirections (Function.Embedding.refl (Fin d)) a).map (rightPad (m := d)) := by
  rw [List.map_map,mapped_realDirections,map_polydiscDirections]
  simp [realPair_append,realCoordinate_step,rightPad]

private theorem realPair_dirs_leftOnly {d : ℕ} (a : Fin d → ℕ) :
    ((realDirections a).map fun e => (e,0)).map (realPair d) =
      polydiscDirections (leftEmbedding d) a := by
  rw [realPair_dirs_left,map_polydiscDirections,polydiscDirections_by_slots]
  have hs (i : Fin d) : leftPad (n := d) (coordinateStep i) =
      coordinateStep ((leftEmbedding d) i) := (coordinateStep_leftPad i).symm
  simp only [Function.Embedding.refl_apply,hs]

private theorem realPair_frozen_left {d : ℕ} (x y : Fin d → ℝ) :
    freezeCoords (leftEmbedding d) 0 (realPair d (x,y)) = realPair d (0,y) := by
  funext j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · have hi : Fin.castAdd d i ∈ range (leftEmbedding d) := ⟨i,rfl⟩
    simp [freezeCoords,hi,realPair_append,Fin.append_left,realVectorCutoff]
  · have hi : Fin.natAdd d i ∉ range (leftEmbedding d) := by
      rintro ⟨j,h⟩
      have hh := congrArg Fin.val h
      change j.val = d+i.val at hh
      omega
    rw [freezeCoords,ite_eq_right hi]
    simp only [realPair_append,Fin.append_right]

theorem realCoord_norm_lt {d : ℕ} {x : Fin d → ℝ} (hx : ‖x‖ < 1) :
    ‖realVectorCutoff x‖ < 1 := by
  apply (pi_norm_lt_iff (x := realVectorCutoff x) (by norm_num : (0:ℝ)<1)).2
  intro i
  simpa only [realVectorCutoff,Complex.norm_real] using (norm_le_pi_norm x i).trans_lt hx

private theorem realPair_box {d : ℕ} {x y : Fin d → ℝ} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) :
    ∀ i, ‖realPair d (x,y) i - (0 : Fin (d+d) → ℂ) i‖ < 1 := by
  intro j
  rw [realPair_append]
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · simpa only [Pi.zero_apply,sub_zero,Fin.append_left,realVectorCutoff,Complex.norm_real]
      using (norm_le_pi_norm x i).trans_lt hx
  · simpa only [Pi.zero_apply,sub_zero,Fin.append_right,realVectorCutoff,Complex.norm_real]
      using (norm_le_pi_norm y i).trans_lt hy

private theorem star_realCoord {d : ℕ} (x : Fin d → ℝ) :
    (fun i => star (realVectorCutoff x i)) = realVectorCutoff x := by
  funext i
  rw [realVectorCutoff]
  exact Complex.conj_ofReal (x i)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

set_option maxHeartbeats 600000 in
/-- Local complexification of the very same real state, with no change of
Hilbert space and no new positive kernel assumption. The real identity
is proved by the exact double scalar Taylor expansion and the strong
Hilbert norm-square identity, not merely by choosing an isometry. -/
theorem actual_real_state_polydisc_continuation {d : ℕ} (v : (Fin d → ℝ) → H)
    {U : Set (Fin (d+d) → ℂ)} (hU : IsOpen U) {K : (Fin (d+d) → ℂ) → ℂ}
    (hA : AnalyticOnNhd ℂ K U) (hBox : polyBox 0 (fun _ => 1) ⊆ U) {M : ℝ}
    (hM : 0 ≤ M) (hBound : ∀ q ∈ polyBox 0 (fun _ => 1), ‖K q‖ ≤ M)
    (hGram : ∀ x y : Fin d → ℝ, ‖x‖ < 1 → ‖y‖ < 1 →
      K (realPair d (x,y)) = inner ℂ (v x) (v y)) :
    ∃ W : (Fin d → ℂ) → H, DifferentiableOn ℂ W {z | ‖z‖ < 1} ∧
      ∀ x : Fin d → ℝ, ‖x‖ < 1 → W (realVectorCutoff x) = v x := by
  let R : Set (Fin d → ℝ) := {x | ‖x‖ < 1}
  have hR : IsOpen R := isOpen_lt continuous_norm continuous_const
  have hzero : (0 : Fin d → ℝ) ∈ R := by simp [R]
  have hB (p : (Fin d → ℝ) × (Fin d → ℝ)) (hp : p ∈ R ×ˢ R) :
      realPair d p ∈ U :=
    hBox (fun i => (realPair_box hp.1 hp.2 i).le)
  have hG : AnalyticOnNhd ℝ (TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.BochnerTube.NativePackets.RealJets.stateGram v v) (R ×ˢ R) := by
    intro p hp
    have hka : AnalyticAt ℝ K (realPair d p) := (hA _ (hB p hp)).restrictScalars
    apply (hka.comp ((realPair d).analyticAt p)).congr
    filter_upwards [(hR.prod hR).mem_nhds hp] with q hq
    rcases q with ⟨x,y⟩
    exact hGram x y hq.1 hq.2
  have hCoeff' (a b : Fin d → ℕ) (x y : Fin d → ℝ) (hx : x ∈ R) (hy : y ∈ R) :
      complexJet K
        (((realDirections a).map fun e => (e,0)).map (realPair d) ++
         ((realDirections b).map fun e => (0,e)).map (realPair d)) (realPair d (x,y)) =
        inner ℂ (TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.BochnerTube.NativePackets.RealJets.stateJet v (realDirections a) x)
          (TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.BochnerTube.NativePackets.RealJets.stateJet v (realDirections b) y) := by
    have hGpt := actual_cut_complexJet_eq_stateGram (realPair d) 0 hU hA hR hG hG hG
      (fun p hp => by rw [add_zero]; exact hB p hp)
      (fun p hp => by
        rcases p with ⟨x,y⟩
        simpa only [add_zero,TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.BochnerTube.NativePackets.RealJets.stateGram] using hGram x y hp.1 hp.2)
      (realDirections a) (realDirections b) hx hy
    simpa only [List.map_append,add_zero] using hGpt
  let u (a : Fin d → ℕ) := TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.BochnerTube.NativePackets.RealJets.stateJet v (realDirections a) 0
  let c (a : Fin d → ℕ) := (1/(factorialProduct a:ℂ)) • u a
  have hCoeff (a b : Fin d → ℕ) :
      complexJet K
       ((polydiscDirections (Function.Embedding.refl (Fin d)) a).map (leftPad (n := d)) ++
        (polydiscDirections (Function.Embedding.refl (Fin d)) b).map (rightPad (m := d))) 0 =
        inner ℂ (u a) (u b) := by
    simpa only [realPair_dirs_left,realPair_dirs_right,Prod.mk_zero_zero,map_zero,u]
      using hCoeff' a b 0 0 hzero hzero
  have coeffNorm (a : Fin d → ℕ) : ‖c a‖ ≤ Real.sqrt M := by
    have hC := unit_coordinate_bound hU hA hBox
      (show (0 : Fin (d+d) → ℂ) ∈ polyBox 0 (fun _ => 1) from fun i => by simp)
      hBound (cutSlotOrder d d) (Fin.append a a)
    have hFreeze : freezeCoords (cutSlotOrder d d) 0 0 = (0 : Fin (d+d) → ℂ) := by
      funext i; simp [freezeCoords]
    rw [polydiscDirections_cut,hFreeze,hCoeff,inner_self_eq_norm_sq_to_K,norm_pow] at hC
    change ‖((‖u a‖ : ℝ) : ℂ)‖^2 ≤ _ at hC
    rw [Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _),Fin.prod_univ_add] at hC
    have hScaled : ‖u a‖^2 ≤ M*(factorialProduct a)^2 := by
      simpa only [Fin.append_left,Fin.append_right,factorialProduct,pow_two] using hC
    have hq := factorialProduct_pos a
    change ‖(1/(factorialProduct a:ℂ)) • u a‖ ≤ Real.sqrt M
    rw [norm_smul,norm_div,norm_one,Complex.norm_real,Real.norm_of_nonneg hq.le,
      one_div,mul_comm,← div_eq_mul_inv]
    apply (div_le_iff₀ hq).2
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt hM]
    exact hScaled
  let W := jetSum c
  have hS {z : Fin d → ℂ} (hz : ‖z‖ < 1) :
      Summable (fun a => monomial a z • c a) :=
    jetSum_summable c (Real.sqrt_nonneg M) coeffNorm hz
  have hComplex (z w : Fin d → ℂ) (hz : ‖z‖ < 1) (hw : ‖w‖ < 1) :
      inner ℂ (W z) (W w) = K (Fin.append (fun i => star (z i)) w) :=
    actual_cut_vector_series_gram hU hA hBox u u hCoeff
      (fun i => (norm_le_pi_norm z i).trans_lt hz) (fun i => (norm_le_pi_norm w i).trans_lt hw)
      (hS hz) (hS hw)
  have hRealSelf (x : Fin d → ℝ) (hx : ‖x‖ < 1) :
      inner ℂ (W (realVectorCutoff x)) (W (realVectorCutoff x)) = inner ℂ (v x) (v x) := by
    rw [hComplex _ _ (realCoord_norm_lt hx) (realCoord_norm_lt hx),star_realCoord]
    simpa only [realPair_append] using hGram x x hx hx
  refine ⟨W,fun z hz => (jetSum_holomorphic c (Real.sqrt_nonneg M) coeffNorm hz).differentiableWithinAt,
    ?_⟩
  intro x hx
  have hScalar := unit_polydisc_hasSum hU hA hBox (realPair_box hx hx) (leftEmbedding d)
  have hAt (a : Fin d → ℕ) :
      complexJet K (polydiscDirections (leftEmbedding d) a) (realPair d (0,x)) =
        inner ℂ (u a) (v x) := by
    have hJ := hCoeff' a (0 : Fin d → ℕ) 0 x hzero hx
    have hDirs0 : realDirections (0 : Fin d → ℕ) = [] := by simp [realDirections]
    simpa only [hDirs0,List.map_nil,List.append_nil,realPair_dirs_leftOnly,TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.BochnerTube.NativePackets.RealJets.stateJet,u]
      using hJ
  let z := realVectorCutoff x
  have hTerm : unitScalarTerm K (leftEmbedding d) 0 (realPair d (x,x)) =
      fun a => inner ℂ (monomial a z • c a) (v x) := by
    funext a
    have hmono : (∏ j, ((realPair d (x,x)) ((leftEmbedding d) j) - (0 : Fin (d+d) → ℂ) ((leftEmbedding d) j))^(a j) / ((a j).factorial : ℂ)) =
        normalizedMonomial a z 0 := by
      apply Finset.prod_congr rfl
      intro j _
      change ((realPair d (x,x)) (Fin.castAdd d j) - (0 : Fin (d+d) → ℂ) (Fin.castAdd d j))^(a j) /
        ((a j).factorial : ℂ) = (z j - (0 : Fin d → ℂ) j)^(a j) / ((a j).factorial : ℂ)
      rw [realPair_append,Fin.append_left]
      simp [z]
    have hs (r : ℝ) : star (r : ℂ) = (r : ℂ) := Complex.conj_ofReal r
    have hinv (r : ℝ) : star (1/(r:ℂ)) = 1/(r:ℂ) := by rw [star_div₀,star_one,hs]
    have hzStar : star (monomial a z) = monomial a z :=
      (monomial_point_conj a z).symm.trans (congrArg (monomial a) (star_realCoord x))
    rw [unitScalarTerm,realPair_frozen_left,hAt,hmono,normalizedMonomial_center_zero]
    simp only [c,inner_smul_left,starRingEnd_apply,hinv,hzStar]
    ring
  have hCross : inner ℂ (W z) (v x) = inner ℂ (v x) (v x) := by
    rw [hTerm] at hScalar
    have hm := (innerSLFlip ℂ (v x)).map_tsum (hS (realCoord_norm_lt hx))
    exact hm.trans (hScalar.tsum_eq.trans (hGram x x hx hx))
  have hCross' : inner ℂ (v x) (W z) = inner ℂ (v x) (v x) := by
    have hh := congrArg (star : ℂ → ℂ) hCross
    change (starRingEnd ℂ) (inner ℂ (W z) (v x)) =
      (starRingEnd ℂ) (inner ℂ (v x) (v x)) at hh
    simpa only [inner_conj_symm] using hh
  have hSelf' : inner ℂ (W z) (W z) = inner ℂ (v x) (v x) := hRealSelf x hx
  have hDiff : inner ℂ (W z-v x) (W z-v x) = 0 := by
    simp only [inner_sub_left,inner_sub_right,hSelf',hCross,hCross',sub_self]
  exact sub_eq_zero.mp ((inner_self_eq_zero (𝕜 := ℂ)).mp hDiff)

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.BochnerTube.NativePackets.ComplexJets
