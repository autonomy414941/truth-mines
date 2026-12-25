module

public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Analysis.Complex.Basic
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.HilbertBasis
public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.Topology.Algebra.InfiniteSum.Real

public import Mathlib.Data.ZMod.Basic

/-!
# Integrable positive kernel expansions and closed-path trace
An absolutely summable expansion in continuous rank-one kernels gives a
basis-independent trace when the features are identified in the Hilbert
representation. The proof expands one closing edge and integrates the
remaining path in order.
-/

@[expose] public section

open MeasureTheory InnerProductSpace TruthMines.Core.OperatorTheory.OsterwalderSchrader
open scoped BigOperators ComplexConjugate InnerProductSpace

namespace TruthMines.Core.MeasureTheory.GaugeTheory.FiniteKernelTrace

noncomputable section

universe u v w

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
set_option maxHeartbeats 1200000 in
/-- An absolutely nuclear paired rank-one series has a basis-independent
diagonal trace after multiplication by any bounded linear operator. -/
private theorem hasSum_diagonal_of_pairedRankOne {I : Type v} {J : Type w}
    (a : I → ℝ) (u v : I → H) (ha : ∀ i, 0 ≤ a i)
    (hu : Summable (fun i => a i * ‖u i‖ ^ 2)) (hv : Summable (fun i => a i * ‖v i‖ ^ 2))
    (T S : H →L[ℂ] H)
    (hT : HasSum (fun i => (a i : ℂ) • rankOne ℂ (u i) (v i)) T)
    (b : HilbertBasis J ℂ H) :
    HasSum (fun j => ⟪b j, S (T (b j))⟫_ℂ)
      (∑' i, (a i : ℂ) * ⟪v i, S (u i)⟫_ℂ) := by
  let F : I → J → ℂ := fun i j =>
    (a i : ℂ) * (⟪v i, b j⟫_ℂ * ⟪b j, S (u i)⟫_ℂ)
  let B : I → J → ℝ := fun i j =>
    a i / 2 * (‖⟪v i, b j⟫_ℂ‖ ^ 2 + ‖⟪S (u i), b j⟫_ℂ‖ ^ 2)
  have hBound (i : I) (j : J) : ‖F i j‖ ≤ B i j := by
    have he : ‖⟪b j, S (u i)⟫_ℂ‖ = ‖⟪S (u i), b j⟫_ℂ‖ := by
      rw [← inner_conj_symm (b j) (S (u i)), RCLike.norm_conj]
    dsimp only [F, B]
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (ha i), he]
    have hab : ‖⟪v i, b j⟫_ℂ‖ * ‖⟪S (u i), b j⟫_ℂ‖ ≤
        (‖⟪v i, b j⟫_ℂ‖ ^ 2 + ‖⟪S (u i), b j⟫_ℂ‖ ^ 2) / 2 := by
      nlinarith [sq_nonneg (‖⟪v i, b j⟫_ℂ‖ - ‖⟪S (u i), b j⟫_ℂ‖)]
    exact (mul_le_mul_of_nonneg_left hab (ha i)).trans_eq (by ring)
  have hBRow (i : I) : HasSum (B i) (a i / 2 * (‖v i‖ ^ 2 + ‖S (u i)‖ ^ 2)) :=
    by
      simpa only [B, norm_inner_symm (b _) _] using
        ((hasSum_sq_basis b (v i)).add (hasSum_sq_basis b (S (u i)))).mul_left (a i / 2)
  have hNormRow (i : I) : Summable (fun j => ‖F i j‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (hBound i) (hBRow i).summable
  have hNormRows : Summable (fun i => ∑' j, ‖F i j‖) := by
    refine Summable.of_nonneg_of_le (fun i => tsum_nonneg fun _ => norm_nonneg _) ?_
      ((hv.add (hu.mul_left (‖S‖ ^ 2))).mul_left (1 / 2))
    intro i
    have hS : ‖S (u i)‖ ^ 2 ≤ ‖S‖ ^ 2 * ‖u i‖ ^ 2 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (S.le_opNorm _) _
    calc
      _ ≤ ∑' j, B i j := (hNormRow i).tsum_le_tsum (hBound i) (hBRow i).summable
      _ = a i / 2 * (‖v i‖ ^ 2 + ‖S (u i)‖ ^ 2) := (hBRow i).tsum_eq
      _ ≤ a i / 2 * (‖v i‖ ^ 2 + ‖S‖ ^ 2 * ‖u i‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (add_le_add (le_refl _) hS) (div_nonneg (ha i) (by norm_num))
      _ = _ := by ring
  have hF : Summable (Function.uncurry F) :=
    Summable.of_norm ((summable_prod_of_nonneg (fun _ => norm_nonneg _)).2 ⟨hNormRow, hNormRows⟩)
  have hRow (i : I) : (∑' j, F i j) = (a i : ℂ) * ⟪v i, S (u i)⟫_ℂ :=
    ((b.hasSum_inner_mul_inner (v i) (S (u i))).mul_left (a i : ℂ)).tsum_eq
  have hDiag (j : J) : (∑' i, F i j) = ⟪b j, S (T (b j))⟫_ℂ := by
    let L : (H →L[ℂ] H) →L[ℂ] ℂ :=
      ((innerSL ℂ (b j)).comp S).comp (ContinuousLinearMap.apply ℂ H (b j))
    have h := (L.hasSum hT).tsum_eq
    change (∑' i, F i j) = L T
    rw [← h]
    apply tsum_congr
    intro i
    change F i j = ⟪b j, S (((a i : ℂ) • rankOne ℂ (u i) (v i)) (b j))⟫_ℂ
    simp only [F, smul_apply, rankOne_apply, map_smul, inner_smul_right]
  have hSum := hF.prod_symm.prod.hasSum
  change HasSum (fun j => ∑' i, F i j) (∑' j, ∑' i, F i j) at hSum
  rw [hF.tsum_comm] at hSum
  simpa only [hDiag, hRow] using hSum

omit [CompleteSpace H] in
set_option maxHeartbeats 1200000 in
/-- An absolutely nuclear positive rank-one series has a basis-independent
diagonal trace after multiplication by any bounded linear operator. -/
private theorem hasSum_diagonal_of_rankOne {I : Type v} {J : Type w}
    (a : I → ℝ) (v : I → H) (ha : ∀ i, 0 ≤ a i)
    (hm : Summable (fun i => a i * ‖v i‖ ^ 2))
    (T S : H →L[ℂ] H)
    (hT : HasSum (fun i => (a i : ℂ) • rankOne ℂ (v i) (v i)) T)
    (b : HilbertBasis J ℂ H) :
    HasSum (fun j => ⟪b j, S (T (b j))⟫_ℂ)
      (∑' i, (a i : ℂ) * ⟪v i, S (v i)⟫_ℂ) :=
  hasSum_diagonal_of_pairedRankOne a v v ha hm hm T S hT b

omit [CompleteSpace H] in
set_option maxHeartbeats 950000 in
/-- Fixing an absolutely summable positive rank-one transfer gives a
bounded linear trace functional on the bounded prefix operator. Its value
is the actual summable physical diagonal in any Hilbert basis. -/
theorem exists_continuous_diagonalTrace_of_rankOne {I : Type v} (a : I → ℝ) (v : I → H)
    (ha : ∀ i, 0 ≤ a i) (hm : Summable (fun i => a i * ‖v i‖ ^ 2))
    (T : H →L[ℂ] H) (hT : HasSum (fun i => (a i : ℂ) • rankOne ℂ (v i) (v i)) T) :
    ∃ τ : (H →L[ℂ] H) →L[ℂ] ℂ, ∀ (S : H →L[ℂ] H) {J : Type w} (b : HilbertBasis J ℂ H),
      HasSum (fun j => ⟪b j, S (T (b j))⟫_ℂ) (τ S) := by
  let ev (x : H) : (H →L[ℂ] H) →L[ℂ] ℂ :=
    (innerSL ℂ x).comp (ContinuousLinearMap.apply ℂ H x)
  have hEv (x : H) : ‖ev x‖ ≤ ‖x‖ ^ 2 := by
    apply (ev x).opNorm_le_bound (sq_nonneg _)
    intro S
    change ‖⟪x, S x⟫_ℂ‖ ≤ ‖x‖ ^ 2 * ‖S‖
    calc
      _ ≤ ‖x‖ * ‖S x‖ := norm_inner_le_norm x (S x)
      _ ≤ ‖x‖ * (‖S‖ * ‖x‖) := mul_le_mul_of_nonneg_left (S.le_opNorm x) (norm_nonneg x)
      _ = _ := by ring
  let term (i : I) := (a i : ℂ) • ev (v i)
  have hTerm (i : I) : ‖term i‖ ≤ a i * ‖v i‖ ^ 2 := by
    apply (term i).opNorm_le_bound (mul_nonneg (ha i) (sq_nonneg _))
    intro S
    change ‖(a i : ℂ) * (ev (v i)) S‖ ≤ (a i * ‖v i‖ ^ 2) * ‖S‖
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (ha i)]
    calc
      _ ≤ a i * (‖ev (v i)‖ * ‖S‖) := mul_le_mul_of_nonneg_left ((ev (v i)).le_opNorm S) (ha i)
      _ ≤ a i * (‖v i‖ ^ 2 * ‖S‖) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (hEv (v i)) (norm_nonneg S)) (ha i)
      _ = _ := by ring
  have hSumm : Summable term :=
    Summable.of_norm (Summable.of_nonneg_of_le (fun i => norm_nonneg (term i)) hTerm hm)
  let τ := ∑' i, term i
  refine ⟨τ, fun S J b => ?_⟩
  let L : ((H →L[ℂ] H) →L[ℂ] ℂ) →L[ℂ] ℂ := ContinuousLinearMap.apply ℂ ℂ S
  have hEval := (L.hasSum hSumm.hasSum).tsum_eq
  have he : (∑' i, (a i : ℂ) * ⟪v i, S (v i)⟫_ℂ) = τ S := by
    simpa only [Function.comp_apply, ContinuousLinearMap.apply_apply,
      ContinuousLinearMap.comp_apply, smul_apply,
      innerSL_apply_apply, smul_eq_mul, term, ev, τ, L] using hEval
  rw [← he]
  exact hasSum_diagonal_of_rankOne a v ha hm T S hT b

end
end TruthMines.Core.MeasureTheory.GaugeTheory.FiniteKernelTrace


namespace TruthMines.Core.MeasureTheory.GaugeTheory.FiniteKernelTrace

noncomputable section

universe u
variable {X : Type u} [TopologicalSpace X]

variable [CompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  (μ : Measure X) [IsProbabilityMeasure μ]

private theorem integral_fin_succ {n : ℕ} (F : (Fin (n + 1) → X) → ℂ)
    (hF : Continuous F) :
    (∫ z, F z ∂(Measure.pi fun _ : Fin (n + 1) => μ)) =
      ∫ u, ∫ x, F (Fin.cons u x) ∂(Measure.pi fun _ : Fin n => μ) ∂μ := by
  let μx : Measure (Fin n → X) := Measure.pi fun _ : Fin n => μ
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => X) 0).symm
  have he : MeasurePreserving e (μ.prod μx) (Measure.pi fun _ : Fin (n + 1) => μ) :=
    (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) 0).symm
  have heval (z : X × (Fin n → X)) : e z = Fin.cons z.1 z.2 := by
    simp only [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
      Equiv.coe_fn_mk, Fin.insertNth_zero, cast_eq]
  have hInt : Integrable (fun z => F (e z)) (μ.prod μx) :=
    (he.integrable_comp_emb e.measurableEmbedding).mpr
      (hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  calc
    _ = ∫ z, F (e z) ∂(μ.prod μx) := (he.integral_comp' F).symm
    _ = ∫ u, ∫ x, F (e (u, x)) ∂μx ∂μ := integral_prod _ hInt
    _ = _ := by simp only [heval, μx]

private def endToStart (n : ℕ) : C((Fin (n + 1) → X), X × X) :=
  ⟨fun z => (z (Fin.last n), z 0), (continuous_apply _).prodMk (continuous_apply _)⟩

/-- Integrate a fixed continuous prefix and one variable closing edge. -/
private def closingKernelFunctional {n : ℕ} (P : C((Fin (n + 1) → X), ℂ)) :
    C(X × X, ℂ) →L[ℂ] ℂ := by
  let Y := Fin (n + 1) → X
  let μn : Measure Y := Measure.pi fun _ => μ
  exact (L1.integralCLM' ℂ (μ := μn)).comp
    ((ContinuousMap.toLp 1 μn ℂ).comp
      ((ContinuousLinearMap.mul ℂ C(Y, ℂ) P).comp
        (ContinuousMap.compCLM ℂ ℂ (endToStart n))))

private theorem closingKernelFunctional_apply {n : ℕ} (P : C((Fin (n + 1) → X), ℂ))
    (L : C(X × X, ℂ)) :
    closingKernelFunctional μ P L =
      ∫ z, P z * L (z (Fin.last n), z 0) ∂(Measure.pi fun _ => μ) := by
  let μn : Measure (Fin (n + 1) → X) := Measure.pi fun _ => μ
  let F : C((Fin (n + 1) → X), ℂ) := P * L.comp (endToStart n)
  change L1.integralCLM' ℂ ((ContinuousMap.toLp 1 μn ℂ) F) = _
  rw [← L1.integral_eq' ℂ, L1.integral_eq_integral]
  apply integral_congr_ae
  filter_upwards [ContinuousMap.coeFn_toLp (p := 1) μn (𝕜 := ℂ) F] with z hz
  exact hz

def pairedOuterKernel (f g : C(X, ℂ)) : C(X × X, ℂ) :=
  ⟨fun z => f z.1 * star (g z.2),
    (f.continuous.comp continuous_fst).mul (continuous_star.comp (g.continuous.comp continuous_snd))⟩

def outerKernel (f : C(X, ℂ)) : C(X × X, ℂ) :=
  ⟨fun z => f z.1 * star (f z.2),
    (f.continuous.comp continuous_fst).mul (continuous_star.comp (f.continuous.comp continuous_snd))⟩

private def kernelFamilyChain (f : C(X, ℂ)) :
    (n : ℕ) → (Fin n → C(X × X, ℂ)) → X × (Fin n → X) → ℂ
  | 0, _, z => f z.1
  | n + 1, K, z => K 0 (z.1, z.2 0) * kernelFamilyChain f n (Fin.tail K) (z.2 0, Fin.tail z.2)

omit [CompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] in
private theorem continuous_kernelFamilyChain (f : C(X, ℂ)) (n : ℕ)
    (K : Fin n → C(X × X, ℂ)) : Continuous (kernelFamilyChain f n K) := by
  induction n with
  | zero => exact f.continuous.comp continuous_fst
  | succ n ih =>
    change Continuous fun z : X × (Fin (n + 1) → X) =>
      K 0 (z.1, z.2 0) * kernelFamilyChain f n (Fin.tail K) (z.2 0, Fin.tail z.2)
    have h0 : Continuous (fun z : X × (Fin (n + 1) → X) => z.2 0) :=
      (continuous_apply 0).comp continuous_snd
    have ht : Continuous (fun z : X × (Fin (n + 1) → X) => Fin.tail z.2) :=
      continuous_pi fun i => (continuous_apply i.succ).comp continuous_snd
    exact ((K 0).continuous.comp (continuous_fst.prodMk h0)).mul
      ((ih (Fin.tail K)).comp (h0.prodMk ht))

omit [CompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] in
private theorem kernelFamilyChain_eq_path (f : C(X, ℂ)) (n : ℕ)
    (K : Fin n → C(X × X, ℂ)) (z : Fin (n + 1) → X) :
    kernelFamilyChain f n K (z 0, Fin.tail z) =
      (∏ i : Fin n, K i (z i.castSucc, z i.succ)) * f (z (Fin.last n)) := by
  induction n with
  | zero => simp [kernelFamilyChain]
  | succ n ih =>
    rw [kernelFamilyChain, Fin.prod_univ_succ]
    change K 0 (z 0, z 1) * kernelFamilyChain f n (Fin.tail K)
      (Fin.tail z 0, Fin.tail (Fin.tail z)) = _
    rw [ih]
    simp only [Fin.tail_def, Fin.castSucc_zero, Fin.succ_zero_eq_one,
      Fin.castSucc_succ, Fin.succ_last]
    ring

private def orderedContinuous {n : ℕ} (A : Fin n → C(X, ℂ) → C(X, ℂ)) (f : C(X, ℂ)) :
    C(X, ℂ) :=
  (List.ofFn A).foldr (fun B q => B q) f

private theorem integral_kernelFamilyChain (n : ℕ)
    (K : Fin n → C(X × X, ℂ)) (A : Fin n → C(X, ℂ) → C(X, ℂ))
    (hA : ∀ i (f : C(X, ℂ)) (u : X), A i f u = ∫ v, K i (u, v) * f v ∂μ)
    (f : C(X, ℂ)) (u : X) :
    (∫ x, kernelFamilyChain f n K (u, x) ∂(Measure.pi fun _ : Fin n => μ)) =
      orderedContinuous A f u := by
  induction n generalizing u with
  | zero => simp [kernelFamilyChain, orderedContinuous]
  | succ n ih =>
    have hF : Continuous (fun x : Fin (n + 1) → X => kernelFamilyChain f (n + 1) K (u, x)) :=
      (continuous_kernelFamilyChain f (n + 1) K).comp (continuous_const.prodMk continuous_id)
    rw [integral_fin_succ μ _ hF]
    simp only [orderedContinuous, List.ofFn_succ, List.foldr_cons]
    rw [hA]
    refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
    have ht := ih (Fin.tail K) (Fin.tail A) (fun i => hA i.succ) v
    simp only [kernelFamilyChain, Fin.cons_zero, Fin.tail_cons, integral_const_mul,
      ht, orderedContinuous]
    simp only [Fin.tail_def]

/-- Integrate an open path with arbitrary continuous step kernels and
an endpoint factor, against the actual finite product reference measure. -/
theorem integral_openPath_eq_orderedContinuous (n : ℕ)
    (K : Fin n → C(X × X, ℂ)) (A : Fin n → C(X, ℂ) → C(X, ℂ))
    (hA : ∀ i (f : C(X, ℂ)) (u : X), A i f u = ∫ v, K i (u, v) * f v ∂μ)
    (f : C(X, ℂ)) (u : X) :
    (∫ x : Fin n → X,
      (let z : Fin (n+1) → X := Fin.cons u x
       (∏ i : Fin n, K i (z i.castSucc, z i.succ)) * f (z (Fin.last n)))
        ∂(Measure.pi fun _ : Fin n => μ)) =
      ((List.ofFn A).foldr (fun B q => B q) f) u := by
  change _ = orderedContinuous A f u
  rw [← integral_kernelFamilyChain μ n K A hA f u]
  apply integral_congr_ae
  filter_upwards with x
  simpa only [Fin.cons_zero, Fin.tail_cons] using
    (kernelFamilyChain_eq_path f n K (Fin.cons u x)).symm

private def familyPrefix {n : ℕ} (K : Fin n → C(X × X, ℂ)) (F : C(X, ℂ)) :
    C((Fin (n + 1) → X), ℂ) :=
  ⟨fun z => (∏ i : Fin n, K i (z i.castSucc, z i.succ)) * F (z (Fin.last n)),
    (continuous_finsetProd _ fun _ _ =>
        (K _).continuous.comp ((continuous_apply _).prodMk (continuous_apply _))).mul
      (F.continuous.comp (continuous_apply _))⟩

/-- Ordered inhomogeneous steps and a terminal multiplier, with the closing
rank-one kernel held separate from the complete prefix. -/
private theorem integral_familyPrefix_outerKernel {n : ℕ}
    (K : Fin n → C(X × X, ℂ)) (A : Fin n → C(X, ℂ) → C(X, ℂ))
    (hA : ∀ i (f : C(X, ℂ)) (u : X), A i f u = ∫ v, K i (u, v) * f v ∂μ)
    (F f : C(X, ℂ)) :
    (∫ z, familyPrefix K F z * outerKernel f (z (Fin.last n), z 0) ∂(Measure.pi fun _ => μ)) =
      ∫ u, star (f u) * orderedContinuous A (F * f) u ∂μ := by
  have hcont : Continuous (fun z : Fin (n + 1) → X =>
      familyPrefix K F z * outerKernel f (z (Fin.last n), z 0)) :=
    (familyPrefix K F * (outerKernel f).comp (endToStart n)).continuous
  rw [integral_fin_succ μ _ hcont]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  change _ = star (f u) * orderedContinuous A (F * f) u
  rw [← integral_kernelFamilyChain μ n K A hA (F * f) u, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  have hp := kernelFamilyChain_eq_path (F * f) n K (Fin.cons u x)
  simp only [Fin.cons_zero, Fin.tail_cons] at hp
  change _ = star (f u) * kernelFamilyChain (F * f) n K (u, x)
  rw [hp]
  simp only [familyPrefix, outerKernel, ContinuousMap.coe_mk, ContinuousMap.mul_apply, Fin.cons_zero]
  ring

/-- Ordered inhomogeneous steps and a terminal multiplier, with the closing
rank-one kernel held separate from the complete prefix. -/
private theorem integral_familyPrefix_pairedOuterKernel {n : ℕ}
    (K : Fin n → C(X × X, ℂ)) (A : Fin n → C(X, ℂ) → C(X, ℂ))
    (hA : ∀ i (f : C(X, ℂ)) (u : X), A i f u = ∫ v, K i (u, v) * f v ∂μ)
    (F f g : C(X, ℂ)) :
    (∫ z, familyPrefix K F z * pairedOuterKernel f g (z (Fin.last n), z 0) ∂(Measure.pi fun _ => μ)) =
      ∫ u, star (g u) * orderedContinuous A (F * f) u ∂μ := by
  have hcont : Continuous (fun z : Fin (n + 1) → X =>
      familyPrefix K F z * pairedOuterKernel f g (z (Fin.last n), z 0)) :=
    (familyPrefix K F * (pairedOuterKernel f g).comp (endToStart n)).continuous
  rw [integral_fin_succ μ _ hcont]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  change _ = star (g u) * orderedContinuous A (F * f) u
  rw [← integral_kernelFamilyChain μ n K A hA (F * f) u, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  have hp := kernelFamilyChain_eq_path (F * f) n K (Fin.cons u x)
  simp only [Fin.cons_zero, Fin.tail_cons] at hp
  change _ = star (g u) * kernelFamilyChain (F * f) n K (u, x)
  rw [hp]
  simp only [familyPrefix, pairedOuterKernel, ContinuousMap.coe_mk, ContinuousMap.mul_apply, Fin.cons_zero]
  ring

universe v w q
/-- Once the last edge has the given absolutely summable expansion, the
prefix need not be a power of a single transfer. It can incorporate
bounded multipliers or different continuous one-step operators. -/
theorem closedPath_hasSum_diagonal_of_prefix
    {H : Type q} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {I : Type v} {J : Type w} {n : ℕ}
    (P : C((Fin (n + 1) → X), ℂ)) (K : C(X × X, ℂ))
    (a : I → ℝ) (φ : I → C(X, ℂ)) (v : I → H)
    (ha : ∀ i, 0 ≤ a i) (hm : Summable (fun i => a i * ‖v i‖ ^ 2))
    (hK : HasSum (fun i => (a i : ℂ) • outerKernel (φ i)) K)
    (T B : H →L[ℂ] H) (ht : HasSum (fun i => (a i : ℂ) • rankOne ℂ (v i) (v i)) T)
    (hPair : ∀ i, ⟪v i, B (v i)⟫_ℂ =
      ∫ z, P z * outerKernel (φ i) (z (Fin.last n), z 0) ∂(Measure.pi fun _ => μ))
    (e : HilbertBasis J ℂ H) :
    HasSum (fun j => ⟪e j, B (T (e j))⟫_ℂ)
      (∫ z, P z * K (z (Fin.last n), z 0) ∂(Measure.pi fun _ => μ)) := by
  have hg (i : I) : closingKernelFunctional μ P ((a i : ℂ) • outerKernel (φ i)) =
      (a i : ℂ) * ⟪v i, B (v i)⟫_ℂ := by
    rw [map_smul, closingKernelFunctional_apply, ← hPair, smul_eq_mul]
  have hc : HasSum (fun i => (a i : ℂ) * ⟪v i, B (v i)⟫_ℂ)
      (closingKernelFunctional μ P K) := by
    simpa only [Function.comp_apply, hg] using (closingKernelFunctional μ P).hasSum hK
  rw [← closingKernelFunctional_apply, ← hc.tsum_eq]
  exact hasSum_diagonal_of_rankOne a v ha hm T B ht e

/-- A closed trace with different summably controlled left and right
features on its distinguished rank-one edge. -/
theorem closedPath_hasSum_diagonal_of_pairedPrefix
    {H : Type q} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {I : Type v} {J : Type w} {n : ℕ}
    (P : C((Fin (n + 1) → X), ℂ)) (K : C(X × X, ℂ))
    (a : I → ℝ) (φ ψ : I → C(X, ℂ)) (u v : I → H)
    (ha : ∀ i, 0 ≤ a i) (hu : Summable (fun i => a i * ‖u i‖ ^ 2))
    (hv : Summable (fun i => a i * ‖v i‖ ^ 2))
    (hK : HasSum (fun i => (a i : ℂ) • pairedOuterKernel (φ i) (ψ i)) K)
    (T B : H →L[ℂ] H) (ht : HasSum (fun i => (a i : ℂ) • rankOne ℂ (u i) (v i)) T)
    (hPair : ∀ i, ⟪v i, B (u i)⟫_ℂ =
      ∫ z, P z * pairedOuterKernel (φ i) (ψ i) (z (Fin.last n), z 0) ∂(Measure.pi fun _ => μ))
    (e : HilbertBasis J ℂ H) :
    HasSum (fun j => ⟪e j, B (T (e j))⟫_ℂ)
      (∫ z, P z * K (z (Fin.last n), z 0) ∂(Measure.pi fun _ => μ)) := by
  have hg (i : I) : closingKernelFunctional μ P ((a i : ℂ) • pairedOuterKernel (φ i) (ψ i)) =
      (a i : ℂ) * ⟪v i, B (u i)⟫_ℂ := by
    rw [map_smul, closingKernelFunctional_apply, ← hPair, smul_eq_mul]
  have hc : HasSum (fun i => (a i : ℂ) * ⟪v i, B (u i)⟫_ℂ)
      (closingKernelFunctional μ P K) := by
    simpa only [Function.comp_apply, hg] using (closingKernelFunctional μ P).hasSum hK
  rw [← closingKernelFunctional_apply, ← hc.tsum_eq]
  exact hasSum_diagonal_of_pairedRankOne a u v ha hu hv T B ht e

/-- An ordered finite family can end with a paired-feature transfer. The
left and right closing features need not coincide, as for slab observables. -/
theorem closedPath_hasSum_diagonal_of_pairedSteps
    {H : Type q} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {I : Type v} {J : Type w} {n : ℕ}
    (step : Fin n → C(X × X, ℂ)) (A : Fin n → C(X, ℂ) → C(X, ℂ))
    (hA : ∀ i (f : C(X, ℂ)) (x : X), A i f x = ∫ y, step i (x, y) * f y ∂μ)
    (F : C(X, ℂ)) (K : C(X × X, ℂ))
    (a : I → ℝ) (φ ψ : I → C(X, ℂ)) (u v : I → H)
    (ha : ∀ i, 0 ≤ a i) (hu : Summable (fun i => a i * ‖u i‖ ^ 2))
    (hv : Summable (fun i => a i * ‖v i‖ ^ 2))
    (hK : HasSum (fun i => (a i : ℂ) • pairedOuterKernel (φ i) (ψ i)) K)
    (T B : H →L[ℂ] H) (ht : HasSum (fun i => (a i : ℂ) • rankOne ℂ (u i) (v i)) T)
    (hPair : ∀ i, ⟪v i, B (u i)⟫_ℂ =
      ∫ x, star (ψ i x) * ((List.ofFn A).foldr (fun C g => C g) (F * φ i)) x ∂μ)
    (e : HilbertBasis J ℂ H) :
    HasSum (fun j => ⟪e j, B (T (e j))⟫_ℂ)
      (∫ z : Fin (n + 1) → X, ((∏ i : Fin n, step i (z i.castSucc, z i.succ)) *
        F (z (Fin.last n))) * K (z (Fin.last n), z 0) ∂(Measure.pi fun _ => μ)) := by
  simpa only [familyPrefix, ContinuousMap.coe_mk] using
    closedPath_hasSum_diagonal_of_pairedPrefix μ (familyPrefix step F) K a φ ψ u v ha hu hv hK T B ht
      (fun i => (hPair i).trans (integral_familyPrefix_pairedOuterKernel μ step A hA F (φ i) (ψ i)).symm) e

/-- A bounded ordered family of steps with a terminal multiplier has a
Hilbert trace after one more transfer with the given nuclear expansion. -/
theorem closedPath_hasSum_diagonal_of_steps
    {H : Type q} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {I : Type v} {J : Type w} {n : ℕ}
    (step : Fin n → C(X × X, ℂ)) (A : Fin n → C(X, ℂ) → C(X, ℂ))
    (hA : ∀ i (f : C(X, ℂ)) (u : X), A i f u = ∫ v, step i (u, v) * f v ∂μ)
    (F : C(X, ℂ)) (K : C(X × X, ℂ))
    (a : I → ℝ) (φ : I → C(X, ℂ)) (v : I → H)
    (ha : ∀ i, 0 ≤ a i) (hm : Summable (fun i => a i * ‖v i‖ ^ 2))
    (hK : HasSum (fun i => (a i : ℂ) • outerKernel (φ i)) K)
    (T B : H →L[ℂ] H) (ht : HasSum (fun i => (a i : ℂ) • rankOne ℂ (v i) (v i)) T)
    (hPair : ∀ i, ⟪v i, B (v i)⟫_ℂ =
      ∫ u, star (φ i u) * ((List.ofFn A).foldr (fun C g => C g) (F * φ i)) u ∂μ)
    (e : HilbertBasis J ℂ H) :
    HasSum (fun j => ⟪e j, B (T (e j))⟫_ℂ)
      (∫ z : Fin (n + 1) → X, ((∏ i : Fin n, step i (z i.castSucc, z i.succ)) *
        F (z (Fin.last n))) * K (z (Fin.last n), z 0) ∂(Measure.pi fun _ => μ)) := by
  simpa only [familyPrefix, ContinuousMap.coe_mk] using
    closedPath_hasSum_diagonal_of_prefix μ (familyPrefix step F) K a φ v ha hm hK T B ht
      (fun i => (hPair i).trans (integral_familyPrefix_outerKernel μ step A hA F (φ i)).symm) e


/-- Exact closed path trace formula for an absolutely summable positive
kernel expansion once its continuous features have been identified in the
Hilbert representation. -/
theorem closedPath_hasSum_diagonal
    {H : Type q} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {I : Type v} {J : Type w}
    (K : C(X × X, ℂ)) (A : C(X, ℂ) → C(X, ℂ))
    (hA : ∀ (f : C(X, ℂ)) (u : X), A f u = ∫ v, K (u, v) * f v ∂μ)
    (a : I → ℝ) (φ : I → C(X, ℂ)) (v : I → H)
    (ha : ∀ i, 0 ≤ a i) (hm : Summable (fun i => a i * ‖v i‖ ^ 2))
    (hK : HasSum (fun i => (a i : ℂ) • outerKernel (φ i)) K)
    (T : H →L[ℂ] H) (ht : HasSum (fun i => (a i : ℂ) • rankOne ℂ (v i) (v i)) T)
    (n : ℕ)
    (hPair : ∀ i, ⟪v i, (T ^ n) (v i)⟫_ℂ = ∫ u, star (φ i u) * (A^[n] (φ i)) u ∂μ)
    (e : HilbertBasis J ℂ H) :
    HasSum (fun j => ⟪e j, (T ^ (n + 1)) (e j)⟫_ℂ)
      (∫ z : Fin (n + 1) → X, (∏ i : Fin n, K (z i.castSucc, z i.succ)) * K (z (Fin.last n), z 0)
         ∂(Measure.pi fun _ => μ)) := by
  have hList (m : ℕ) (f : C(X, ℂ)) :
      (List.ofFn (fun _ : Fin m => A)).foldr (fun C g => C g) f = (A^[m]) f := by
    induction m with
    | zero => rfl
    | succ m ih =>
      simp only [List.ofFn_succ, List.foldr_cons, ih, Function.iterate_succ_apply']
  have h := closedPath_hasSum_diagonal_of_steps μ (fun _ : Fin n => K) (fun _ => A)
    (fun _ => hA) 1 K a φ v ha hm hK T (T ^ n) ht
    (by intro i; simpa only [one_mul, hList] using hPair i) e
  simpa only [pow_succ, mul_apply_eq_comp, ContinuousMap.one_apply, mul_one] using h


omit [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X] [BorelSpace X] in
/-- Convert the additive periodic index used by the Wilson action to the
ordered path with its one closing edge, including the one-slice torus. -/
theorem integral_zmod_closedPath_family (n : ℕ) (K : ZMod (n + 1) → X × X → ℂ) :
    (∫ z : ZMod (n + 1) → X, ∏ i : ZMod (n + 1), K i (z i, z (i + 1))
      ∂(Measure.pi fun _ => μ)) =
    ∫ z : Fin (n + 1) → X,
      (∏ i : Fin n, K (ZMod.finEquiv (n + 1) i.castSucc) (z i.castSucc, z i.succ)) *
        K (ZMod.finEquiv (n + 1) (Fin.last n)) (z (Fin.last n), z 0)
      ∂(Measure.pi fun _ => μ) := by
  let r := ZMod.finEquiv (n + 1)
  let e := MeasurableEquiv.piCongrLeft (fun _ : ZMod (n + 1) => X) r.toEquiv
  have hp : MeasurePreserving e (Measure.pi fun _ : Fin (n + 1) => μ)
      (Measure.pi fun _ : ZMod (n + 1) => μ) := by
    simpa only [e] using
      (measurePreserving_piCongrLeft (fun _ : ZMod (n + 1) => μ) r.toEquiv)
  have hv (z : Fin (n + 1) → X) (i : Fin (n + 1)) : e z (r i) = z i := by
    simpa only [e, RingEquiv.toEquiv_eq_coe, RingEquiv.coe_toEquiv] using
      (MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : ZMod (n + 1) => X) r.toEquiv z i)
  have hadd (i : Fin (n + 1)) : r i + 1 = r (i + 1) := by rw [map_add, map_one]
  have hi (i : Fin n) : i.castSucc + 1 = i.succ := by
    apply Fin.ext
    have hx : i.val + 1 < n + 1 := Nat.succ_lt_succ i.isLt
    rw [Fin.val_add, Fin.val_one', Nat.add_mod_mod, Fin.val_castSucc,
      Fin.val_succ, Nat.mod_eq_of_lt hx]
  have hlast : Fin.last n + 1 = 0 := by
    apply Fin.ext
    rw [Fin.val_add, Fin.val_one', Nat.add_mod_mod, Fin.val_last, Nat.mod_self, Fin.val_zero]
  rw [← hp.integral_comp' (fun z => ∏ i : ZMod (n + 1), K i (z i, z (i + 1)))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  change (∏ i : ZMod (n + 1), K i (e z i, e z (i + 1))) = _
  rw [← r.toEquiv.prod_comp (fun j => K j (e z j, e z (j + 1)))]
  simp only [RingEquiv.toEquiv_eq_coe, RingEquiv.coe_toEquiv, hadd, hv,
    Fin.prod_univ_castSucc, hi, hlast]
  rfl

omit [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X] [BorelSpace X] in
/-- The periodic conversion for a constant family of step kernels. -/
theorem integral_zmod_closedPath (K : X × X → ℂ) (n : ℕ) :
    (∫ z : ZMod (n + 1) → X, ∏ i : ZMod (n + 1), K (z i, z (i + 1))
      ∂(Measure.pi fun _ => μ)) =
    ∫ z : Fin (n + 1) → X,
      (∏ i : Fin n, K (z i.castSucc, z i.succ)) * K (z (Fin.last n), z 0)
      ∂(Measure.pi fun _ => μ) :=
  integral_zmod_closedPath_family μ n (fun _ => K)

end
end TruthMines.Core.MeasureTheory.GaugeTheory.FiniteKernelTrace
