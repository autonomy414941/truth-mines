module

public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.l2Space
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

open MeasureTheory InnerProductSpace
open scoped BigOperators ComplexConjugate InnerProductSpace

namespace TruthMines.Core.MeasureTheory.GaugeTheory.FiniteKernelTrace

noncomputable section

universe u v w

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
private theorem parseval_sq {J : Type w} (b : HilbertBasis J ℂ H) (x : H) :
    HasSum (fun j => ‖⟪x, b j⟫_ℂ‖ ^ 2) (‖x‖ ^ 2) := by
  have hs := Complex.reCLM.hasSum (b.hasSum_inner_mul_inner x x)
  have he (j : J) : (⟪x, b j⟫_ℂ * ⟪b j, x⟫_ℂ).re = ‖⟪x, b j⟫_ℂ‖ ^ 2 := by
    have h : ⟪x, b j⟫_ℂ * ⟪b j, x⟫_ℂ = ((‖⟪x, b j⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
      rw [← inner_conj_symm (b j) x, Complex.ofReal_pow]
      exact RCLike.mul_conj (⟪x, b j⟫_ℂ)
    rw [h, Complex.ofReal_re]
  have hself : (⟪x, x⟫_ℂ).re = ‖x‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) x
  simpa only [Function.comp_apply, Complex.reCLM_apply, he, hself] using hs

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
      (∑' i, (a i : ℂ) * ⟪v i, S (v i)⟫_ℂ) := by
  let F : I → J → ℂ := fun i j =>
    (a i : ℂ) * (⟪v i, b j⟫_ℂ * ⟪b j, S (v i)⟫_ℂ)
  let B : I → J → ℝ := fun i j =>
    a i / 2 * (‖⟪v i, b j⟫_ℂ‖ ^ 2 + ‖⟪S (v i), b j⟫_ℂ‖ ^ 2)
  have hBound (i : I) (j : J) : ‖F i j‖ ≤ B i j := by
    have he : ‖⟪b j, S (v i)⟫_ℂ‖ = ‖⟪S (v i), b j⟫_ℂ‖ := by
      rw [← inner_conj_symm (b j) (S (v i)), RCLike.norm_conj]
    dsimp only [F, B]
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (ha i), he]
    have hab : ‖⟪v i, b j⟫_ℂ‖ * ‖⟪S (v i), b j⟫_ℂ‖ ≤
        (‖⟪v i, b j⟫_ℂ‖ ^ 2 + ‖⟪S (v i), b j⟫_ℂ‖ ^ 2) / 2 := by
      nlinarith [sq_nonneg (‖⟪v i, b j⟫_ℂ‖ - ‖⟪S (v i), b j⟫_ℂ‖)]
    exact (mul_le_mul_of_nonneg_left hab (ha i)).trans_eq (by ring)
  have hBRow (i : I) : HasSum (B i) (a i / 2 * (‖v i‖ ^ 2 + ‖S (v i)‖ ^ 2)) :=
    ((parseval_sq b (v i)).add (parseval_sq b (S (v i)))).mul_left _
  have hNormRow (i : I) : Summable (fun j => ‖F i j‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (hBound i) (hBRow i).summable
  have hNormRows : Summable (fun i => ∑' j, ‖F i j‖) := by
    refine Summable.of_nonneg_of_le (fun i => tsum_nonneg fun _ => norm_nonneg _) ?_
      (hm.mul_left ((1 + ‖S‖ ^ 2) / 2))
    intro i
    have hS : ‖S (v i)‖ ^ 2 ≤ ‖S‖ ^ 2 * ‖v i‖ ^ 2 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (S.le_opNorm _) _
    calc
      _ ≤ ∑' j, B i j := (hNormRow i).tsum_le_tsum (hBound i) (hBRow i).summable
      _ = a i / 2 * (‖v i‖ ^ 2 + ‖S (v i)‖ ^ 2) := (hBRow i).tsum_eq
      _ ≤ a i / 2 * (‖v i‖ ^ 2 + ‖S‖ ^ 2 * ‖v i‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (add_le_add (le_refl _) hS) (div_nonneg (ha i) (by norm_num))
      _ = _ := by ring
  have hF : Summable (Function.uncurry F) :=
    Summable.of_norm ((summable_prod_of_nonneg (fun _ => norm_nonneg _)).2 ⟨hNormRow, hNormRows⟩)
  have hRow (i : I) : (∑' j, F i j) = (a i : ℂ) * ⟪v i, S (v i)⟫_ℂ :=
    ((b.hasSum_inner_mul_inner (v i) (S (v i))).mul_left (a i : ℂ)).tsum_eq
  have hDiag (j : J) : (∑' i, F i j) = ⟪b j, S (T (b j))⟫_ℂ := by
    let L : (H →L[ℂ] H) →L[ℂ] ℂ :=
      ((innerSL ℂ (b j)).comp S).comp (ContinuousLinearMap.apply ℂ H (b j))
    have h := (L.hasSum hT).tsum_eq
    change (∑' i, F i j) = L T
    rw [← h]
    apply tsum_congr
    intro i
    change F i j = ⟪b j, S (((a i : ℂ) • rankOne ℂ (v i) (v i)) (b j))⟫_ℂ
    simp only [F, smul_apply, rankOne_apply, map_smul, inner_smul_right]
  have hSum := hF.prod_symm.prod.hasSum
  change HasSum (fun j => ∑' i, F i j) (∑' j, ∑' i, F i j) at hSum
  rw [hF.tsum_comm] at hSum
  simpa only [hDiag, hRow] using hSum

end
end TruthMines.Core.MeasureTheory.GaugeTheory.FiniteKernelTrace


namespace TruthMines.Core.MeasureTheory.GaugeTheory.FiniteKernelTrace

noncomputable section

universe u
variable {X : Type u} [TopologicalSpace X]

/-- Ordered kernel chain with a terminal observable.  Its coordinates are
the successive sites after the fixed initial site. -/
private def chain (K : X × X → ℂ) (f : X → ℂ) :
    (n : ℕ) → X × (Fin n → X) → ℂ
  | 0, z => f z.1
  | n + 1, z => K (z.1, z.2 0) * chain K f n (z.2 0, Fin.tail z.2)

private theorem continuous_chain {K : X × X → ℂ} {f : X → ℂ}
    (hK : Continuous K) (hf : Continuous f) (n : ℕ) : Continuous (chain K f n) := by
  induction n with
  | zero => exact hf.comp continuous_fst
  | succ n ih =>
    change Continuous fun z : X × (Fin (n + 1) → X) =>
      K (z.1, z.2 0) * chain K f n (z.2 0, Fin.tail z.2)
    have h0 : Continuous (fun z : X × (Fin (n + 1) → X) => z.2 0) :=
      (continuous_apply 0).comp continuous_snd
    have ht : Continuous (fun z : X × (Fin (n + 1) → X) => Fin.tail z.2) :=
      continuous_pi fun i => (continuous_apply i.succ).comp continuous_snd
    exact (hK.comp (continuous_fst.prodMk h0)).mul (ih.comp (h0.prodMk ht))

omit [TopologicalSpace X] in
private theorem chain_eq_path (K : X × X → ℂ) (f : X → ℂ) (n : ℕ)
    (z : Fin (n + 1) → X) :
    chain K f n (z 0, Fin.tail z) =
      (∏ i : Fin n, K (z i.castSucc, z i.succ)) * f (z (Fin.last n)) := by
  induction n with
  | zero => simp [chain]
  | succ n ih =>
    rw [chain, Fin.prod_univ_succ]
    change K (z 0, z 1) * chain K f n (Fin.tail z 0, Fin.tail (Fin.tail z)) = _
    rw [ih]
    simp only [Fin.tail_def, Fin.castSucc_zero, Fin.succ_zero_eq_one,
      Fin.castSucc_succ, Fin.succ_last]
    ring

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

/-- Integrating a whole path agrees with iterated applications of the
continuous integral operator, for every initial configuration. -/
private theorem integral_chain_eq_iterate {K : X × X → ℂ}
    (hK : Continuous K) (A : C(X, ℂ) → C(X, ℂ))
    (hA : ∀ (f : C(X, ℂ)) (u : X), A f u = ∫ v, K (u, v) * f v ∂μ)
    (n : ℕ) (f : C(X, ℂ)) (u : X) :
    (∫ x, chain K f n (u, x) ∂(Measure.pi fun _ : Fin n => μ)) = (A^[n] f) u := by
  induction n generalizing u with
  | zero => simp [chain]
  | succ n ih =>
    have hF : Continuous (fun x : Fin (n + 1) → X => chain K f (n + 1) (u, x)) :=
      (continuous_chain hK f.continuous (n + 1)).comp (continuous_const.prodMk continuous_id)
    rw [integral_fin_succ μ _ hF, Function.iterate_succ_apply', hA]
    refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
    simp only [chain, Fin.cons_zero, Fin.tail_cons, integral_const_mul, ih]

private def pathPrefix (K : C(X × X, ℂ)) (n : ℕ) : C((Fin (n + 1) → X), ℂ) :=
  ⟨fun z => ∏ i : Fin n, K (z i.castSucc, z i.succ),
    continuous_finsetProd _ fun _ _ =>
      K.continuous.comp ((continuous_apply _).prodMk (continuous_apply _))⟩

private def endToStart (n : ℕ) : C((Fin (n + 1) → X), X × X) :=
  ⟨fun z => (z (Fin.last n), z 0), (continuous_apply _).prodMk (continuous_apply _)⟩

/-- Integrating a single distinguished last edge of the closed path,
regarded as a bounded linear functional of that edge. -/
private def closedPathFunctional (K : C(X × X, ℂ)) (n : ℕ) :
    C(X × X, ℂ) →L[ℂ] ℂ := by
  let Y := Fin (n + 1) → X
  let μn : Measure Y := Measure.pi fun _ => μ
  exact (L1.integralCLM' ℂ (μ := μn)).comp
    ((ContinuousMap.toLp 1 μn ℂ).comp
      ((ContinuousLinearMap.mul ℂ C(Y, ℂ) (pathPrefix K n)).comp
        (ContinuousMap.compCLM ℂ ℂ (endToStart n))))

private theorem closedPathFunctional_apply (K L : C(X × X, ℂ)) (n : ℕ) :
    closedPathFunctional μ K n L =
      ∫ z : Fin (n + 1) → X, (∏ i : Fin n, K (z i.castSucc, z i.succ)) * L (z (Fin.last n), z 0)
        ∂(Measure.pi fun _ => μ) := by
  let μn : Measure (Fin (n + 1) → X) := Measure.pi fun _ => μ
  let H : C((Fin (n + 1) → X), ℂ) := pathPrefix K n * L.comp (endToStart n)
  change L1.integralCLM' ℂ ((ContinuousMap.toLp 1 μn ℂ) H) = _
  rw [← L1.integral_eq' ℂ, L1.integral_eq_integral]
  apply integral_congr_ae
  filter_upwards [ContinuousMap.coeFn_toLp (p := 1) μn (𝕜 := ℂ) H] with z hz
  exact hz

def outerKernel (f : C(X, ℂ)) : C(X × X, ℂ) :=
  ⟨fun z => f z.1 * star (f z.2),
    (f.continuous.comp continuous_fst).mul (continuous_star.comp (f.continuous.comp continuous_snd))⟩

private theorem closedPathFunctional_outer (K : C(X × X, ℂ))
    (A : C(X, ℂ) → C(X, ℂ))
    (hA : ∀ (f : C(X, ℂ)) (u : X), A f u = ∫ v, K (u, v) * f v ∂μ)
    (n : ℕ) (f : C(X, ℂ)) :
    closedPathFunctional μ K n (outerKernel f) =
      ∫ u, star (f u) * (A^[n] f) u ∂μ := by
  rw [closedPathFunctional_apply]
  have hcont : Continuous (fun z : Fin (n + 1) → X =>
      (∏ i : Fin n, K (z i.castSucc, z i.succ)) * outerKernel f (z (Fin.last n), z 0)) :=
    (pathPrefix K n * (outerKernel f).comp (endToStart n)).continuous
  rw [integral_fin_succ μ _ hcont]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  change _ = star (f u) * (A^[n] f) u
  rw [← integral_chain_eq_iterate μ K.continuous A hA n f u, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  have hp := chain_eq_path (⇑K) (⇑f) n (Fin.cons u x)
  simp only [Fin.cons_zero, Fin.tail_cons] at hp
  change _ = star (f u) * chain K f n (u, x)
  rw [hp]
  simp only [outerKernel, ContinuousMap.coe_mk, Fin.cons_zero]
  ring

universe v w q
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
  have hg (i : I) :
      closedPathFunctional μ K n ((a i : ℂ) • outerKernel (φ i)) =
        (a i : ℂ) * ⟪v i, (T ^ n) (v i)⟫_ℂ := by
    rw [map_smul, closedPathFunctional_outer μ K A hA n (φ i), hPair, smul_eq_mul]
  have hc : HasSum (fun i => (a i : ℂ) * ⟪v i, (T ^ n) (v i)⟫_ℂ)
      (closedPathFunctional μ K n K) := by
    simpa only [Function.comp_apply, hg] using (closedPathFunctional μ K n).hasSum hK
  rw [← closedPathFunctional_apply, ← hc.tsum_eq]
  simpa only [pow_succ, mul_apply_eq_comp, ContinuousLinearMap.comp_apply] using
    TruthMines.Core.MeasureTheory.GaugeTheory.FiniteKernelTrace.hasSum_diagonal_of_rankOne a v ha hm T (T ^ n) ht e

omit [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X] [BorelSpace X] in
/-- Convert the additive periodic index used by the Wilson action to the
ordered path with its one closing edge, including the one-slice torus. -/
theorem integral_zmod_closedPath (K : X × X → ℂ) (n : ℕ) :
    (∫ z : ZMod (n + 1) → X, ∏ i : ZMod (n + 1), K (z i, z (i + 1))
      ∂(Measure.pi fun _ => μ)) =
    ∫ z : Fin (n + 1) → X,
      (∏ i : Fin n, K (z i.castSucc, z i.succ)) * K (z (Fin.last n), z 0)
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
  rw [← hp.integral_comp' (fun z => ∏ i : ZMod (n + 1), K (z i, z (i + 1)))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  change (∏ i : ZMod (n + 1), K (e z i, e z (i + 1))) = _
  rw [← r.toEquiv.prod_comp (fun j => K (e z j, e z (j + 1)))]
  simp only [RingEquiv.toEquiv_eq_coe, RingEquiv.coe_toEquiv, hadd, hv,
    Fin.prod_univ_castSucc, hi, hlast]

end
end TruthMines.Core.MeasureTheory.GaugeTheory.FiniteKernelTrace
