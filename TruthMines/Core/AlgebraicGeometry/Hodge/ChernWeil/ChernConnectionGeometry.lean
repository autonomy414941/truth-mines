module

public import TruthMines.Core.AlgebraicGeometry.Hodge.ChernWeil.ChernTraceGluing
public import TruthMines.Core.AlgebraicGeometry.Hodge.ChernWeil.ProjectorConnectionPath
public import TruthMines.Core.AlgebraicGeometry.Hodge.ChernWeil.ProjectorDegreeTwo
public import TruthMines.Core.AlgebraicGeometry.Hodge.ChernWeil.HodgeCircleType
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Abel

/-!
# Projected Chern curvature on the actual manifold

An induced Hermitian Chern connection is realized in the ambient trivial
bundle by correcting the Grassmann coefficient. Its geometry is checked
by differentiating the relative connection law in the actual charts.
-/

@[expose] public section

namespace TruthMines.Core.AlgebraicGeometry.Hodge

open Bundle Filter IsManifold Matrix Set SmoothFormMatrix
open scoped ContDiff Manifold Matrix Matrix.Norms.Operator Topology

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

local instance {a b : Type*} [Fintype a] [Fintype b] :
    NormedAddCommGroup (E →L[ℝ] Matrix a b ℂ) :=
  @ContinuousLinearMap.toNormedAddCommGroup ℝ ℝ E (Matrix a b ℂ) _ _ _ _ _ _ (RingHom.id ℝ) _

local instance {a b : Type*} [Fintype a] [Fintype b] :
    NormedSpace ℝ (E →L[ℝ] Matrix a b ℂ) :=
  @ContinuousLinearMap.toNormedSpace ℝ ℝ E (Matrix a b ℂ) _ _ _ _ _ _ (RingHom.id ℝ) _ ℝ _ _ _

local instance {a b : Type*} [Fintype a] [Fintype b] :
    IsNormableSpace ℝ (Matrix a b ℂ) :=
  ⟨⟨normSeminorm ℝ (Matrix a b ℂ), norm_withSeminorms ℝ (Matrix a b ℂ)⟩⟩

section LocalJets

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

private theorem diff_directionalFderiv {U : E → Matrix ι κ ℂ} {x : E}
    (hU : ContDiffAt ℝ ∞ U x) (u v : E) :
    DifferentiableAt ℝ (fun y => fderiv ℝ U y v) x ∧
      fderiv ℝ (fun y => fderiv ℝ U y v) x u = fderiv ℝ (fderiv ℝ U) x u v := by
  have hs : ContDiffAt ℝ ∞ (fderiv ℝ U) x := hU.fderiv_right (by simp)
  have h := (ContinuousLinearMap.apply ℝ (Matrix ι κ ℂ) v).hasFDerivAt.comp x
    (hs.differentiableAt (by simp)).hasFDerivAt
  exact ⟨h.differentiableAt, DFunLike.congr_fun h.fderiv u⟩

/-- Curvature respects a smooth intertwiner, on genuine coordinate jets.
The hypothesis is the relative connection law, not the curvature comparison. -/
private theorem connectionIntertwines_curvature
    (U : E → Matrix ι κ ℂ) (G : E → E → Matrix ι ι ℂ)
    (A : E → E → Matrix κ κ ℂ) {x : E}
    (hU : ContDiffAt ℝ ∞ U x)
    (hG : ∀ w, DifferentiableAt ℝ (fun y => G y w) x)
    (hA : ∀ w, DifferentiableAt ℝ (fun y => A y w) x)
    (hintertwine : ∀ w, (fun y => G y w * U y) =ᶠ[𝓝 x]
      (fun y => U y * A y w - fderiv ℝ U y w))
    (u v : E) :
    (fderiv ℝ (fun y => G y v) x u - fderiv ℝ (fun y => G y u) x v +
      (G x u * G x v - G x v * G x u)) * U x =
    U x * (fderiv ℝ (fun y => A y v) x u - fderiv ℝ (fun y => A y u) x v +
      (A x u * A x v - A x v * A x u)) := by
  have hU' := hU.differentiableAt (by simp)
  let U' := fderiv ℝ U x
  let U'' := fderiv ℝ (fderiv ℝ U) x
  let dG (w t : E) := fderiv ℝ (fun y => G y w) x t
  let dA (w t : E) := fderiv ℝ (fun y => A y w) x t
  have hVal (w : E) : G x w * U x = U x * A x w - U' w :=
    (hintertwine w).eq_of_nhds
  have hder (w t : E) :
      dG w t * U x = (U' t * A x w + U x * dA w t) - U'' t w - G x w * U' t := by
    have h := DFunLike.congr_fun ((hintertwine w).fderiv_eq (𝕜 := ℝ)) t
    have hProd' : DifferentiableAt ℝ (fun y => U y * A y w) x :=
      ((matrixMulRealCLM (ι := ι) (κ := κ) (τ := κ)).differentiableAt.comp x hU').clm_apply
        (hA w)
    have hU'' := diff_directionalFderiv hU t w
    have hs := DFunLike.congr_fun (fderiv_sub hProd' hU''.1) t
    change fderiv ℝ (fun y => U y * A y w - fderiv ℝ U y w) x t =
      fderiv ℝ (fun y => U y * A y w) x t -
        fderiv ℝ (fun y => fderiv ℝ U y w) x t at hs
    rw [fderiv_rectangularMatrix_mul (hG w) hU', hs,
      fderiv_rectangularMatrix_mul hU' (hA w), hU''.2] at h
    exact eq_sub_iff_add_eq.mpr h
  have hprod (w t : E) :
      (G x w * G x t) * U x = (U x * A x w - U' w) * A x t - G x w * U' t := by
    rw [Matrix.mul_assoc, hVal t, Matrix.mul_sub, ← Matrix.mul_assoc, hVal w]
  change (dG v u - dG u v + (G x u * G x v - G x v * G x u)) * U x =
     U x * (dA v u - dA u v + (A x u * A x v - A x v * A x u))
  rw [Matrix.add_mul, Matrix.sub_mul, Matrix.sub_mul,
    hder v u, hder u v, hprod u v, hprod v u]
  have hS : U'' u v = U'' v u := hU.isSymmSndFDerivAt (by simp) u v
  rw [hS]
  simp only [Matrix.mul_add, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  abel


end LocalJets

section CoordinateEvaluation

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

/-- Evaluation of an actual coordinate representative on model tangent vectors. -/
private def evalChartForm (x : M) (y : E) {k : ℕ} (w : Fin k → E) : SmoothForm E M k →ₗ[ℝ] ℂ where
  toFun a := chartForm a.field x y w
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem evalChartForm_center {k : ℕ} (a : SmoothForm E M k) (x : M) (w : Fin k → E) :
    evalChartForm x (chartAt E x x) w a = a.field x w := by
  have hx : x ∈ (chartAt E x).source := mem_chart_source E x
  have h := (mdifferentiable_chart (I := 𝓘(ℝ, E)) x).symm_comp_deriv hx
  have hcenter : mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (chartAt E x : M → E) x = ContinuousLinearMap.id ℝ E :=
    mfderiv_extChartAt_self (I := 𝓘(ℝ,E)) (x := x)
  rw [hcenter] at h
  erw [ContinuousLinearMap.comp_id] at h
  change chartForm a.field x (chartAt E x x) w = _
  rw [chartForm_apply, (chartAt E x).left_inv hx]
  change a.field x (fun i =>
    mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) ((chartAt E x).symm : E → M) (chartAt E x x) (w i)) = _
  rw [show (fun i =>
    mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) ((chartAt E x).symm : E → M) (chartAt E x x) (w i)) = w from
      funext (fun i => DFunLike.congr_fun h (w i))]

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
private theorem evalChartForm_zero (a : SmoothForm E M 0) (x : M) (y : E) :
    evalChartForm x y Fin.elim0 a = a.field ((chartAt E x).symm y) Fin.elim0 := by
  change chartForm a.field x y Fin.elim0 = _
  rw [chartForm_apply]
  congr 1
  exact Subsingleton.elim _ _

private theorem evalChartForm_dZero (a : SmoothForm E M 0) (x : M) {y : E}
    (hy : y ∈ (chartAt E x).target) (u : E) :
    evalChartForm x y (fun _ : Fin 1 => u) a.exteriorDerivative =
      fderiv ℝ (fun z => a.field ((chartAt E x).symm z) Fin.elim0) y u := by
  change chartForm (exteriorDerivativeField a) x y (fun _ : Fin 1 => u) = _
  rw [chartForm_exteriorDerivativeField a x hy, extDeriv_apply
    ((a.contDiffAt_chartForm x hy).differentiableAt (by simp)), Fin.sum_univ_one]
  simp only [Fin.val_zero, pow_zero, one_smul]
  congr 2
  funext z
  rw [chartForm_apply]
  congr 1
  exact Subsingleton.elim _ _

variable [FiniteDimensional ℝ E]
variable {r s t : Type*}

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
private theorem chartWedge_zero_left {k : ℕ} [Fintype s]
    (A : Matrix r s (SmoothForm E M 0)) (B : Matrix s t (SmoothForm E M k))
    (x : M) (y : E) (w : Fin k → E) :
    (wedge A B).map (evalChartForm x y (w ∘ finCongr (Nat.zero_add k))) =
      A.map (evalChartForm x y Fin.elim0) * B.map (evalChartForm x y w) := by
  ext1 i j
  simp only [Matrix.map_apply, wedge_apply, map_sum, Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro h _
  change chartForm (wedgeField (A i h).field (B h j).field) x y (w ∘ finCongr (Nat.zero_add k)) = _
  rw [chartForm_wedgeField]
  exact wedgeCovector_degreeZero_eval (chartForm (A i h).field x y) (chartForm (B h j).field x y) w

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
private theorem chartWedge_zero_one_left [Fintype s]
    (A : Matrix r s (SmoothForm E M 0)) (B : Matrix s t (SmoothForm E M 1))
    (x : M) (y u : E) :
    (wedge A B).map (evalChartForm x y (fun _ : Fin 1 => u)) =
      A.map (evalChartForm x y Fin.elim0) * B.map (evalChartForm x y (fun _ : Fin 1 => u)) := by
  have h := chartWedge_zero_left A B x y (fun _ : Fin 1 => u)
  have e : (fun _ : Fin 1 => u) ∘ finCongr (Nat.zero_add 1) = (fun _ : Fin 1 => u) := rfl
  rw [e] at h
  exact h

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
private theorem chartWedge_one_zero_right [Fintype s]
    (A : Matrix r s (SmoothForm E M 1)) (B : Matrix s t (SmoothForm E M 0))
    (x : M) (y u : E) :
    (wedge A B).map (evalChartForm x y (fun _ : Fin 1 => u)) =
      A.map (evalChartForm x y (fun _ : Fin 1 => u)) * B.map (evalChartForm x y Fin.elim0) := by
  ext1 i j
  simp only [Matrix.map_apply, wedge_apply, map_sum, Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro h _
  have he : (A i h).wedge (B h j) = (B h j).wedge (A i h) := by
    have hs := SmoothForm.wedge_swap (B h j) (A i h)
    change (A i h).wedge (B h j) = ((-1 : ℝ) ^ (0 * 1)) • (B h j).wedge (A i h) at hs
    simpa only [Nat.zero_mul, pow_zero, one_smul] using hs
  rw [he, mul_comm]
  change chartForm (wedgeField (B h j).field (A i h).field) x y (fun _ : Fin 1 => u) = _
  rw [chartForm_wedgeField]
  exact wedgeCovector_degreeZero_eval (chartForm (B h j).field x y) (chartForm (A i h).field x y) (fun _ => u)

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
private theorem fieldWedge_one_one [Fintype s]
    (A : Matrix r s (SmoothForm E M 1)) (B : Matrix s t (SmoothForm E M 1)) (x : M) (u v : E) :
    (wedge A B).map (evalForm x ![u,v]) =
      A.map (evalForm x (fun _ : Fin 1 => u)) * B.map (evalForm x (fun _ : Fin 1 => v)) -
      A.map (evalForm x (fun _ : Fin 1 => v)) * B.map (evalForm x (fun _ : Fin 1 => u)) := by
  ext1 i j
  simp only [Matrix.map_apply, wedge_apply, map_sum, Matrix.mul_apply, Matrix.sub_apply]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro h _
  exact wedge_degreeOne_field (A i h) (B h j) x u v

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
private theorem fieldWedge_two_zero_right [Fintype s] (B : Matrix r s (SmoothForm E M 2))
    (P : Matrix s t (SmoothForm E M 0)) (x : M) (u v : E) :
    (wedge B P).map (evalForm x ![u,v]) =
      B.map (evalForm x ![u,v]) * P.map (evalDegreeZero x) := by
  ext1 i j
  simp only [Matrix.map_apply, wedge_apply, map_sum, Matrix.mul_apply,
    evalDegreeZero_apply, evalForm_apply]
  apply Finset.sum_congr rfl
  intro h _
  have he : (B i h).wedge (P h j) = (P h j).wedge (B i h) := by
    have hs := SmoothForm.wedge_swap (P h j) (B i h)
    change (B i h).wedge (P h j) = ((-1 : ℝ) ^ (0 * 2)) • (P h j).wedge (B i h) at hs
    simpa only [Nat.zero_mul, pow_zero, one_smul] using hs
  rw [he, mul_comm]
  exact wedge_degreeZero_field (P h j) (B i h) x ![u,v]

omit [FiniteDimensional ℝ E] in
private theorem chartMatrix_dZero [Fintype r] [Fintype s]
    (P : Matrix r s (SmoothForm E M 0)) (x : M) {y : E} (hy : y ∈ (chartAt E x).target)
    (p : E → Matrix r s ℂ) (hp : DifferentiableAt ℝ p y)
    (h : (fun z => P.map (evalChartForm x z Fin.elim0)) =ᶠ[𝓝 y] p) (u : E) :
    (exteriorDerivative P).map (evalChartForm x y (fun _ : Fin 1 => u)) = fderiv ℝ p y u := by
  ext1 i j
  have e : (fun z => (P i j).field ((chartAt E x).symm z) Fin.elim0) =ᶠ[𝓝 y]
      (fun z => p z i j) := h.mono (fun z hz => by
    change (P i j).field ((chartAt E x).symm z) Fin.elim0 = p z i j
    rw [← evalChartForm_zero (P i j) x z]
    exact congrArg (fun A : Matrix r s ℂ => A i j) hz)
  simp only [Matrix.map_apply, exteriorDerivative_apply]
  rw [evalChartForm_dZero (P i j) x hy, e.fderiv_eq (𝕜 := ℝ), fderiv_matrix_entry hp]

omit [FiniteDimensional ℝ E] in
private theorem fieldMatrix_dOne [Fintype r] [Fintype s]
    (C : Matrix r s (SmoothForm E M 1)) (x : M)
    (G : E → E → Matrix r s ℂ)
    (hG : ∀ u, DifferentiableAt ℝ (fun y => G y u) (chartAt E x x))
    (h : ∀ u, (fun z => C.map (evalChartForm x z (fun _ : Fin 1 => u))) =ᶠ[𝓝 (chartAt E x x)]
      (fun z => G z u)) (u v : E) :
    (exteriorDerivative C).map (evalForm x ![u,v]) =
      fderiv ℝ (fun z => G z v) (chartAt E x x) u -
        fderiv ℝ (fun z => G z u) (chartAt E x x) v := by
  ext1 i j
  let y := chartAt E x x
  have hy : y ∈ (chartAt E x).target := (chartAt E x).map_source (mem_chart_source E x)
  have hi (w : E) : (fun z => chartForm (C i j).field x z (fun _ : Fin 1 => w)) =ᶠ[𝓝 y]
      (fun z => G z w i j) := (h w).mono (fun z hz =>
        congrArg (fun A : Matrix r s ℂ => A i j) hz)
  simp only [Matrix.map_apply, exteriorDerivative_apply, Matrix.sub_apply, evalForm_apply]
  rw [← evalChartForm_center ((C i j).exteriorDerivative) x ![u,v]]
  change chartForm (exteriorDerivativeField (C i j)) x y ![u,v] = _
  rw [chartForm_exteriorDerivativeField (C i j) x hy,
    extDeriv_apply (((C i j).contDiffAt_chartForm x hy).differentiableAt (by simp)), Fin.sum_univ_two]
  have h0 : (fun z => chartForm (C i j).field x z ((0 : Fin 2).removeNth (![u,v]))) =
    fun z => chartForm (C i j).field x z (fun _ : Fin 1 => v) := by
    funext z
    congr 1
    funext w
    fin_cases w
    rfl
  have h1 : (fun z => chartForm (C i j).field x z ((1 : Fin 2).removeNth (![u,v]))) =
    fun z => chartForm (C i j).field x z (fun _ : Fin 1 => u) := by
    funext z
    congr 1
    funext w
    fin_cases w
    rfl
  rw [h0, h1]
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul, neg_one_smul,
    Matrix.cons_val_zero, Matrix.cons_val_one, sub_eq_add_neg]
  rw [(hi v).fderiv_eq (𝕜 := ℝ), (hi u).fderiv_eq (𝕜 := ℝ),
    fderiv_matrix_entry (hG v), fderiv_matrix_entry (hG u)]


omit [FiniteDimensional ℝ E] in
private theorem matrixOneForm_ext {B D : Matrix r s (SmoothForm E M 1)}
    (h : ∀ (x : M) (u : E), B.map (evalChartForm x (chartAt E x x) (fun _ : Fin 1 => u)) =
      D.map (evalChartForm x (chartAt E x x) (fun _ : Fin 1 => u))) : B = D := by
  ext1 i j
  apply SmoothForm.ext
  funext x
  apply ContinuousAlternatingMap.ext
  intro v
  have hv : (fun _ : Fin 1 => v 0) = v := by
    funext k
    exact congrArg v (Subsingleton.elim 0 k)
  have e := congrArg (fun W : Matrix r s ℂ => W i j) (h x (v 0))
  change evalChartForm x (chartAt E x x) (fun _ : Fin 1 => v 0) (B i j) =
    evalChartForm x (chartAt E x x) (fun _ : Fin 1 => v 0) (D i j) at e
  have hB := evalChartForm_center (B i j) x (fun _ : Fin 1 => v 0)
  have hD := evalChartForm_center (D i j) x (fun _ : Fin 1 => v 0)
  have eq := hB.symm.trans (e.trans hD)
  exact (congrArg ((B i j).field x) hv.symm).trans (eq.trans (congrArg ((D i j).field x) hv))

end CoordinateEvaluation

section FrameNeighborhood

variable {M F : Type*} [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]

omit [NormedSpace ℝ E] in
private theorem nearbyFrame (e : Trivialization F (π F V)) {x : M} {y : E}
    (hy : y ∈ (chartAt E x).target) (he : (chartAt E x).symm y ∈ e.baseSet) :
    ∀ᶠ z in 𝓝 y, z ∈ (chartAt E x).target ∧ (chartAt E x).symm z ∈ e.baseSet := by
  filter_upwards [(chartAt E x).open_target.mem_nhds hy,
    (chartAt E x).continuousAt_symm hy (e.open_baseSet.mem_nhds he)] with z hz hw
  exact ⟨hz, hw⟩

end FrameNeighborhood

section IntertwiningLaw

variable [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]

private theorem localAmbientConnection_intertwines
    {U : E → Matrix ι κ ℂ} {W : E → Matrix κ ι ℂ} {H Hi : E → Matrix κ κ ℂ}
    {x : E} (hU : DifferentiableAt ℝ U x) (hW : DifferentiableAt ℝ W x)
    (hWU : (fun z => W z * U z) =ᶠ[𝓝 x] (fun _ => 1)) (u : E) :
    let P := fun z => U z * W z
    let A := chernConnectionCoeff H Hi x u
    (P x * fderiv ℝ P x u - fderiv ℝ P x u * P x +
      ambientConnectionCorrection U W H Hi x u) * U x =
        U x * A - fderiv ℝ U x u := by
  let P := fun z => U z * W z
  let S := fderiv ℝ P x u
  let A := chernConnectionCoeff H Hi x u
  let U' := fderiv ℝ U x u
  let W' := fderiv ℝ W x u
  change (P x * S - S * P x + ambientConnectionCorrection U W H Hi x u) * U x = _
  have hw : W x * U x = 1 := hWU.eq_of_nhds
  have hW' : W' * U x = -(W x * U') := by
    have hd := DFunLike.congr_fun (hWU.fderiv_eq (𝕜 := ℝ)) u
    rw [fderiv_rectangularMatrix_mul hW hU] at hd
    have hzero : fderiv ℝ (fun _ : E => (1 : Matrix κ κ ℂ)) x u = 0 := by simp
    rw [hzero] at hd
    exact eq_neg_iff_add_eq_zero.mpr hd
  have hPU : P x * U x = U x := by
    change (U x * W x) * U x = U x
    rw [Matrix.mul_assoc, hw, Matrix.mul_one]
  have hP : P x * P x = P x := by
    change P x * (U x * W x) = U x * W x
    rw [← Matrix.mul_assoc, hPU]
  have hS : S * U x = U' - P x * U' := by
    change fderiv ℝ (fun z => U z * W z) x u * U x = _
    rw [fderiv_rectangularMatrix_mul hU hW, Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_assoc,
      hw, Matrix.mul_one, hW', Matrix.mul_neg, ← Matrix.mul_assoc, sub_eq_add_neg]
  have hPS : (P x * S) * U x = 0 := by
    rw [Matrix.mul_assoc, hS, Matrix.mul_sub, ← Matrix.mul_assoc, hP, sub_self]
  have hD : ambientConnectionCorrection U W H Hi x u * U x = U x * A - P x * U' := by
    rw [ambientConnectionCorrection_apply, Matrix.mul_assoc, hw, Matrix.mul_one,
      Matrix.mul_sub, ← Matrix.mul_assoc]
  rw [Matrix.add_mul, Matrix.sub_mul, hPS, Matrix.mul_assoc S, hPU, hS, hD]
  change 0 - (U' - P x * U') + (U x * A - P x * U') = U x * A - U'
  abel

end IntertwiningLaw

namespace WeightedBundleCharts

variable {M ι κ : Type*} [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [IsManifold 𝓘(ℂ,E) ∞ M]
  [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {V : M → Type*} [TopologicalSpace (TotalSpace (κ → ℂ) V)] [∀ x, TopologicalSpace (V x)]
  [∀ x, AddCommMonoid (V x)] [∀ x, Module ℝ (V x)] [∀ x, Module ℂ (V x)]
  [FiberBundle (κ → ℂ) V] [VectorBundle ℝ (κ → ℂ) V] [VectorBundle ℂ (κ → ℂ) V]
  [ContMDiffVectorBundle ∞ (κ → ℂ) V 𝓘(ℝ,E)] [ContMDiffVectorBundle ∞ (κ → ℂ) V 𝓘(ℂ,E)]

local notation "Charts" => WeightedBundleCharts (E := E) (κ := κ) V ι
local notation "Frame" => Trivialization (κ → ℂ) (π (κ → ℂ) V)
local notation "nmat" => Matrix (ι × κ) (ι × κ)

/-- The actual ambient extension of the induced Chern connection. -/
def ambientChernConnection (c : Charts) : nmat (SmoothForm E M 1) :=
  ambientGrassmannConnection c.projector + c.globalChernAmbientDifference

/-- The projected endpoint curvature, which acts only on the split image. -/
def projectedChernCurvature (c : Charts) : nmat (SmoothForm E M 2) :=
  wedge (smoothMatrixCurvature c.ambientChernConnection) c.projector

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E] [IsManifold 𝓘(ℂ,E) ∞ M]
  [ContMDiffVectorBundle ∞ (κ → ℂ) V 𝓘(ℂ,E)] in
private theorem chartProjector_germ (c : Charts) (e : Frame) [MemTrivializationAtlas e]
    {x : M} {y : E} (hy : y ∈ (chartAt E x).target)
    (he : (chartAt E x).symm y ∈ e.baseSet) :
    (fun z => c.projector.map (evalChartForm x z Fin.elim0)) =ᶠ[𝓝 y]
      (fun z => c.frameInclusion e ((chartAt E x).symm z) *
        c.frameRetraction e ((chartAt E x).symm z)) := by
  filter_upwards [nearbyFrame e hy he] with z hz
  ext1 i j
  change evalChartForm x z Fin.elim0 (c.projector i j) = _
  rw [evalChartForm_zero]
  exact (c.frameInclusion_mul_frameRetraction e hz.2 i j).symm


/-- The descended correction vanishes on the complement of the projector, on both sides. -/
theorem globalChernAmbientDifference_supported (c : Charts) :
    wedge c.projector c.globalChernAmbientDifference = c.globalChernAmbientDifference ∧
    wedge c.globalChernAmbientDifference c.projector = c.globalChernAmbientDifference := by
  have h (x : M) (u : E) :
      let y := chartAt E x x
      let f₀ := evalChartForm x y (Fin.elim0 : Fin 0 → E)
      let f₁ := evalChartForm x y (fun _ : Fin 1 => u)
      c.projector.map f₀ * c.globalChernAmbientDifference.map f₁ = c.globalChernAmbientDifference.map f₁ ∧
      c.globalChernAmbientDifference.map f₁ * c.projector.map f₀ = c.globalChernAmbientDifference.map f₁ := by
    dsimp only
    let y := chartAt E x x
    let e := trivializationAt (κ → ℂ) V x
    let _ : MemTrivializationAtlas e :=
      inferInstanceAs (MemTrivializationAtlas (trivializationAt (κ → ℂ) V x))
    let U := c.frameInclusion e ∘ (chartAt E x).symm
    let W := c.frameRetraction e ∘ (chartAt E x).symm
    let H := c.chartGram e x
    let Hi := fun z => (H z)⁻¹
    have hy : y ∈ (chartAt E x).target := (chartAt E x).map_source (mem_chart_source E x)
    have hx : (chartAt E x).symm y = x := (chartAt E x).left_inv (mem_chart_source E x)
    have he : (chartAt E x).symm y ∈ e.baseSet := hx.symm ▸ mem_baseSet_trivializationAt (κ → ℂ) V x
    have hP : c.projector.map (evalChartForm x y Fin.elim0) = U y * W y :=
      (c.chartProjector_germ e hy he).eq_of_nhds
    have hD : c.globalChernAmbientDifference.map (evalChartForm x y (fun _ : Fin 1 => u)) =
        U y * (chernConnectionCoeff H Hi y u - W y * fderiv ℝ U y u) * W y := by
      ext1 i j
      have hc := c.chartForm_globalChernAmbientDifference e i j hy he u
      change evalChartForm x y (fun _ : Fin 1 => u) (c.globalChernAmbientDifference i j) =
        ambientConnectionCorrection U W H Hi y u i j at hc
      rw [ambientConnectionCorrection_apply] at hc
      exact hc
    rw [hP, hD]
    let D := chernConnectionCoeff H Hi y u - W y * fderiv ℝ U y u
    have hWU : W y * U y = 1 := c.frameRetraction_mul_frameInclusion e he
    constructor
    · calc
        (U y * W y) * (U y * D * W y) = U y * (W y * U y) * D * W y := by
          simp only [Matrix.mul_assoc]
        _ = _ := by rw [hWU, Matrix.mul_one]
    · calc
        (U y * D * W y) * (U y * W y) = U y * D * (W y * U y) * W y := by
          simp only [Matrix.mul_assoc]
        _ = _ := by rw [hWU, Matrix.mul_one]
  constructor <;> apply matrixOneForm_ext
  · intro x u
    exact (chartWedge_zero_one_left c.projector _ x (chartAt E x x) u).trans (h x u).1
  · intro x u
    exact (chartWedge_one_zero_right _ c.projector x (chartAt E x x) u).trans (h x u).2

private def localAmbientConnection (c : Charts) (e : Frame) [MemTrivializationAtlas e]
    (x : M) (y u : E) : nmat ℂ :=
  let P := fun z => c.frameInclusion e ((chartAt E x).symm z) *
    c.frameRetraction e ((chartAt E x).symm z)
  P y * fderiv ℝ P y u - fderiv ℝ P y u * P y + c.chartAmbientDifference e x y u

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℂ,E) ∞ M]
  [ContMDiffVectorBundle ∞ (κ → ℂ) V 𝓘(ℂ,E)] in
private theorem localAmbientConnection_differentiable (c : Charts) (e : Frame)
    [MemTrivializationAtlas e] {x : M} {y : E} (hy : y ∈ (chartAt E x).target)
    (he : (chartAt E x).symm y ∈ e.baseSet) (u : E) :
    DifferentiableAt ℝ (fun z => c.localAmbientConnection e x z u) y := by
  let P := fun z => c.frameInclusion e ((chartAt E x).symm z) *
    c.frameRetraction e ((chartAt E x).symm z)
  have hP : ContDiffAt ℝ ∞ P y :=
    contDiffAt_rectangularMatrix_mul (c.contDiffAt_chartFrameInclusion e hy he)
      (c.contDiffAt_chartFrameRetraction e hy he)
  have hP' : ContDiffAt ℝ ∞ (fun z => fderiv ℝ P z u) y :=
    (ContinuousLinearMap.apply ℝ (nmat ℂ) u).contDiff.contDiffAt.comp y (hP.fderiv_right (by simp))
  have hD : ContDiffAt ℝ ∞ (fun z => c.chartAmbientDifference e x z u) y :=
    (ContinuousLinearMap.apply ℝ (nmat ℂ) u).contDiff.contDiffAt.comp y
      (c.chartAmbientDifference_smooth e x hy he)
  exact (((contDiffAt_rectangularMatrix_mul hP hP').sub
    (contDiffAt_rectangularMatrix_mul hP' hP)).add hD).differentiableAt (by simp)

private theorem chartAmbientChernConnection (c : Charts) (e : Frame) [MemTrivializationAtlas e]
    {x : M} {y : E} (hy : y ∈ (chartAt E x).target) (he : (chartAt E x).symm y ∈ e.baseSet)
    (u : E) :
    c.ambientChernConnection.map (evalChartForm x y (fun _ : Fin 1 => u)) =
      c.localAmbientConnection e x y u := by
  let p := fun z => c.frameInclusion e ((chartAt E x).symm z) *
    c.frameRetraction e ((chartAt E x).symm z)
  have hp := (contDiffAt_rectangularMatrix_mul (c.contDiffAt_chartFrameInclusion e hy he)
      (c.contDiffAt_chartFrameRetraction e hy he)).differentiableAt (by simp)
  have hproj := c.chartProjector_germ e hy he
  have hD := chartMatrix_dZero c.projector x hy p hp hproj u
  let f : nmat (SmoothForm E M 1) →+ nmat ℂ :=
    (evalChartForm x y (fun _ : Fin 1 => u)).toAddMonoidHom.mapMatrix
  have hLeft : f (wedge c.projector (exteriorDerivative c.projector)) =
      p y * (fderiv ℝ p y) u := by
    change (wedge c.projector (exteriorDerivative c.projector)).map
      (evalChartForm x y (fun _ : Fin 1 => u)) = _
    exact (chartWedge_zero_one_left c.projector _ x y u).trans
      (congrArg₂ (· * ·) hproj.eq_of_nhds hD)
  have hRight : f (wedge (exteriorDerivative c.projector) c.projector) =
      (fderiv ℝ p y) u * p y := by
    change (wedge (exteriorDerivative c.projector) c.projector).map
      (evalChartForm x y (fun _ : Fin 1 => u)) = _
    exact (chartWedge_one_zero_right _ c.projector x y u).trans
      (congrArg₂ (· * ·) hD hproj.eq_of_nhds)
  have hCorr : f c.globalChernAmbientDifference = c.chartAmbientDifference e x y u := by
    ext1 i j
    exact c.chartForm_globalChernAmbientDifference e i j hy he u
  let L : nmat (SmoothForm E M 1) := wedge c.projector (exteriorDerivative c.projector)
  let R : nmat (SmoothForm E M 1) := wedge (exteriorDerivative c.projector) c.projector
  have hsub : f (L - R) = f L - f R := f.map_sub L R
  change f (L - R + c.globalChernAmbientDifference) =
    p y * fderiv ℝ p y u - fderiv ℝ p y u * p y + c.chartAmbientDifference e x y u
  calc
    _ = (f L - f R) + f c.globalChernAmbientDifference :=
      (f.map_add (L - R) c.globalChernAmbientDifference).trans
        (congrArg (fun W : nmat ℂ => W + f c.globalChernAmbientDifference) hsub)
    _ = _ := congrArg₂ (· + ·) (congrArg₂ (· - ·) hLeft hRight) hCorr


private theorem projectedChernCurvature_eval (c : Charts) (e : Frame) [MemTrivializationAtlas e]
    {x : M} (he : x ∈ e.baseSet) (u v : E) :
    let y := chartAt E x x
    let H := c.chartGram e x
    let Hi := fun z => (H z)⁻¹
    c.projectedChernCurvature.map (evalForm x ![u,v]) =
      c.frameInclusion e x * chernLocalCurvature H Hi y u v * c.frameRetraction e x := by
  dsimp only
  let y := chartAt E x x
  let U := c.frameInclusion e ∘ (chartAt E x).symm
  let W := c.frameRetraction e ∘ (chartAt E x).symm
  let H := c.chartGram e x
  let Hi := fun z => (H z)⁻¹
  let G := c.localAmbientConnection e x
  let A := chernConnectionCoeff H Hi
  have hy : y ∈ (chartAt E x).target := (chartAt E x).map_source (mem_chart_source E x)
  have hx : (chartAt E x).symm y = x := (chartAt E x).left_inv (mem_chart_source E x)
  have he' : (chartAt E x).symm y ∈ e.baseSet := hx.symm ▸ he
  have hU := c.contDiffAt_chartFrameInclusion e hy he'
  have hW := c.contDiffAt_chartFrameRetraction e hy he'
  have hH : ContDiffAt ℝ ∞ H y := contDiffAt_gram hU
  have hHi : ContDiffAt ℝ ∞ Hi y := contDiffAt_gram_inverse hU _
    (c.frameRetraction_mul_frameInclusion e he')
  have hAd (w : E) : DifferentiableAt ℝ (fun z => A z w) y :=
    (ContinuousLinearMap.apply ℝ (Matrix κ κ ℂ) w).differentiableAt.comp y
      ((contDiffAt_chernConnectionOneForm hH hHi).differentiableAt (by simp))
  have hGd := c.localAmbientConnection_differentiable e hy he'
  have hInter (w : E) :
      (fun z => G z w * U z) =ᶠ[𝓝 y] (fun z => U z * A z w - fderiv ℝ U z w) := by
    filter_upwards [nearbyFrame e hy he'] with z hz
    have hUs := (c.contDiffAt_chartFrameInclusion e hz.1 hz.2).differentiableAt (by simp)
    have hWs := (c.contDiffAt_chartFrameRetraction e hz.1 hz.2).differentiableAt (by simp)
    have hWU : (fun t => W t * U t) =ᶠ[𝓝 z] (fun _ => 1) :=
      (nearbyFrame e hz.1 hz.2).mono fun _ ht => c.frameRetraction_mul_frameInclusion e ht.2
    exact localAmbientConnection_intertwines (H := H) (Hi := Hi) hUs hWs hWU w
  have hGerm (w : E) :
      (fun z => c.ambientChernConnection.map (evalChartForm x z (fun _ : Fin 1 => w))) =ᶠ[𝓝 y]
      (fun z => G z w) :=
    (nearbyFrame e hy he').mono fun z hz => c.chartAmbientChernConnection e hz.1 hz.2 w
  have evalG (w : E) : c.ambientChernConnection.map (evalForm x (fun _ : Fin 1 => w)) = G y w := by
    have h := (hGerm w).eq_of_nhds
    ext1 i j
    have a := congrArg (fun T : nmat ℂ => T i j) h
    change evalChartForm x y (fun _ : Fin 1 => w) (c.ambientChernConnection i j) = _ at a
    rw [evalChartForm_center] at a
    exact a
  have evalP : c.projector.map (evalDegreeZero x) = U y * W y := by
    ext1 i j
    simpa only [Matrix.map_apply, evalDegreeZero_apply, U, W, Function.comp_apply, hx] using
      (c.frameInclusion_mul_frameRetraction e he i j).symm
  let A₁ := c.ambientChernConnection
  let lift : nmat (SmoothForm E M 2) →+ nmat ℂ :=
    (evalForm x ![u,v]).toAddMonoidHom.mapMatrix
  have evalF : lift (smoothMatrixCurvature A₁) =
      fderiv ℝ (fun z => G z v) y u - fderiv ℝ (fun z => G z u) y v +
        (G y u * G y v - G y v * G y u) := by
    change lift (exteriorDerivative A₁ + wedge A₁ A₁) = _
    rw [map_add]
    have hL := fieldMatrix_dOne A₁ x G hGd hGerm u v
    have hR := fieldWedge_one_one A₁ A₁ x u v
    rw [evalG, evalG] at hR
    exact congrArg₂ (· + ·) hL hR
  have hcurv := connectionIntertwines_curvature U G A hU hGd hAd hInter u v
  rw [projectedChernCurvature, fieldWedge_two_zero_right, evalP, ← Matrix.mul_assoc]
  change lift (smoothMatrixCurvature A₁) * U y * W y = _
  rw [evalF, hcurv]
  change U y * chernLocalCurvature H Hi y u v * W y = _
  dsimp only [U, W, Function.comp_apply]
  rw [hx]

/-- The genuine projected Chern curvature has type `(1,1)` in every entry. -/
theorem projectedChernCurvature_type11 (c : Charts) (i j : ι × κ) :
    (c.projectedChernCurvature i j).HasHodgeType 1 := by
  apply SmoothForm.hasHodgeType11_of_complexStructure
  intro x u v
  let e := trivializationAt (κ → ℂ) V x
  let _ : MemTrivializationAtlas e :=
    inferInstanceAs (MemTrivializationAtlas (trivializationAt (κ → ℂ) V x))
  let y := chartAt E x x
  let U := c.frameInclusion e ∘ (chartAt E x).symm
  let W := c.frameRetraction e ∘ (chartAt E x).symm
  let H := c.chartGram e x
  let Hi := fun z => (H z)⁻¹
  have he : x ∈ e.baseSet := mem_baseSet_trivializationAt (κ → ℂ) V x
  have hy : y ∈ (chartAt E x).target := (chartAt E x).map_source (mem_chart_source E x)
  have hx : (chartAt E x).symm y = x := (chartAt E x).left_inv (mem_chart_source E x)
  have he' : (chartAt E x).symm y ∈ e.baseSet := hx.symm ▸ he
  have hVU : W y * U y = 1 := c.frameRetraction_mul_frameInclusion e he'
  have hU : ContDiffAt ℝ ∞ U y := c.contDiffAt_chartFrameInclusion e hy he'
  have hH : ContDiffAt ℝ ∞ H y := contDiffAt_gram hU
  have hHi : ContDiffAt ℝ ∞ Hi y := contDiffAt_gram_inverse hU _ hVU
  have hl : (fun t => Hi t * H t) =ᶠ[𝓝 y] (fun _ => 1) := by
    refine (nearbyFrame e hy he').mono fun t ht => ?_
    have hVU' : W t * U t = 1 := c.frameRetraction_mul_frameInclusion e ht.2
    exact Matrix.nonsing_inv_mul (H t) ((Matrix.isUnit_iff_isUnit_det _).mp
      (gram_isUnit_of_leftInverse (U t) (W t) hVU'))
  have hr : H y * Hi y = 1 := Matrix.mul_nonsing_inv (H y) ((Matrix.isUnit_iff_isUnit_det _).mp
    (gram_isUnit_of_leftInverse (U y) (W y) hVU))
  have hp (a b : E) : Matrix.vecCons a (fun _ : Fin 1 => b) = ![a,b] := by
    funext i
    fin_cases i <;> rfl
  have hcurv : chernLocalCurvature H Hi y (Complex.I • u) (Complex.I • v) =
      chernLocalCurvature H Hi y u v := chernLocalCurvature_type11_of_smooth hH hHi hl hr
  have hL := c.projectedChernCurvature_eval e he (Complex.I • u) (Complex.I • v)
  have hR := c.projectedChernCurvature_eval e he u v
  have hType := hL.trans ((congrArg
    (fun b : Matrix κ κ ℂ => c.frameInclusion e x * b * c.frameRetraction e x) hcurv).trans hR.symm)
  let B := (c.projectedChernCurvature i j).field x
  have hm : B ![Complex.I • u, Complex.I • v] = B ![u,v] :=
    congrArg (fun W : nmat ℂ => W i j) hType
  exact (congrArg B (hp (Complex.I • u) (Complex.I • v))).trans
    (hm.trans (congrArg B (hp u v).symm))

end WeightedBundleCharts
end
end TruthMines.Core.AlgebraicGeometry.Hodge
