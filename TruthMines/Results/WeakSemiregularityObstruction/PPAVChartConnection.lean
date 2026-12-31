module

import all TruthMines.Results.WeakSemiregularityObstruction.PPAVAtiyahProducts
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVAmbientAtiyah
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVMatrixProducts
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVNativeExtComparison
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVTwoTermComplex
import all TruthMines.Core.AlgebraicGeometry.Hodge.ChernWeil.ChernTraceGluing
import all TruthMines.Core.AlgebraicGeometry.Hodge.ChernWeil.ChernTraceLocal
import all TruthMines.Core.AlgebraicGeometry.Hodge.ChernWeil.ChernConnectionLocal

import all TruthMines.Results.WeakSemiregularityObstruction.PPAVNativeMatrixBridge
import TruthMines.Core.AlgebraicGeometry.Hodge.ComplexTori.DeRhamAveraging

import all TruthMines.Results.WeakSemiregularityObstruction.ThetaKernelSimplicity
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVWeakSemiregularity
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVSecondOrderObstruction

namespace TruthMines.Results.WeakSemiregularityObstruction

open Bundle Set Filter Complex TruthMines.Core.AlgebraicGeometry.Hodge
open TruthMines.Core.AlgebraicGeometry.Hodge.TorusHodge
open TruthMines.Core.AlgebraicGeometry.Hodge.TorusHodge.Spectral
open TruthMines.Core.AlgebraicGeometry.Hodge.TorusHodgeRiemann
open scoped BigOperators ContDiff Manifold Matrix Topology DirectSum TensorProduct ExteriorAlgebra Matrix.Norms.Operator
noncomputable section

set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency false



section ActualConnectionComparison

variable {g : ℕ} (hg : 3 ≤ g)
local notation "PV" => AbelianCover g
local notation "L₀" => PolarizedPeriodData.L₀ (ppavPeriodData g)
local notation "X" => ComplexTorus L₀
local notation "E" => ppavWitnessBundle g hg
local notation "Q" => (QuotientAddGroup.mk (s:=(Submodule.toAddSubgroup L₀)))
local notation "G" => ttG hg
local notation "R" => ttR hg
local notation "P" => ttP hg
local notation "T" => ppavNativeTransitionMatrix L₀ E
local instance : DiscreteTopology L₀ := (ppavPeriodData g).fiberDiscrete 0
local instance : IsZLattice ℝ L₀ := (ppavPeriodData g).fiberLattice 0
local instance : ChartedSpace PV X := torusChartedSpace L₀
local instance : IsManifold 𝓘(ℝ, PV) ∞ X := torus_isRealManifold L₀
local instance : T2Space X := (ppavPeriodData g).fiberT2 0
local instance : CompactSpace X := (ppavPeriodData g).fiberCompact 0
local instance : IsManifold 𝓘(ℂ, PV) ∞ X :=
  haveI : IsManifold 𝓘(ℂ, PV) (⊤ : ℕ∞ω) X := torus_isManifold L₀
  IsManifold.of_le le_top
local instance : ContMDiffVectorBundle ∞ (Fin 4→ℂ) E 𝓘(ℂ,PV) :=
  ppavWitnessBundle_isHolomorphic g hg
local instance : VectorBundle ℝ (Fin 4→ℂ) E :=
  nativeVectorBundleRealification (F:=Fin 4→ℂ) (V:=E)
local instance : ContMDiffVectorBundle ∞ (Fin 4→ℂ) E 𝓘(ℝ,PV) :=
  nativeSmoothBundleRealification («E»:=PV) (F:=Fin 4→ℂ) (V:=E)


private theorem ttOverlap_nhds (i j : X) {y : PV}
    (hi : Q y ∈ ppavBaseSet hg i) (hj : Q y ∈ ppavBaseSet hg j) :
    ∀ᶠ z in 𝓝 y, Q z ∈ ppavBaseSet hg i ∧ Q z ∈ ppavBaseSet hg j := by
  exact (((isOpen_ppavBaseSet hg i).inter (isOpen_ppavBaseSet hg j)).preimage
    QuotientAddGroup.continuous_mk).mem_nhds ⟨hi,hj⟩

private theorem ttTransition_eq (i j : X) (y : PV)
    (hi : Q y ∈ ppavBaseSet hg i) (hj : Q y ∈ ppavBaseSet hg j) :
    T i j y=ttA hg j y*ttB hg i y := by
  calc
    _ = (ttA hg j y*ttB hg j y)*T i j y := by rw [ttAB hg j y hj,Matrix.one_mul]
    _ = _ := by rw [Matrix.mul_assoc,ttB_transition hg i j y hi hj]

private theorem ttTransition_reverse (i j : X) (y : PV)
    (hi : Q y ∈ ppavBaseSet hg i) (hj : Q y ∈ ppavBaseSet hg j) :
    T i j y*T j i y=1 := by
  rw [ttTransition_eq hg i j y hi hj]
  rw [Matrix.mul_assoc,ttB_transition hg j i y hj hi,ttAB hg j y hj]

private theorem ttTransition_holo_entry (i j : X) (y : PV)
    (hi : Q y ∈ ppavBaseSet hg i) (hj : Q y ∈ ppavBaseSet hg j) (a b : Fin 4) :
    ContDiffAt ℂ ∞ (fun z=>T i j z a b) y := by
  have hh : ContDiffAt ℂ ∞ (fun z=>(ttA hg j z*ttB hg i z) a b) y := by
    simp only [Matrix.mul_apply]
    exact ContDiffAt.sum (fun k _=>(ttA_holo hg j y hj a k).mul (ttB_holo hg i y hi k b))
  apply hh.congr_of_eventuallyEq
  filter_upwards [ttOverlap_nhds hg i j hi hj] with z hz
  exact congrArg (fun M : Matrix (Fin 4) (Fin 4) ℂ=>M a b) (ttTransition_eq hg i j z hz.1 hz.2)

private theorem ttTransition_holo (i j : X) (y : PV)
    (hi : Q y ∈ ppavBaseSet hg i) (hj : Q y ∈ ppavBaseSet hg j) :
    ContDiffAt ℂ ∞ (T i j) y := by
  let L : (Fin 4→Fin 4→ℂ)→L[ℂ]Matrix (Fin 4) (Fin 4) ℂ :=
    ({toFun:=Matrix.of,map_add':=fun _ _=>rfl,map_smul':=fun _ _=>rfl} :
      (Fin 4→Fin 4→ℂ)→ₗ[ℂ]Matrix (Fin 4) (Fin 4) ℂ).toContinuousLinearMap
  have h : ContDiffAt ℂ ∞ (fun z a b=>T i j z a b) y :=
    contDiffAt_pi.mpr fun a=>contDiffAt_pi.mpr (ttTransition_holo_entry hg i j y hi hj a)
  exact L.contDiff.contDiffAt.comp y h

private theorem ttDerivMat_native {m n : ℕ} (M : PV→Matrix (Fin m) (Fin n) ℂ)
    (x y : PV) (h : DifferentiableAt ℝ M y) :
    ttDerivMat M x y=fderiv ℝ M y x := by
  ext a b
  let L : Matrix (Fin m) (Fin n) ℂ→L[ℝ]ℂ :=
    ({toFun:=fun A=>A a b,map_add':=fun _ _=>rfl,map_smul':=fun _ _=>rfl} :
      Matrix (Fin m) (Fin n) ℂ→ₗ[ℝ]ℂ).toContinuousLinearMap
  exact DFunLike.congr_fun (L.hasFDerivAt.comp y h.hasFDerivAt).fderiv x

/-- The intrinsic connection on the actual kernel obtained by restricting
the ambient affine connection, with the smooth equivariant projection. -/
private def ttKernelConnection (i : X) (x y : PV) : Matrix (Fin 4) (Fin 4) ℂ :=
  ttA hg i y*P y*(ttDerivMat (ttB hg i) x y+ttConnA hg x y*ttB hg i y)

private theorem ttKernelConnection_gauge (i j : X) (x y : PV)
    (hi : Q y ∈ ppavBaseSet hg i) (hj : Q y ∈ ppavBaseSet hg j) :
    ttKernelConnection hg i x y =
      T j i y*ttKernelConnection hg j x y*T i j y+T j i y*ttDerivMat (T i j) x y := by
  have he : ttB hg i=ᶠ[𝓝 y] fun z=>ttB hg j z*T i j z := by
    filter_upwards [ttOverlap_nhds hg i j hi hj] with z hz
    exact (ttB_transition hg i j z hz.1 hz.2).symm
  have hd := ttDerivMat_congr he x
  rw [ttDerivMat_mul (fun a b=>((ttB_holo hg j y hj a b).differentiableAt (by simp)).restrictScalars ℝ)
    (fun a b=>((ttTransition_holo_entry hg i j y hi hj a b).differentiableAt (by simp)).restrictScalars ℝ)] at hd
  have ha := ttA_transition hg j i y hj hi
  have hb := ttB_transition hg i j y hi hj
  unfold ttKernelConnection
  rw [hd,←hb,←ha]
  simp only [Matrix.mul_add,Matrix.add_mul,Matrix.mul_assoc]
  have h (M : Matrix (Fin 4) (Fin 4) ℂ) :
      ttA hg j y*(P y*(ttB hg j y*M))=M := by
    rw [←Matrix.mul_assoc (P y),ttPB hg j y hj,←Matrix.mul_assoc,ttAB hg j y hj,Matrix.one_mul]
  rw [h]
  abel

private theorem ttKernelConnection_period (i : X) (x y : PV) (l : L₀)
    (hi : Q y ∈ ppavBaseSet hg i) :
    ttKernelConnection hg i x (y+l.val)=ttKernelConnection hg i x y := by
  let J := (ppavCocycle10 hg).J l
  have he : (fun z=>ttB hg i (z+l.val))=ᶠ[𝓝 y] fun z=>J z*ttB hg i z := by
    filter_upwards [ttOverlap_nhds hg i i hi hi] with z hz
    exact ttB_deck hg i z l hz.1
  have hd := ttDerivMat_congr he x
  rw [ttDerivMat_translate,ttDerivMat_mul
    (fun a b=>(((ppavCocycle10 hg).holomorphic l a b).differentiable (by simp) y).restrictScalars ℝ)
    (fun a b=>((ttB_holo hg i y hi a b).differentiableAt (by simp)).restrictScalars ℝ)] at hd
  have hgauge := ttConnA_gauge hg l x y
  have hb := ttB_deck hg i y l hi
  have hp := (ttP_map hg).2 y l
  have ha := ttA_deck hg i y l hi
  unfold ttKernelConnection
  rw [hd,hb]
  change ttA hg i (y+l.val)*P (y+l.val)*
    (ttDerivMat J x y*ttB hg i y+J y*ttDerivMat (ttB hg i) x y+
      ttConnA hg x (y+l.val)*(J y*ttB hg i y))=_
  have hh :
    ttDerivMat J x y*ttB hg i y+J y*ttDerivMat (ttB hg i) x y+
      ttConnA hg x (y+l.val)*(J y*ttB hg i y)=
      J y*(ttDerivMat (ttB hg i) x y+ttConnA hg x y*ttB hg i y) := by
    rw [←Matrix.mul_assoc (ttConnA hg x (y+l.val)) (J y)]
    rw [show ttDerivMat J x y*ttB hg i y+J y*ttDerivMat (ttB hg i) x y+
        (ttConnA hg x (y+l.val)*J y)*ttB hg i y =
      J y*ttDerivMat (ttB hg i) x y+
        (ttConnA hg x (y+l.val)*J y+ttDerivMat J x y)*ttB hg i y by
          rw [Matrix.add_mul]; abel,hgauge,Matrix.mul_add,Matrix.mul_assoc]
  rw [hh,Matrix.mul_assoc,←Matrix.mul_assoc (P (y+l.val)) (J y),hp]
  rw [Matrix.mul_assoc ((ppavCocycle10 hg).J l y),←Matrix.mul_assoc (ttA hg i (y+l.val)),ha,
    ←Matrix.mul_assoc]

variable {ι : Type} [Fintype ι] [DecidableEq ι]

private def ttNativeConnection (c : d4WitnessCharts hg ι) (i : X) (x y : PV) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  chernConnectionCoeff (coverGram L₀ E c i)
    (fun z=>(coverGram L₀ E c i z)⁻¹) y x

private theorem ttFrameChange_eq (i j : X) (y : PV)
    (hi : Q y ∈ ppavBaseSet hg i) (hj : Q y ∈ ppavBaseSet hg j) :
    WeightedBundleCharts.frameChange (trivializationAt (Fin 4→ℂ) E j)
      (trivializationAt (Fin 4→ℂ) E i) (Q y)=T i j y := by
  rw [WeightedBundleCharts.frameChange_eq_coordChangeL _ _ ⟨hi,hj⟩]
  rfl

private theorem ttCoverGram_gauge (c : d4WitnessCharts hg ι) (i j : X) (y : PV)
    (hi : Q y ∈ ppavBaseSet hg i) (hj : Q y ∈ ppavBaseSet hg j) :
    coverGram L₀ E c i y=(T i j y)ᴴ*coverGram L₀ E c j y*T i j y := by
  unfold coverGram
  rw [c.frameInclusion_change (trivializationAt (Fin 4→ℂ) E j)
      (trivializationAt (Fin 4→ℂ) E i) hj,ttFrameChange_eq hg i j y hi hj]
  dsimp only
  rw [Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

private theorem ttCoverGram_unit (c : d4WitnessCharts hg ι) (i : X) (y : PV)
    (hi : Q y ∈ ppavBaseSet hg i) : IsUnit (coverGram L₀ E c i y) := by
  exact gram_isUnit_of_leftInverse
    (c.frameInclusion (trivializationAt (Fin 4→ℂ) E i) (Q y))
    (c.frameRetraction (trivializationAt (Fin 4→ℂ) E i) (Q y))
    (c.frameRetraction_mul_frameInclusion _ hi)

private theorem ttNativeConnection_gauge (c : d4WitnessCharts hg ι) (i j : X) (x y : PV)
    (hi : Q y ∈ ppavBaseSet hg i) (hj : Q y ∈ ppavBaseSet hg j) :
    ttNativeConnection hg c i x y=
      T j i y*ttNativeConnection hg c j x y*T i j y+T j i y*ttDerivMat (T i j) x y := by
  let H := coverGram L₀ E c j
  let B := T i j
  let Bi := T j i
  have hH := (coverGram_smooth L₀ E c j y hj).1.differentiableAt (by simp)
  have hB := (ttTransition_holo hg i j y hi hj).differentiableAt (by simp)
  have hBs : DifferentiableAt ℝ (fun z=>(B z)ᴴ) y :=
    (matrixConjTransposeRealCLM (ι:=Fin 4) (κ:=Fin 4)).differentiableAt.comp y (hB.restrictScalars ℝ)
  have hHinv : (H y)⁻¹*H y=1 :=
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp (ttCoverGram_unit hg c j y hj))
  have hBack : (Bi y)ᴴ*(B y)ᴴ=1 := by
    rw [←Matrix.conjTranspose_mul,ttTransition_reverse hg i j y hi hj,Matrix.conjTranspose_one]
  have h := chernConnectionCoeff_gauge («G»:=B) (Gi:=Bi)
    (Gstar:=fun z=>(B z)ᴴ) (GstarInv:=fun z=>(Bi z)ᴴ) (H:=H) (Hi:=fun z=>(H z)⁻¹)
    hH hB hBs (partialFDeriv_matrix_conjTranspose_of_complexDifferentiable (u:=x) hB) hHinv hBack
  have hHeq : coverGram L₀ E c i=ᶠ[𝓝 y] fun z=>(B z)ᴴ*H z*B z := by
    filter_upwards [ttOverlap_nhds hg i j hi hj] with z hz
    exact ttCoverGram_gauge hg c i j z hz.1 hz.2
  have hInv : (coverGram L₀ E c i y)⁻¹=Bi y*(H y)⁻¹*(Bi y)ᴴ := by
    rw [hHeq.eq_of_nhds]
    exact WeightedBundleCharts.inv_gram_frameChange (ttCoverGram_unit hg c j y hj)
      (ttTransition_reverse hg i j y hi hj) (ttTransition_reverse hg j i y hj hi)
  unfold ttNativeConnection chernConnectionCoeff
  change (coverGram L₀ E c i y)⁻¹*partialFDeriv (coverGram L₀ E c i) y x=_
  rw [hInv]
  rw [show partialFDeriv (coverGram L₀ E c i) y x=
      partialFDeriv (fun z=>(B z)ᴴ*H z*B z) y x by
        unfold partialFDeriv; rw [hHeq.fderiv_eq]]
  rw [ttDerivMat_native (T i j) x y (hB.restrictScalars ℝ)]
  exact h

end ActualConnectionComparison

section KernelConnectionDerivative

variable {g : ℕ} (hg : 3 ≤ g)
local notation "PV" => AbelianCover g
local notation "L₀" => PolarizedPeriodData.L₀ (ppavPeriodData g)
local notation "X" => ComplexTorus L₀
local notation "E" => ppavWitnessBundle g hg
local notation "Q" => (QuotientAddGroup.mk (s:=(Submodule.toAddSubgroup L₀)))
local notation "G" => ttG hg
local notation "R" => ttR hg
local notation "P" => ttP hg
local instance : DiscreteTopology L₀ := (ppavPeriodData g).fiberDiscrete 0
local instance : IsZLattice ℝ L₀ := (ppavPeriodData g).fiberLattice 0
local instance : ChartedSpace PV X := torusChartedSpace L₀
local instance : IsManifold 𝓘(ℝ, PV) ∞ X := torus_isRealManifold L₀
local instance : T2Space X := (ppavPeriodData g).fiberT2 0
local instance : CompactSpace X := (ppavPeriodData g).fiberCompact 0
local instance : IsManifold 𝓘(ℂ, PV) ∞ X :=
  haveI : IsManifold 𝓘(ℂ, PV) (⊤ : ℕ∞ω) X := torus_isManifold L₀
  IsManifold.of_le le_top
local instance : ContMDiffVectorBundle ∞ (Fin 4→ℂ) E 𝓘(ℂ,PV) :=
  ppavWitnessBundle_isHolomorphic g hg
local instance : VectorBundle ℝ (Fin 4→ℂ) E :=
  nativeVectorBundleRealification (F:=Fin 4→ℂ) (V:=E)
local instance : ContMDiffVectorBundle ∞ (Fin 4→ℂ) E 𝓘(ℝ,PV) :=
  nativeSmoothBundleRealification («E»:=PV) (F:=Fin 4→ℂ) (V:=E)


private def ttMinusMat {m n : ℕ} (M : PV→Matrix (Fin m) (Fin n) ℂ)
    (u y : PV) : Matrix (Fin m) (Fin n) ℂ :=
  (1/2:ℂ) • (ttDerivMat M u y+Complex.I • ttDerivMat M (Complex.I • u) y)

private theorem ttMinusMat_eval {m n : ℕ} (M : PV→Matrix (Fin m) (Fin n) ℂ)
    (u y : PV) : ttMinusMat M u y=ttEval (ttGrad M) y ![u] := by
  ext a b
  change (1/2:ℂ)*(fderiv ℝ (fun z=>M z a b) y u+Complex.I*fderiv ℝ (fun z=>M z a b) y (Complex.I • u)) =
    DerivativeTypes.minusPart (fderiv ℝ (fun z=>M z a b) y) u
  simp [DerivativeTypes.minusPart]
  ring

private theorem ttMinusMat_congr {m n : ℕ} {M N : PV→Matrix (Fin m) (Fin n) ℂ}
    {y : PV} (h : M=ᶠ[𝓝 y] N) (u : PV) :
    ttMinusMat M u y=ttMinusMat N u y := by
  unfold ttMinusMat
  rw [ttDerivMat_congr h u,ttDerivMat_congr h (Complex.I • u)]

private theorem ttMinusMat_holo {m n : ℕ} (M : PV→Matrix (Fin m) (Fin n) ℂ)
    (u y : PV) (h : ∀ a b,DifferentiableAt ℂ (fun z=>M z a b) y) :
    ttMinusMat M u y=0 := by
  ext a b
  change (1/2:ℂ)*(fderiv ℝ (fun z=>M z a b) y u+
     Complex.I*fderiv ℝ (fun z=>M z a b) y (Complex.I • u))=0
  rw [((h a b).hasFDerivAt.restrictScalars ℝ).fderiv]
  simp only [ContinuousLinearMap.coe_restrictScalars',map_smul,smul_eq_mul]
  rw [←mul_assoc Complex.I Complex.I,Complex.I_mul_I,neg_one_mul,add_neg_cancel,mul_zero]

private theorem ttMinusMat_mul {m n p : ℕ} (M : PV→Matrix (Fin m) (Fin n) ℂ)
    (N : PV→Matrix (Fin n) (Fin p) ℂ) (u y : PV)
    (hM : ∀ a b,DifferentiableAt ℝ (fun z=>M z a b) y)
    (hN : ∀ a b,DifferentiableAt ℝ (fun z=>N z a b) y) :
    ttMinusMat (fun z=>M z*N z) u y=ttMinusMat M u y*N y+M y*ttMinusMat N u y := by
  unfold ttMinusMat
  rw [ttDerivMat_mul hM hN,ttDerivMat_mul hM hN]
  simp only [Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,smul_add]
  abel

private theorem ttMinusMat_add {m n : ℕ} (M N : PV→Matrix (Fin m) (Fin n) ℂ) (u y : PV)
    (hM : ∀ a b,DifferentiableAt ℝ (fun z=>M z a b) y)
    (hN : ∀ a b,DifferentiableAt ℝ (fun z=>N z a b) y) :
    ttMinusMat (M+N) u y=ttMinusMat M u y+ttMinusMat N u y := by
  ext a b
  rw [ttMinusMat_eval,ttMinusMat_eval,ttMinusMat_eval,Matrix.add_apply]
  change DerivativeTypes.minusPart (fderiv ℝ (fun z=>M z a b+N z a b) y) u =
    DerivativeTypes.minusPart (fderiv ℝ (fun z=>M z a b) y) u+
      DerivativeTypes.minusPart (fderiv ℝ (fun z=>N z a b) y) u
  rw [fderiv_fun_add (hM a b) (hN a b),ttMinus_add]

private theorem ttDerivB_holo (i : X) (x y : PV) (hi : Q y ∈ ppavBaseSet hg i)
    (a : Fin 10) (b : Fin 4) :
    ContDiffAt ℂ ∞ (fun z=>ttDerivMat (ttB hg i) x z a b) y := by
  have hB := ttB_holo hg i y hi a b
  have he : (fun z=>ttDerivMat (ttB hg i) x z a b)=ᶠ[𝓝 y]
      fun z=>fderiv ℂ (fun w=>ttB hg i w a b) z x := by
    filter_upwards [ttOverlap_nhds hg i i hi hi] with z hz
    exact DFunLike.congr_fun (((ttB_holo hg i z hz.1 a b).differentiableAt (by simp)).hasFDerivAt.restrictScalars ℝ).fderiv x
  exact ((ContinuousLinearMap.apply ℂ ℂ x).contDiff.contDiffAt.comp y
    (hB.fderiv_right (by simp))).congr_of_eventuallyEq he

private theorem ttKernelConnection_expand (i : X) (x y : PV) (hi : Q y ∈ ppavBaseSet hg i) :
    ttKernelConnection hg i x y=ttA hg i y*
      (ttDerivMat (ttB hg i) x y+ttConnA hg x y*ttB hg i y+
        R y*ttCovariantG hg x y*ttB hg i y) := by
  have he : (fun z=>G z*ttB hg i z)=ᶠ[𝓝 y]
      (fun _ : PV => (0 : Matrix (Fin 6) (Fin 4) ℂ)) := by
    filter_upwards [ttOverlap_nhds hg i i hi hi] with z hz
    exact ttGB hg i z hz.1
  have hd := ttDerivMat_congr he x
  rw [ttDerivMat_mul (fun a b=>((ttG_holo hg a b).differentiable (by simp) y).restrictScalars ℝ)
    (fun a b=>((ttB_holo hg i y hi a b).differentiableAt (by simp)).restrictScalars ℝ)] at hd
  have h0 : ttDerivMat (fun _ : PV=>(0:Matrix (Fin 6) (Fin 4) ℂ)) x y=0 := by ext a b; simp [ttDerivMat]
  rw [h0] at hd
  have hG : G y*(ttDerivMat (ttB hg i) x y+ttConnA hg x y*ttB hg i y)=
      -(ttCovariantG hg x y*ttB hg i y) := by
    unfold ttCovariantG
    simp only [Matrix.mul_add,Matrix.sub_mul,Matrix.add_mul,Matrix.mul_assoc]
    rw [ttGB hg i y hi,Matrix.mul_zero,add_zero]
    have h : G y*ttDerivMat (ttB hg i) x y= -(ttDerivMat G x y*ttB hg i y) := by
      calc
        _ = (ttDerivMat G x y*ttB hg i y+G y*ttDerivMat (ttB hg i) x y)-
            ttDerivMat G x y*ttB hg i y := by abel
        _ = _ := by rw [hd,zero_sub]
    rw [h]
    abel
  unfold ttKernelConnection
  rw [ttP_eq,Matrix.mul_assoc,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_assoc,hG,
    Matrix.mul_neg,sub_neg_eq_add]
  simp only [Matrix.mul_assoc]

end KernelConnectionDerivative

section GlobalConnectionDifference

variable {g : ℕ} (hg : 3 ≤ g)
local notation "PV" => AbelianCover g
local notation "L₀" => PolarizedPeriodData.L₀ (ppavPeriodData g)
local notation "X" => ComplexTorus L₀
local notation "E" => ppavWitnessBundle g hg
local notation "Q" => (QuotientAddGroup.mk (s:=(Submodule.toAddSubgroup L₀)))
local notation "G" => ttG hg
local notation "R" => ttR hg
local notation "P" => ttP hg
local notation "T" => ppavNativeTransitionMatrix L₀ E
local instance : DiscreteTopology L₀ := (ppavPeriodData g).fiberDiscrete 0
local instance : IsZLattice ℝ L₀ := (ppavPeriodData g).fiberLattice 0
local instance : ChartedSpace PV X := torusChartedSpace L₀
local instance : IsManifold 𝓘(ℝ, PV) ∞ X := torus_isRealManifold L₀
local instance : T2Space X := (ppavPeriodData g).fiberT2 0
local instance : CompactSpace X := (ppavPeriodData g).fiberCompact 0
local instance : IsManifold 𝓘(ℂ, PV) ∞ X :=
  haveI : IsManifold 𝓘(ℂ, PV) (⊤ : ℕ∞ω) X := torus_isManifold L₀
  IsManifold.of_le le_top
local instance : ContMDiffVectorBundle ∞ (Fin 4→ℂ) E 𝓘(ℂ,PV) :=
  ppavWitnessBundle_isHolomorphic g hg
local instance : VectorBundle ℝ (Fin 4→ℂ) E :=
  nativeVectorBundleRealification (F:=Fin 4→ℂ) (V:=E)
local instance : ContMDiffVectorBundle ∞ (Fin 4→ℂ) E 𝓘(ℝ,PV) :=
  nativeSmoothBundleRealification («E»:=PV) (F:=Fin 4→ℂ) (V:=E)


variable {ι : Type} [Fintype ι] [DecidableEq ι]

private def ttConnDiffLocal (c : d4WitnessCharts hg ι) (i : X) (x y : PV) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  ttNativeConnection hg c i x y-ttKernelConnection hg i x y

private theorem ttConnDiffLocal_gauge (c : d4WitnessCharts hg ι) (i j : X) (x y : PV)
    (hi : Q y ∈ ppavBaseSet hg i) (hj : Q y ∈ ppavBaseSet hg j) :
    ttConnDiffLocal hg c i x y=T j i y*ttConnDiffLocal hg c j x y*T i j y := by
  unfold ttConnDiffLocal
  rw [ttNativeConnection_gauge hg c i j x y hi hj,ttKernelConnection_gauge hg i j x y hi hj]
  simp only [Matrix.mul_sub,Matrix.sub_mul]
  abel

private def ttConnDiffRawAt (c : d4WitnessCharts hg ι) (i : X) (x y : PV) :
    Matrix (Fin 10) (Fin 10) ℂ :=
  ttB hg i y*ttConnDiffLocal hg c i x y*ttA hg i y*P y

private theorem ttConnDiffRawAt_change (c : d4WitnessCharts hg ι) (i j : X) (x y : PV)
    (hi : Q y ∈ ppavBaseSet hg i) (hj : Q y ∈ ppavBaseSet hg j) :
    ttConnDiffRawAt hg c i x y=ttConnDiffRawAt hg c j x y := by
  unfold ttConnDiffRawAt
  rw [ttConnDiffLocal_gauge hg c i j x y hi hj]
  simp only [Matrix.mul_assoc]
  rw [←Matrix.mul_assoc (T i j y) (ttA hg i y),ttA_transition hg i j y hi hj,
    ←Matrix.mul_assoc (ttB hg i y) (T j i y),ttB_transition hg j i y hj hi]

private def ttConnDiffRaw (c : d4WitnessCharts hg ι) (x y : PV) :
    Matrix (Fin 10) (Fin 10) ℂ :=
  ttConnDiffRawAt hg c (Q y) x y

private theorem ttConnDiffRaw_local (c : d4WitnessCharts hg ι) (i : X) (x y : PV)
    (hi : Q y ∈ ppavBaseSet hg i) :
    ttConnDiffRaw hg c x y=ttConnDiffRawAt hg c i x y :=
  ttConnDiffRawAt_change hg c (Q y) i x y (self_mem_ppavBaseSet hg _) hi

private theorem ttConnDiffRawAt_deck (c : d4WitnessCharts hg ι) (i : X) (x y : PV) (l : L₀)
    (hi : Q y ∈ ppavBaseSet hg i) :
    ttConnDiffRawAt hg c i x (y+l.val)*(ppavCocycle10 hg).J l y=
      (ppavCocycle10 hg).J l y*ttConnDiffRawAt hg c i x y := by
  have hC : ttNativeConnection hg c i x (y+l.val)=ttNativeConnection hg c i x y :=
    coverChernCoeff_period L₀ E c i l.val l.property y x
  have hK := ttKernelConnection_period hg i x y l hi
  unfold ttConnDiffRawAt ttConnDiffLocal
  rw [ttB_deck hg i y l hi,hC,hK]
  simp only [Matrix.mul_assoc]
  rw [ (ttP_map hg).2 y l,←Matrix.mul_assoc (ttA hg i (y+l.val)),
    ttA_deck hg i y l hi]

private theorem ttConnDiffLocal_smooth (c : d4WitnessCharts hg ι) (i : X) (x y : PV)
    (hi : Q y ∈ ppavBaseSet hg i) (a b : Fin 4) :
    ContDiffAt ℝ ∞ (fun z=>ttConnDiffLocal hg c i x z a b) y := by
  have hC : ContDiffAt ℝ ∞ (fun z=>ttNativeConnection hg c i x z a b) y := by
    letI : FiniteDimensional ℝ (Alt 1 PV) := finiteCovectors 1
    let ev : Alt 1 PV→L[ℝ]ℂ :=
      ({toFun:=fun α=>α ![x],map_add':=fun _ _=>rfl,map_smul':=fun _ _=>rfl} :
        Alt 1 PV→ₗ[ℝ]ℂ).toContinuousLinearMap
    have he : (fun z=>ttNativeConnection hg c i x z a b)=ev ∘ coverConnectionEntry L₀ E c i a b := by
      funext z
      change _=coverConnectionEntry L₀ E c i a b z ![x]
      rw [coverConnectionEntry_apply]
      rfl
    rw [he]
    exact ev.contDiff.contDiffAt.comp y (coverConnectionEntry_smooth L₀ E c i a b y hi)
  have hA (a : Fin 4) (b : Fin 10) := (ttA_holo hg i y hi a b).restrict_scalars ℝ
  have hB (a : Fin 10) (b : Fin 4) := (ttB_holo hg i y hi a b).restrict_scalars ℝ
  have hD (a : Fin 10) (b : Fin 4) := (ttDerivB_holo hg i x y hi a b).restrict_scalars ℝ
  have hP (a b : Fin 10) := ((ttP_map hg).1 a b).contDiffAt (x:=y)
  have hK : ContDiffAt ℝ ∞ (fun z=>ttKernelConnection hg i x z a b) y := by
    unfold ttKernelConnection
    simp only [Matrix.mul_apply,Matrix.add_apply]
    exact ContDiffAt.sum (fun k _=>(ContDiffAt.sum (fun j _=>(hA a j).mul (hP j k))).mul
      ((hD k b).add (ContDiffAt.sum (fun j _=>(ttConnA_smooth hg x k j).contDiffAt.mul (hB j b)))))
  exact hC.sub hK

private theorem ttConnDiffRaw_smoothMap (c : d4WitnessCharts hg ι) (x : PV) :
    ttSmoothMap (ppavCocycle10 hg) (ppavCocycle10 hg) (ttConnDiffRaw hg c x) := by
  refine ⟨?_,?_⟩
  · intro a b
    rw [contDiff_iff_contDiffAt]
    intro y
    let i := Q y
    have hi : Q y ∈ ppavBaseSet hg i := self_mem_ppavBaseSet hg _
    have h (a b : Fin 10) :
        ContDiffAt ℝ ∞ (fun z=>ttConnDiffRawAt hg c i x z a b) y := by
      have hB (a : Fin 10) (b : Fin 4) := (ttB_holo hg i y hi a b).restrict_scalars ℝ
      have hA (a : Fin 4) (b : Fin 10) := (ttA_holo hg i y hi a b).restrict_scalars ℝ
      have hP (a b : Fin 10) := ((ttP_map hg).1 a b).contDiffAt (x:=y)
      unfold ttConnDiffRawAt
      simp only [Matrix.mul_apply]
      exact ContDiffAt.sum (fun k _=>(ContDiffAt.sum (fun j _=>(ContDiffAt.sum
        (fun l _=>(hB a l).mul (ttConnDiffLocal_smooth hg c i x y hi l j))).mul (hA j k))).mul (hP k b))
    apply (h a b).congr_of_eventuallyEq
    filter_upwards [ttOverlap_nhds hg i i hi hi] with z hz
    exact congrArg (fun M : Matrix (Fin 10) (Fin 10) ℂ=>M a b)
      (ttConnDiffRaw_local hg c i x z hz.1)
  · intro y l
    unfold ttConnDiffRaw
    rw [ttQ_shift l y]
    exact ttConnDiffRawAt_deck hg c (Q y) x y l (self_mem_ppavBaseSet hg _)

private theorem ttConnDiffRaw_kernel (c : d4WitnessCharts hg ι) (x y : PV) :
    G y*ttConnDiffRaw hg c x y=0 := by
  unfold ttConnDiffRaw ttConnDiffRawAt
  rw [←Matrix.mul_assoc,←Matrix.mul_assoc,←Matrix.mul_assoc,
    ttGB hg (Q y) y (self_mem_ppavBaseSet hg _),Matrix.zero_mul,Matrix.zero_mul,Matrix.zero_mul]

private theorem ttConnDiffRaw_right (c : d4WitnessCharts hg ι) (x y : PV) :
    ttConnDiffRaw hg c x y*P y=ttConnDiffRaw hg c x y := by
  unfold ttConnDiffRaw ttConnDiffRawAt
  rw [Matrix.mul_assoc _ (P y),ttPP]

end GlobalConnectionDifference

section NativeAtiyahContraction

variable {g : ℕ} (hg : 3 ≤ g)
local notation "PV" => AbelianCover g
local notation "L₀" => PolarizedPeriodData.L₀ (ppavPeriodData g)
local notation "X" => ComplexTorus L₀
local notation "E" => ppavWitnessBundle g hg
local notation "Q" => (QuotientAddGroup.mk (s:=(Submodule.toAddSubgroup L₀)))
local instance : DiscreteTopology L₀ := (ppavPeriodData g).fiberDiscrete 0
local instance : IsZLattice ℝ L₀ := (ppavPeriodData g).fiberLattice 0
local instance : ChartedSpace PV X := torusChartedSpace L₀
local instance : IsManifold 𝓘(ℝ, PV) ∞ X := torus_isRealManifold L₀
local instance : T2Space X := (ppavPeriodData g).fiberT2 0
local instance : CompactSpace X := (ppavPeriodData g).fiberCompact 0
local instance : IsManifold 𝓘(ℂ, PV) ∞ X :=
  haveI : IsManifold 𝓘(ℂ, PV) (⊤ : ℕ∞ω) X := torus_isManifold L₀
  IsManifold.of_le le_top
local instance : ContMDiffVectorBundle ∞ (Fin 4→ℂ) E 𝓘(ℂ,PV) :=
  ppavWitnessBundle_isHolomorphic g hg
local instance : VectorBundle ℝ (Fin 4→ℂ) E :=
  nativeVectorBundleRealification (F:=Fin 4→ℂ) (V:=E)
local instance : ContMDiffVectorBundle ∞ (Fin 4→ℂ) E 𝓘(ℝ,PV) :=
  nativeSmoothBundleRealification («E»:=PV) (F:=Fin 4→ℂ) (V:=E)

variable {ι : Type} [Fintype ι] [DecidableEq ι]

private theorem ttMinusMat_vector_smul {m n : ℕ} (M : PV→Matrix (Fin m) (Fin n) ℂ)
    (c : ℂ) (u y : PV) :
    ttMinusMat M (c • u) y = (starRingEnd ℂ) c • ttMinusMat M u y := by
  ext a b
  rw [ttMinusMat_eval,ttMinusMat_eval,Matrix.smul_apply,ttGrad_eval,ttGrad_eval]
  exact DerivativeTypes.minusPart_complex_smul _ c u

private theorem ttMinusMat_smul_const {m n : ℕ} (M : PV→Matrix (Fin m) (Fin n) ℂ)
    (c : ℂ) (u y : PV) (h : ∀ a b,DifferentiableAt ℝ (fun z=>M z a b) y) :
    ttMinusMat (fun z=>c • M z) u y=c • ttMinusMat M u y := by
  ext a b
  rw [ttMinusMat_eval,ttMinusMat_eval,Matrix.smul_apply,ttGrad_eval,ttGrad_eval]
  have he : fderiv ℝ (fun z=>(c • M z) a b) y =
      c • fderiv ℝ (fun z=>M z a b) y := ((h a b).hasFDerivAt.const_smul c).fderiv
  rw [he,ttMinus_smul]
  rfl

private theorem ttNativeConnection_entry_smooth (c : d4WitnessCharts hg ι) (i : X) (x y : PV)
    (hy : Q y ∈ ppavBaseSet hg i) (a b : Fin 4) :
    ContDiffAt ℝ ∞ (fun z=>ttNativeConnection hg c i x z a b) y := by
  letI : FiniteDimensional ℝ (Alt 1 PV) := finiteCovectors 1
  let ev : Alt 1 PV→L[ℝ]ℂ :=
    ({toFun:=fun α=>α ![x],map_add':=fun _ _=>rfl,map_smul':=fun _ _=>rfl} :
      Alt 1 PV→ₗ[ℝ]ℂ).toContinuousLinearMap
  have h := ev.contDiff.contDiffAt.comp y (coverConnectionEntry_smooth L₀ E c i a b y hy)
  convert h using 1
  funext z
  rw [Function.comp_apply]
  exact (coverConnectionEntry_apply L₀ E c i a b z ![x]).symm

private theorem ttNativeConnection_minus_eval (c : d4WitnessCharts hg ι) (i : X) (y u v : PV)
    (hy : Q y ∈ ppavBaseSet hg i) (a b : Fin 4) :
    DerivativeTypes.minusPart (fderiv ℝ (coverConnectionEntry L₀ E c i a b) y) u ![v]=
      ttMinusMat (ttNativeConnection hg c i v) u y a b := by
  letI : FiniteDimensional ℝ (Alt 1 PV) := finiteCovectors 1
  let ev : Alt 1 PV→L[ℝ]ℂ :=
    ({toFun:=fun α=>α ![v],map_add':=fun _ _=>rfl,map_smul':=fun _ _=>rfl} :
      Alt 1 PV→ₗ[ℝ]ℂ).toContinuousLinearMap
  have he : ev ∘ coverConnectionEntry L₀ E c i a b =
      fun z=>ttNativeConnection hg c i v z a b := by
    funext z
    change coverConnectionEntry L₀ E c i a b z ![v]=ttNativeConnection hg c i v z a b
    rw [coverConnectionEntry_apply]
    rfl
  have hd := (ev.hasFDerivAt.comp y
    ((coverConnectionEntry_smooth L₀ E c i a b y hy).differentiableAt (by simp)).hasFDerivAt).fderiv
  rw [he] at hd
  have hh (w : PV) : fderiv ℝ (coverConnectionEntry L₀ E c i a b) y w ![v]=
      fderiv ℝ (fun z=>ttNativeConnection hg c i v z a b) y w :=
    (DFunLike.congr_fun hd w).symm
  rw [ttMinusMat_eval,ttGrad_eval]
  simp only [DerivativeTypes.minusPart,smul_apply,add_apply,ContinuousLinearMap.comp_apply,
    Slots.J_apply,ContinuousAlternatingMap.smul_apply,ContinuousAlternatingMap.add_apply,hh]

private theorem ttNativeCurvature_eval (c : d4WitnessCharts hg ι) (i : X) (y u v : PV)
    (hy : Q y ∈ ppavBaseSet hg i) (a b : Fin 4) :
    entryAlt L₀ E i a b (atiyahCurvatureForm L₀ E c) y ![u,v]=
      ttν*(ttMinusMat (ttNativeConnection hg c i v) u y a b-
        ttMinusMat (ttNativeConnection hg c i u) v y a b) := by
  rw [coverChernCurvature_entry L₀ E c i y hy a b u v,
    ←coverConnectionDbar_eq L₀ E c i y hy a b u v,chartDbar_one_apply,
    ttNativeConnection_minus_eval hg c i y u v hy a b,
    ttNativeConnection_minus_eval hg c i y v u hy a b]
  rfl

private theorem ttNativeInterior_connection (c : d4WitnessCharts hg ι) (i : X) (x y u : PV)
    (hy : Q y ∈ ppavBaseSet hg i) :
    ttEval (ttNativeAt hg (rawEndHoloInterior L₀ E x (atiyahCurvatureForm L₀ E c)) i) y ![u]=
      (-ttν) • ttMinusMat (ttNativeConnection hg c i x) u y := by
  ext a b
  change entryAlt L₀ E i a b (rawEndHoloInterior L₀ E x (atiyahCurvatureForm L₀ E c)) y ![u]=_
  rw [entryAlt_rawEndHoloInterior,holomorphicInterior_eq]
  simp only [ContinuousAlternatingMap.smul_apply,ContinuousAlternatingMap.sub_apply]
  have he (w : PV) : (entryAlt L₀ E i a b (atiyahCurvatureForm L₀ E c) y).curryLeft w ![u]=
      entryAlt L₀ E i a b (atiyahCurvatureForm L₀ E c) y ![w,u] := by
    rw [ContinuousAlternatingMap.curryLeft_apply_apply]
  rw [he,he,ttNativeCurvature_eval hg c i y x u hy a b,
    ttNativeCurvature_eval hg c i y (Complex.I • x) u hy a b,
    ttMinusMat_vector_smul]
  have hc : ttNativeConnection hg c i (Complex.I • x)=
      fun z=>Complex.I • ttNativeConnection hg c i x z := by
    funext z
    exact chernConnectionCoeff_map_I _ _ z x
  rw [hc,ttMinusMat_smul_const _ _ _ _ (fun a b=>
    (ttNativeConnection_entry_smooth hg c i x y hy a b).differentiableAt (by simp))]
  simp only [Matrix.smul_apply,smul_eq_mul]
  have hI := Complex.I_mul_I
  simp only [Complex.conj_I]
  ring_nf
  -- The two anti-linear terms cancel and the two holomorphic terms add.
  rw [show Complex.I^2=(-1:ℂ) by rw [pow_two,Complex.I_mul_I]]
  ring

end NativeAtiyahContraction

end
end TruthMines.Results.WeakSemiregularityObstruction
