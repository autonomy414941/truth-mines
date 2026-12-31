module

import all TruthMines.Results.WeakSemiregularityObstruction.PPAVChartConnection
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




section NativeAtiyahComparison

variable {g : ℕ} (hg : 3 ≤ g)
local notation "PV" => AbelianCover g
local notation "L₀" => PolarizedPeriodData.L₀ (ppavPeriodData g)
local notation "X" => ComplexTorus L₀
local notation "E" => ppavWitnessBundle g hg
local notation "Q" => (QuotientAddGroup.mk (s:=(Submodule.toAddSubgroup L₀)))
local notation "G" => ttG hg
local notation "R" => ttR hg
local notation "P" => ttP hg
local notation "A" => ppavCocycle10 hg
local notation "δ" => ttDifferential
local instance : DiscreteTopology L₀ := (ppavPeriodData g).fiberDiscrete 0
local instance : IsZLattice ℝ L₀ := (ppavPeriodData g).fiberLattice 0
local instance : ChartedSpace PV X := torusChartedSpace L₀
local instance : IsManifold 𝓘(ℝ,PV) ∞ X := torus_isRealManifold L₀
local instance : T2Space X := (ppavPeriodData g).fiberT2 0
local instance : CompactSpace X := (ppavPeriodData g).fiberCompact 0
local instance : IsManifold 𝓘(ℂ,PV) ∞ X :=
  haveI : IsManifold 𝓘(ℂ,PV) (⊤ : ℕ∞ω) X := torus_isManifold L₀
  IsManifold.of_le le_top
local instance : ContMDiffVectorBundle ∞ (Fin 4→ℂ) E 𝓘(ℂ,PV) :=
  ppavWitnessBundle_isHolomorphic g hg
local instance : VectorBundle ℝ (Fin 4→ℂ) E :=
  nativeVectorBundleRealification (F:=Fin 4→ℂ) (V:=E)
local instance : ContMDiffVectorBundle ∞ (Fin 4→ℂ) E 𝓘(ℝ,PV) :=
  nativeSmoothBundleRealification («E»:=PV) (F:=Fin 4→ℂ) (V:=E)

private theorem ttLocalD_mul {m n p : ℕ} (M : PV→Matrix (Fin m) (Fin n) ℂ)
    (N : PV→Matrix (Fin n) (Fin p) ℂ) {y : PV}
    (hM : ∀ a b,DifferentiableAt ℝ (fun z=>M z a b) y)
    (hN : ∀ a b,DifferentiableAt ℝ (fun z=>N z a b) y) (a b) :
    DifferentiableAt ℝ (fun z=>(M z*N z) a b) y := by
  change DifferentiableAt ℝ (fun z=>∑ j : Fin n,M z a j*N z j b) y
  exact DifferentiableAt.fun_sum (fun j _=>(hM a j).mul (hN j b))

private theorem ttMinusMat_sub {m n : ℕ} (M N : PV→Matrix (Fin m) (Fin n) ℂ) (u y : PV)
    (hM : ∀ a b,DifferentiableAt ℝ (fun z=>M z a b) y)
    (hN : ∀ a b,DifferentiableAt ℝ (fun z=>N z a b) y) :
    ttMinusMat (M-N) u y=ttMinusMat M u y-ttMinusMat N u y := by
  ext a b
  rw [ttMinusMat_eval,ttMinusMat_eval,ttMinusMat_eval,Matrix.sub_apply]
  change DerivativeTypes.minusPart (fderiv ℝ (fun z=>M z a b-N z a b) y) u =
    DerivativeTypes.minusPart (fderiv ℝ (fun z=>M z a b) y) u-
      DerivativeTypes.minusPart (fderiv ℝ (fun z=>N z a b) y) u
  rw [fderiv_fun_sub (hM a b) (hN a b)]
  simp [DerivativeTypes.minusPart,smul_eq_mul]
  ring

private theorem ttKernelConnection_minus (i : X) (x y u : PV)
    (hi : Q y ∈ ppavBaseSet hg i) :
    ttMinusMat (ttKernelConnection hg i x) u y =
      ttA hg i y*(ttMinusMat (ttConnA hg x) u y+
        ttMinusMat (fun z=>R z*ttCovariantG hg x z) u y)*ttB hg i y := by
  let D := ttDerivMat (ttB hg i) x
  let b := ttB hg i
  let a := ttA hg i
  let c := ttConnA hg x
  let rv := fun z=>R z*ttCovariantG hg x z
  have he : ttKernelConnection hg i x=ᶠ[𝓝 y]
      fun z=>a z*((D z+c z*b z)+rv z*b z) := by
    filter_upwards [ttOverlap_nhds hg i i hi hi] with z hz
    exact ttKernelConnection_expand hg i x z hz.1
  -- use explicit indices to avoid shadowing the fixed native chart.
  have ha' (r : Fin 4) (s : Fin 10) : DifferentiableAt ℝ (fun z=>a z r s) y :=
    ((ttA_holo hg i y hi r s).differentiableAt (by simp)).restrictScalars ℝ
  have hb' (r : Fin 10) (s : Fin 4) : DifferentiableAt ℝ (fun z=>b z r s) y :=
    ((ttB_holo hg i y hi r s).differentiableAt (by simp)).restrictScalars ℝ
  have hd' (r : Fin 10) (s : Fin 4) : DifferentiableAt ℝ (fun z=>D z r s) y :=
    ((ttDerivB_holo hg i x y hi r s).differentiableAt (by simp)).restrictScalars ℝ
  have hc' (r s : Fin 10) : DifferentiableAt ℝ (fun z=>c z r s) y :=
    (ttConnA_smooth hg x r s).differentiable (by simp) y
  have hr (r : Fin 10) (s : Fin 6) := ((ttR_map hg).1 r s).differentiable (by simp) y
  have hv (r : Fin 6) (s : Fin 10) := (ttCovariantG_smooth hg x r s).differentiable (by simp) y
  have hrv (r s : Fin 10) : DifferentiableAt ℝ (fun z=>rv z r s) y :=
    ttLocalD_mul R (ttCovariantG hg x) hr hv r s
  have hcb (r s) := ttLocalD_mul c b hc' hb' r s
  have hrvb (r s) := ttLocalD_mul rv b hrv hb' r s
  have hsum (r s) : DifferentiableAt ℝ (fun z=>(D z+c z*b z+rv z*b z) r s) y :=
    ((hd' r s).add (hcb r s)).add (hrvb r s)
  rw [ttMinusMat_congr he,ttMinusMat_mul _ _ _ _ ha' hsum]
  have hzA : ttMinusMat a u y=0 := ttMinusMat_holo a u y
    (fun r s=>(ttA_holo hg i y hi r s).differentiableAt (by simp))
  have hzB : ttMinusMat b u y=0 := ttMinusMat_holo b u y
    (fun r s=>(ttB_holo hg i y hi r s).differentiableAt (by simp))
  have hzD : ttMinusMat D u y=0 := ttMinusMat_holo D u y
    (fun r s=>(ttDerivB_holo hg i x y hi r s).differentiableAt (by simp))
  rw [hzA,Matrix.zero_mul,zero_add]
  change a y*ttMinusMat (D+(fun z=>c z*b z)+(fun z=>rv z*b z)) u y=_
  have hdcb (r s) : DifferentiableAt ℝ (fun z=>(D+(fun z=>c z*b z)) z r s) y :=
    (hd' r s).add (hcb r s)
  rw [ttMinusMat_add _ _ _ _ hdcb hrvb,ttMinusMat_add D _ _ _ hd' hcb,
    ttMinusMat_mul c b _ _ hc' hb',ttMinusMat_mul rv b _ _ hrv hb',hzB,hzD,
    Matrix.mul_zero,Matrix.mul_zero,add_zero,add_zero,zero_add,
    ←Matrix.add_mul,←Matrix.mul_assoc]


private theorem ttKernelConnection_retract (i : X) (x y u : PV)
    (hi : Q y ∈ ppavBaseSet hg i) :
    (-ttν) • ttMinusMat (ttKernelConnection hg i x) u y=
      ttA hg i y*ttEval (ttRetract hg 0 (ttAtTotal hg x)).val y ![u]*ttB hg i y := by
  let C := ttEval (ttAtA hg x) y ![u]
  let D := ttEval (ttAtB hg x) y ![u]
  let V := ttAtV hg x y
  let S := ttEval (ttGrad R) y ![u]
  have hc : (-ttν) • ttMinusMat (ttConnA hg x) u y=C := by
    rw [ttMinusMat_eval,←ttEval_smul,←ttAtA_eq_gradient]
  have hRV (a b) : DifferentiableAt ℝ (fun z=>(R z*ttCovariantG hg x z) a b) y :=
    ttLocalD_mul R (ttCovariantG hg x)
      (fun r s=>((ttR_map hg).1 r s).differentiable (by simp) y)
      (fun r s=>(ttCovariantG_smooth hg x r s).differentiable (by simp) y) a b
  have hv : ttMinusMat (fun z=>R z*ttAtV hg x z) u y =
      ttν • ttMinusMat (fun z=>R z*ttCovariantG hg x z) u y := by
    have he : (fun z=>R z*ttAtV hg x z)=(fun z=>ttν • (R z*ttCovariantG hg x z)) := by
      funext z
      rw [ttAtV,Matrix.mul_smul]
    rw [he,ttMinusMat_smul_const _ _ _ _ hRV]
  have hD : ttMinusMat (ttAtV hg x) u y=G y*C-D*G y := by
    rw [ttMinusMat_eval,ttAtV_grad,ttEval_sub,ttEval_left,ttEval_right]
  have hv' : ttν • ttMinusMat (fun z=>R z*ttCovariantG hg x z) u y=
      S*V+R y*(G y*C-D*G y) := by
    rw [←hv,ttMinusMat_mul R (ttAtV hg x) u y
      (fun a b=>((ttR_map hg).1 a b).differentiable (by simp) y)
      (fun a b=>((ttAtV_smoothMap hg x).1 a b).differentiable (by simp) y),
      ttMinusMat_eval R,hD]
  rw [ttKernelConnection_minus hg i x y u hi,←Matrix.smul_mul,←Matrix.mul_smul,smul_add,
    hc,show (-ttν) • ttMinusMat (fun z=>R z*ttCovariantG hg x z) u y =
      -(ttν • ttMinusMat (fun z=>R z*ttCovariantG hg x z) u y) by rw [neg_smul],
    hv',ttAtProjected_one]
  change ttA hg i y*(C-(S*V+R y*(G y*C-D*G y)))*ttB hg i y=
    ttA hg i y*(P y*C*P y-S*V*P y)*ttB hg i y
  have he : C-(S*V+R y*(G y*C-D*G y)) =
      P y*C-S*V+R y*D*G y := by
    rw [ttP_eq]
    simp only [Matrix.sub_mul,Matrix.mul_sub,Matrix.one_mul,Matrix.mul_assoc]
    abel
  rw [he]
  simp only [Matrix.add_mul,Matrix.mul_add,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_assoc,
    ttGB hg i y hi,ttPB hg i y hi,Matrix.mul_zero,add_zero]

variable {ι : Type} [Fintype ι] [DecidableEq ι]

private theorem ttConnDiffRaw_minus_eval (c : d4WitnessCharts hg ι) (i : X) (x y u : PV)
    (hi : Q y ∈ ppavBaseSet hg i) :
    ttA hg i y*ttMinusMat (ttConnDiffRaw hg c x) u y*ttB hg i y =
      ttMinusMat (ttConnDiffLocal hg c i x) u y := by
  let b := ttB hg i
  let a := ttA hg i
  let d := ttConnDiffLocal hg c i x
  have he : ttConnDiffRaw hg c x=ᶠ[𝓝 y] fun z=>b z*d z*a z*P z := by
    filter_upwards [ttOverlap_nhds hg i i hi hi] with z hz
    exact ttConnDiffRaw_local hg c i x z hz.1
  have ha (r : Fin 4) (s : Fin 10) :=
    ((ttA_holo hg i y hi r s).differentiableAt (by simp)).restrictScalars ℝ
  have hb (r : Fin 10) (s : Fin 4) :=
    ((ttB_holo hg i y hi r s).differentiableAt (by simp)).restrictScalars ℝ
  have hd (r s : Fin 4) := (ttConnDiffLocal_smooth hg c i x y hi r s).differentiableAt (by simp)
  have hp (r s : Fin 10) := ((ttP_map hg).1 r s).differentiable (by simp) y
  have hbd := ttLocalD_mul b d hb hd
  have hbda := ttLocalD_mul (fun z=>b z*d z) a hbd ha
  have hzA : ttMinusMat a u y=0 := ttMinusMat_holo a u y
    (fun r s=>(ttA_holo hg i y hi r s).differentiableAt (by simp))
  have hzB : ttMinusMat b u y=0 := ttMinusMat_holo b u y
    (fun r s=>(ttB_holo hg i y hi r s).differentiableAt (by simp))
  rw [ttMinusMat_congr he,ttMinusMat_mul _ _ _ _ hbda hp,
    ttMinusMat_mul _ _ _ _ hbd ha,ttMinusMat_mul b d _ _ hb hd,hzA,hzB,
    Matrix.zero_mul,Matrix.mul_zero,zero_add,add_zero]
  have hzP : ttMinusMat P u y*b y=0 := by
    rw [ttMinusMat_eval,ttGrad_P,show ttEval (-ttRight (ttGrad R) G) y ![u]=
      -ttEval (ttRight (ttGrad R) G) y ![u] by ext r s; rfl,ttEval_right,
      Matrix.neg_mul,Matrix.mul_assoc,ttGB hg i y hi,Matrix.mul_zero,neg_zero]
  rw [Matrix.mul_add,Matrix.add_mul]
  simp only [Matrix.mul_assoc,hzP,Matrix.mul_zero,add_zero,ttPB hg i y hi]
  have heq (M : Matrix (Fin 4) (Fin 4) ℂ) : a y*(b y*M)=M := by
    rw [←Matrix.mul_assoc,ttAB hg i y hi,Matrix.one_mul]
  rw [heq]
  change ttMinusMat d u y*(a y*b y)+a y*(b y*(d y*(a y*(ttMinusMat P u y*b y))))=_
  rw [show a y*b y=1 from ttAB hg i y hi,Matrix.mul_one,hzP,
    Matrix.mul_zero,Matrix.mul_zero,Matrix.mul_zero,Matrix.mul_zero,add_zero]

private def ttConnDiffSection (c : d4WitnessCharts hg ι) (x : PV) : ttSections A A 0 :=
  ttZeroSection A A (ttConnDiffRaw hg c x) (ttConnDiffRaw_smoothMap hg c x)

private theorem ttConnDiffSection_G (c : d4WitnessCharts hg ι) (x : PV) :
    ttGA hg A 0 (ttConnDiffSection hg c x)=0 := by
  apply Subtype.ext
  apply ttForm_ext
  intro y v
  change ttEval (ttLeft G (ttAsZero (ttConnDiffRaw hg c x))) y v=
    ttEval (0 : ttForm g 6 10 0) y v
  rw [ttEval_left,ttAsZero_eval,ttEval_zero,ttConnDiffRaw_kernel]

private theorem ttConnDiffSection_P (c : d4WitnessCharts hg ι) (x : PV) :
    ttAP hg A 0 (ttConnDiffSection hg c x)=ttConnDiffSection hg c x := by
  apply Subtype.ext
  apply ttForm_ext
  intro y v
  change ttEval (ttRight (ttAsZero (ttConnDiffRaw hg c x)) P) y v=
    ttEval (ttAsZero (ttConnDiffRaw hg c x)) y v
  rw [ttEval_right,ttAsZero_eval,ttConnDiffRaw_right]

private def ttConnDiffNative (c : d4WitnessCharts hg ι) (x : PV) :
    BundleEndPureForm L₀ E 0 0 :=
  ttDescendPure hg (ttConnDiffSection hg c x) (ttConnDiffSection_G hg c x)

private theorem ttConnDiffNative_D_eval (c : d4WitnessCharts hg ι) (i : X) (x y u : PV)
    (hi : Q y ∈ ppavBaseSet hg i) :
    ttEval (ttNativeAt hg (bundleEndDolbeaultD L₀ E 0 0 (ttConnDiffNative hg c x)) i) y ![u]=
      ttMinusMat (ttConnDiffLocal hg c i x) u y := by
  rw [ttConnDiffNative,ttDescendPure_D hg _ _ (ttConnDiffSection_P hg c x)]
  let F := ttAP hg A 1 (δ A A 0 (ttConnDiffSection hg c x))
  have hG : ttGA hg A 1 F=0 := by
    dsimp [F]
    rw [ttGA_AP,←ttD_GA,ttConnDiffSection_G,map_zero,map_zero]
  have he := ttDescend_local hg F.val F.property.2.2 (ttSection_kernel hg F hG) i y hi
  have hev := congrArg (fun M : Matrix (Fin 4) (Fin 4) (Alt 1 PV)=>fun a b=>M a b ![u]) he
  change ttEval (ttNativeAt hg (ttDescend hg F.val) i) y ![u]=
    ttEval (ttRight (ttLeft (ttA hg i) F.val) (ttB hg i)) y ![u] at hev
  rw [hev,ttEval_right,ttEval_left]
  change ttA hg i y*ttEval (ttRight (ttD (ttAsZero (ttConnDiffRaw hg c x))) P) y ![u]*ttB hg i y=_
  rw [ttD_AsZero (ttConnDiffRaw hg c x) (fun a b=>((ttConnDiffRaw_smoothMap hg c x).1 a b).differentiable (by simp)),
    ttEval_right,Matrix.mul_assoc (ttA hg i y),Matrix.mul_assoc,ttPB hg i y hi,←ttMinusMat_eval,
    ←Matrix.mul_assoc,ttConnDiffRaw_minus_eval hg c i x y u hi]


private theorem ttNativeAtiyah_compare_eval (c : d4WitnessCharts hg ι) (i : X) (x y u : PV)
    (hi : Q y ∈ ppavBaseSet hg i) :
    ttEval (ttNativeAt hg (rawEndHoloInterior L₀ E x (atiyahCurvatureForm L₀ E c)) i) y ![u]=
      ttA hg i y*ttEval (ttRetract hg 0 (ttAtTotal hg x)).val y ![u]*ttB hg i y+
        (-ttν) • ttEval (ttNativeAt hg (bundleEndDolbeaultD L₀ E 0 0 (ttConnDiffNative hg c x)) i) y ![u] := by
  have hC (a b) : DifferentiableAt ℝ (fun z=>ttNativeConnection hg c i x z a b) y :=
    (ttNativeConnection_entry_smooth hg c i x y hi a b).differentiableAt (by simp)
  have hΔ (a b) : DifferentiableAt ℝ (fun z=>ttConnDiffLocal hg c i x z a b) y :=
    (ttConnDiffLocal_smooth hg c i x y hi a b).differentiableAt (by simp)
  have hK (a b) : DifferentiableAt ℝ (fun z=>ttKernelConnection hg i x z a b) y := by
    have he : (fun z=>ttKernelConnection hg i x z a b)=
        (fun z=>ttNativeConnection hg c i x z a b-ttConnDiffLocal hg c i x z a b) := by
      funext z; unfold ttConnDiffLocal; rw [Matrix.sub_apply]; abel
    rw [he]
    exact (hC a b).sub (hΔ a b)
  have hd : ttMinusMat (ttConnDiffLocal hg c i x) u y =
      ttMinusMat (ttNativeConnection hg c i x) u y-
        ttMinusMat (ttKernelConnection hg i x) u y := ttMinusMat_sub _ _ _ _ hC hK
  rw [ttNativeInterior_connection hg c i x y u hi,←ttKernelConnection_retract hg i x y u hi,
    ttConnDiffNative_D_eval hg c i x y u hi,hd,smul_sub]
  abel

/-- The genuine native Atiyah contraction differs from the projection of
the closed total cocycle by a genuine native Dolbeault coboundary, for
every allowed weighted chart system. -/
private theorem ttNativeAtiyah_compare (c : d4WitnessCharts hg ι) (x : PV) :
    rawEndHoloInterior L₀ E x (atiyahCurvatureForm L₀ E c)=
      ttDescend hg (ttRetract hg 0 (ttAtTotal hg x)).val+
        (-ttν) • bundleEndDolbeaultD L₀ E 0 0 (ttConnDiffNative hg c x) := by
  funext z
  apply AlternatingMap.ext
  intro v
  apply nativeEndMatrix_injective L₀ E (mem_baseSet_trivializationAt _ _ z)
  let y := Quotient.out z
  have hy : Q y=z := Quotient.out_eq z
  have hi : Q y ∈ ppavBaseSet hg z := by rw [hy]; exact self_mem_ppavBaseSet hg _
  have hv : v=![v 0] := by funext j; fin_cases j; rfl
  have h := ttNativeAtiyah_compare_eval hg c z x y (v 0) hi
  rw [←hv,ttNativeAt_eval,ttNativeAt_eval,hy] at h
  rw [←ttDescend_center hg _ z v] at h
  rw [h]
  ext a b
  simp only [Pi.add_apply,Pi.smul_apply,add_apply,smul_apply,
    Matrix.add_apply,Matrix.smul_apply,nativeEndMatrix_apply]
  unfold trivEntryLM
  simp [LinearMap.add_apply,LinearMap.smul_apply]

end NativeAtiyahComparison

end
end TruthMines.Results.WeakSemiregularityObstruction
