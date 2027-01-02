/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerStaticCoupledSmooth
import Mathlib.Tactic

/-! # Smooth actual selected even profiles

The true meridian smoothness and the actual original interior
fields give smooth density, regular and conformal profiles on the
common signed strip. The new values at its seam are precisely
those supplied by the verified continuous extension and trace.
-/
@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory Metric Function
open scoped Topology ContDiff NNReal ENNReal Laplacian
open TruthMines.Core.Analysis
open TruthMines.Core.Analysis.HolderSpaces
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
open TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson
namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

set_option maxHeartbeats 1600000 in
theorem staticCorner_selected_profiles_smooth
    {Λ Dstar a c:ℝ}(ha:0<a)(haπ:2*a≤Real.pi/2)(hc:0<c)
    (v p σ H W conf:E₂→ℝ)(upper:Bool)
    (hv:ContDiffOn ℝ ∞ v (nativeCornerStrip 0 (Real.pi/2)))
    (hp:ContDiffOn ℝ ∞ p (nativeCornerStrip 0 (Real.pi/2)))
    (hσ:ContDiffOn ℝ ∞ σ (nativeCornerStrip 0 (Real.pi/2)))
    (hpos:∀z∈nativeCornerStrip 0 (Real.pi/2),0<v z)
    (hHC:ContDiffOn ℝ 2 H (nativeCornerStrip (-(2*a)) (2*a)))
    (hWC:ContDiffOn ℝ 2 W (nativeCornerStrip (-(2*a)) (2*a)))
    (hWH:∀s:ℝ,∃K:ℝ≥0,HolderOnWith K (1/4:ℝ≥0) (iteratedFDeriv ℝ 2 W)
      (closedBall (microscopicEuclidean (s,0)) (2*a)))
    (hGB:∀z∈nativeCornerStrip (-(2*a)) (2*a),4*c/Real.pi≤staticEdgeGlobalCoefficient v upper z)
    (hGE:∀z∈nativeCornerStrip (-(2*a)) (2*a),
      staticEdgeGlobalCoefficient v upper (microscopicEuclidean (z 0,-z 1))=staticEdgeGlobalCoefficient v upper z)
    (hHE:∀t d:ℝ,H (microscopicEuclidean (t,-d))=H (microscopicEuclidean (t,d)))
    (hSE:∀t d:ℝ,evenLineExtension conf (microscopicEuclidean (t,-d))=
      evenLineExtension conf (microscopicEuclidean (t,d)))
    (hSum:∀z:E₂,W z=evenLineExtension conf z+H z)
    (hFact:∀z∈nativeCornerStrip (-(2*a)) (2*a),
      v (polarAffine 0 (cornerNormalOffset upper) upper z)=z 1*staticEdgeGlobalCoefficient v upper z)
    (hMatch:∀z∈nativeCornerStrip 0 (2*a),
      evenLineExtension conf z=σ (polarAffine 0 (cornerNormalOffset upper) upper z)∧
      H z=cornerStaticRegularField v p upper (polarAffine 0 (cornerNormalOffset upper) upper z))
    (hWEq:∀z∈nativeCornerStrip (-(2*a)) (2*a),
      Δ W z=staticCornerEvenConformalSource Λ Dstar conf H z)
    (hRad:∀s:ℝ,
      let G4:=staticCornerGlobalDensityRadial4 v upper s
      let G3:=staticCornerGlobalDensityRadial3 v upper s
      let H3:=staticCornerRegularEvenRadial3 H s
      StaticLocalHolderRep 4 2 (1/4:ℝ≥0) G4 0 (2*a)∧
      (∀z∈ball (0:E₄) (2*a),Δ G4 z= -staticCornerEvenPotential4 Λ Dstar s conf z*G4 z)∧
      StaticLocalHolderRep 3 2 (1/3:ℝ≥0) H3 0 (2*a)∧
      (∀z∈ball (0:E₃) (2*a),Δ H3 z= -staticCornerEvenPotential3 Λ Dstar s conf z/2-
        ∑i:Fin 3,partialDeriv i G3 z*partialDeriv i H3 z/G3 z)):
    let G:=staticEdgeGlobalCoefficient v upper
    let U:=nativeCornerStrip (-(2*a)) (2*a)
    ContDiffOn ℝ ∞ G U∧ContDiffOn ℝ ∞ H U∧ContDiffOn ℝ ∞ (evenLineExtension conf) U:=by
  intro G U
  let S:=evenLineExtension conf
  let A:=nativeCornerStrip 0 (2*a)
  let P:=nativeCornerStrip 0 (Real.pi/2)
  let E:=polarAffine 0 (cornerNormalOffset upper) upper
  have hQ(z:E₂):staticCornerEvenPotential Λ Dstar conf z=staticCornerCoupledPotential Λ Dstar H W z:=by
    unfold staticCornerEvenPotential staticCornerCoupledPotential
    rw [hSum z]
    change 2*Λ*Dstar*Real.exp (2*S z)=_
    rw [add_sub_cancel_right]
  have hPacked(z:E₂):microscopicEuclidean (z 0,z 1)=z:=by
    ext i;fin_cases i <;> rfl
  have hEvenH(z:E₂):H (microscopicEuclidean (z 0,-z 1))=H z:=by
    rw [hHE,hPacked]
  have hEvenS(z:E₂):S (microscopicEuclidean (z 0,-z 1))=S z:=by
    change evenLineExtension conf (microscopicEuclidean (z 0,-z 1))=evenLineExtension conf z
    rw [hSE,hPacked]
  have hEvenW(z:E₂):W (microscopicEuclidean (z 0,-z 1))=W z:=by
    rw [hSum,hSum,hEvenH]
    exact congrArg (fun x:ℝ=>x+H z) (hEvenS z)
  have hHE':∀z∈U,H (evenNormalReflect z)=H z:=by
    intro z _
    have E':evenNormalReflect z=microscopicEuclidean (z 0,-z 1):=by
      ext i;fin_cases i
      · exact (evenNormalReflect_coords z).1
      · exact (evenNormalReflect_coords z).2
    rw [E',hEvenH]
  have hWJet(z:E₂)(hz:z∈U):
      Δ W z= -(∑i:Fin 2,(partialDeriv i H z)^2)-staticCornerCoupledPotential Λ Dstar H W z/2:=by
    rw [hWEq z hz,staticCornerEvenConformalSource_eq_jet Λ Dstar conf H (hHC.of_le (by norm_num)) hHE' hz]
    have eq:staticCornerCoupledPotential Λ Dstar H W z=2*Λ*Dstar*Real.exp (2*S z):=by
      unfold staticCornerCoupledPotential
      rw [hSum z,add_sub_cancel_right]
    rw [eq]
  have hBall(t:ℝ):ball (microscopicEuclidean (t,0)) (2*a)⊆U:=by
    intro z hz
    have J:=microscopic_coordinate_abs_le (z-microscopicEuclidean (t,0)) 1
    change |z 1-0|≤‖z-microscopicEuclidean (t,0)‖ at J
    rw [sub_zero,←dist_eq_norm] at J
    exact abs_lt.mp (J.trans_lt hz)
  have hOrders(t:ℝ)(k:ℕ):
      ∃R>0,R≤a∧
      StaticLocalHolderRep 4 (k+2) (1/4:ℝ≥0) (staticCornerGlobalDensityRadial4 v upper t) 0 R∧
      StaticLocalHolderRep 3 (k+2) (1/4:ℝ≥0) (staticCornerRegularEvenRadial3 H t) 0 R∧
      StaticLocalHolderRep 2 (k+2) (1/4:ℝ≥0) W (microscopicEuclidean (t,0)) R:=by
    obtain ⟨hG4,hG4Eq,hH3,hH3Eq⟩:=hRad t
    obtain ⟨hG,hH,hW⟩:=staticCornerCoupled_C2_local_base ha
      (staticCornerGlobalDensityRadial4 v upper t) (staticCornerRegularEvenRadial3 H t) W t
      hG4 hH3 hWC (hWH t)
    have hG4E(z:E₄)(hz:z∈ball (0:E₄) (2*a)):
        Δ (staticCornerGlobalDensityRadial4 v upper t) z=
          -staticCornerCoupledPotential Λ Dstar H W (staticCornerRadialInput4 t z)*
            staticCornerGlobalDensityRadial4 v upper t z:=by
      rw [hG4Eq z hz,staticCornerEvenPotential4,hQ]
    have hH3E(z:E₃)(hz:z∈ball (0:E₃) (2*a)):
        Δ (staticCornerRegularEvenRadial3 H t) z=
          -staticCornerCoupledPotential Λ Dstar H W (staticCornerRadialInput3 t z)/2-
            ∑i:Fin 3,partialDeriv i (staticCornerGlobalDensityRadial3 v upper t) z*
              partialDeriv i (staticCornerRegularEvenRadial3 H t) z/staticCornerGlobalDensityRadial3 v upper t z:=by
      rw [hH3Eq z hz,staticCornerEvenPotential3,hQ]
    exact staticCorner_coupled_holder_all_orders (a:=2*a) (b:=a) (by positivity) ha (by linarith)
      v H W upper t (fun z _=>hEvenH z) (fun z _=>hEvenW z)
      (fun z hz=>(by positivity:0<4*c/Real.pi).trans_le (hGB z (hBall t hz)))
      hG4E hH3E (fun z hz=>hWJet z (hBall t hz)) hG hH hW k
  have hAxisG(t:ℝ):ContDiffAt ℝ ∞ G (microscopicEuclidean (t,0)):=by
    apply staticLocalHolderRep_contDiffAt_infty (α:=(1/4:ℝ≥0))
    intro k
    obtain ⟨R,hR,hRa,hG,_,_⟩:=hOrders t k
    refine ⟨R,hR,?_⟩
    exact staticCornerRadial4_meridian_rep (by exact_mod_cast (show (1:ℝ)/4≤1 by norm_num)) G t
      (fun z hz=>hGE z (hBall t (ball_subset_ball (by linarith) hz))) hG
  have hAxisH(t:ℝ):ContDiffAt ℝ ∞ H (microscopicEuclidean (t,0)):=by
    apply staticLocalHolderRep_contDiffAt_infty (α:=(1/4:ℝ≥0))
    intro k
    obtain ⟨R,hR,hRa,_,hH,_⟩:=hOrders t k
    exact ⟨R,hR,staticCornerRadial3_meridian_rep (by exact_mod_cast (show (1:ℝ)/4≤1 by norm_num)) H t
      (fun z _=>hEvenH z) hH⟩
  have hAxisW(t:ℝ):ContDiffAt ℝ ∞ W (microscopicEuclidean (t,0)):=by
    apply staticLocalHolderRep_contDiffAt_infty (α:=(1/4:ℝ≥0))
    intro k
    obtain ⟨R,hR,_,_,_,hW⟩:=hOrders t k
    exact ⟨R,hR,hW⟩
  have hAxisS(t:ℝ):ContDiffAt ℝ ∞ S (microscopicEuclidean (t,0)):=by
    have E':W-H=S:=by funext z;change W z-H z=S z;rw [hSum z,add_sub_cancel_right]
    rw [←E']
    exact (hAxisW t).sub (hAxisH t)
  have hE:ContDiff ℝ ∞ E:=polarAffine_smooth _ _ _
  have hMap:MapsTo E A P:=by
    intro z hz
    change 0<(E z) 1∧(E z) 1<Real.pi/2
    rw [(polarAffine_coords 0 (cornerNormalOffset upper) upper z).2]
    cases upper <;> dsimp [cornerNormalOffset] <;> constructor <;> linarith [hz.1,hz.2]
  have hReg:ContDiffOn ℝ ∞ (cornerStaticRegularField v p upper) P:=by
    cases upper
    · exact (hv.log (fun z hz=>(hpos z hz).ne')).sub hp
    · exact hp
  have hGPos:ContDiffOn ℝ ∞ G A:=by
    let L:E₂→L[ℝ]ℝ:=EuclideanSpace.proj (𝕜:=ℝ) (1:Fin 2)
    have hL:ContDiff ℝ ∞ (fun z:E₂=>z 1):=L.contDiff
    apply ((hv.comp hE.contDiffOn hMap).div hL.contDiffOn (fun z hz=>ne_of_gt hz.1)).congr
    intro z hz
    have hzU:z∈U:=⟨by linarith [hz.1],hz.2⟩
    change G z=v (polarAffine 0 (cornerNormalOffset upper) upper z)/(z 1)
    rw [hFact z hzU]
    exact (mul_div_cancel_left₀ _ (ne_of_gt hz.1)).symm
  have hHPos:ContDiffOn ℝ ∞ H A:=
    (hReg.comp hE.contDiffOn hMap).congr (fun z hz=>(hMatch z hz).2)
  have hSPos:ContDiffOn ℝ ∞ S A:=
    (hσ.comp hE.contDiffOn hMap).congr (fun z hz=>(hMatch z hz).1)
  exact ⟨staticCorner_evenField_smooth_of_axis (by positivity) G hGPos hGE hAxisG,
    staticCorner_evenField_smooth_of_axis (by positivity) H hHPos (fun z _=>hEvenH z) hAxisH,
    staticCorner_evenField_smooth_of_axis (by positivity) S hSPos (fun z _=>hEvenS z) hAxisS⟩

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
