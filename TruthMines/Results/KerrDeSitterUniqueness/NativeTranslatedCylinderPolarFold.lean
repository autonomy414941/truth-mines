/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeTranslatedCylinderAreaGeometry
public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskEvenStripGeometry
import Mathlib.Tactic

/-! Reflected smooth extension of the true area factor. The global
extension is determined by the principal strip, and smoothness follows
from its local signed germs, not from differentiating the fold. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Function
open scoped Topology ContDiff
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

def polarFoldExtension (f:OrbitPlane→ℝ)(p:OrbitPlane):ℝ:=
  f (p.1,foldedAngle Real.pi p.2)

theorem polarFoldExtension_principal (f:OrbitPlane→ℝ):
    EqOn (polarFoldExtension f) f infiniteAreaStrip:=by
  intro p hp
  rw [polarFoldExtension,foldedAngle_principal Real.pi_pos hp.2]

theorem polarFoldExtension_even0 (f:OrbitPlane→ℝ)(x y:ℝ):
    polarFoldExtension f (x,-y)=polarFoldExtension f (x,y):=by
  simp only [polarFoldExtension,foldedAngle_neg]

theorem polarFoldExtension_evenPi (f:OrbitPlane→ℝ)(x y:ℝ):
    polarFoldExtension f (x,2*Real.pi-y)=polarFoldExtension f (x,y):=by
  simp only [polarFoldExtension,foldedAngle_reflect Real.pi_pos]

theorem polarFoldExtension_period (f:OrbitPlane→ℝ)(x y:ℝ)(n:ℤ):
    polarFoldExtension f (x,y+(n:ℝ)*(2*Real.pi))=polarFoldExtension f (x,y):=by
  simp only [polarFoldExtension,foldedAngle_add_period Real.pi_pos]

theorem polarFoldExtension_signed_agreement {η:ℝ}(hη:0<η)(hηπ:η≤Real.pi)
    (f:OrbitPlane→ℝ)
    (he:∀edge∈({0,Real.pi}:Set ℝ),∀p∈translatedCylinderOrbitStrip η,
      (p.1,2*edge-p.2)∈translatedCylinderOrbitStrip η→f (p.1,2*edge-p.2)=f p):
    EqOn (polarFoldExtension f) f (translatedCylinderOrbitStrip η):=by
  intro p hp
  by_cases hn:p.2<0
  · have hp':(p.1,-p.2)∈infiniteAreaStrip:=⟨mem_univ _,⟨by linarith,by linarith [hp.2.1]⟩⟩
    have hh':(p.1,2*(0:ℝ)-p.2)∈translatedCylinderOrbitStrip η:=by
      refine ⟨mem_univ _,?_⟩
      constructor <;> dsimp <;> linarith [hp'.2.1,hp'.2.2]
    have E:=he 0 (by simp) p hp hh'
    rw [show 2*(0:ℝ)-p.2= -p.2 by ring] at E
    calc
      _=polarFoldExtension f (p.1,-p.2):=(polarFoldExtension_even0 f p.1 p.2).symm
      _=f (p.1,-p.2):=polarFoldExtension_principal f hp'
      _=f p:=E
  by_cases hs:Real.pi<p.2
  · have hp':(p.1,2*Real.pi-p.2)∈infiniteAreaStrip:=⟨mem_univ _,⟨by linarith [hp.2.2],by linarith⟩⟩
    have hh':(p.1,2*Real.pi-p.2)∈translatedCylinderOrbitStrip η:=⟨mem_univ _,⟨by linarith [hp'.2.1],by linarith [hp'.2.2]⟩⟩
    calc
      _=polarFoldExtension f (p.1,2*Real.pi-p.2):=(polarFoldExtension_evenPi f p.1 p.2).symm
      _=f (p.1,2*Real.pi-p.2):=polarFoldExtension_principal f hp'
      _=f p:=he Real.pi (by simp) p hp hh'
  exact polarFoldExtension_principal f ⟨mem_univ _,⟨le_of_not_gt hn,le_of_not_gt hs⟩⟩

/-- Global smoothness of the polar fold, using an actual smooth signed
germ after an integer shift and, if necessary, a polar reflection. -/
theorem polarFoldExtension_smooth {η:ℝ}(hη:0<η)(hηπ:η≤Real.pi)
    (f:OrbitPlane→ℝ)(hf:ContDiffOn ℝ ∞ f (translatedCylinderOrbitStrip η))
    (he:∀edge∈({0,Real.pi}:Set ℝ),∀p∈translatedCylinderOrbitStrip η,
      (p.1,2*edge-p.2)∈translatedCylinderOrbitStrip η→f (p.1,2*edge-p.2)=f p):
    ContDiff ℝ ∞ (polarFoldExtension f):=by
  have Eq:=polarFoldExtension_signed_agreement hη hηπ f he
  have Oopen:IsOpen (translatedCylinderOrbitStrip η):=isOpen_univ.prod isOpen_Ioo
  rw [contDiff_iff_contDiffAt]
  intro p
  let P:=2*Real.pi
  have hP:0<P:=by dsimp[P];positivity
  let n:=⌊p.2/P⌋
  let a:ℝ:=p.2-n*P
  have ha:0≤a:=Int.sub_floor_div_mul_nonneg _ hP
  have ha':a<P:=Int.sub_floor_div_mul_lt _ hP
  let g₀:OrbitPlane→OrbitPlane:=fun z=>(z.1,z.2-(n:ℝ)*P)
  have gs₀:ContDiff ℝ ∞ g₀:=contDiff_fst.prodMk (contDiff_snd.sub contDiff_const)
  have e₀(z:OrbitPlane):polarFoldExtension f (g₀ z)=polarFoldExtension f z:=by
    change polarFoldExtension f (z.1,z.2-(n:ℝ)*P)=_
    have Ep:=polarFoldExtension_period f z.1 z.2 (-n)
    rw [Int.cast_neg,neg_mul,←sub_eq_add_neg] at Ep
    exact Ep
  let g:OrbitPlane→OrbitPlane:=if a≤Real.pi then g₀ else fun z=>(z.1,2*Real.pi-(g₀ z).2)
  have gs:ContDiff ℝ ∞ g:=by
    dsimp[g]
    split
    · exact gs₀
    · exact contDiff_fst.prodMk (contDiff_const.sub (contDiff_snd.comp gs₀))
  have gp:g p∈infiniteAreaStrip:=by
    dsimp[g]
    split
    · exact ⟨mem_univ _,⟨ha,by assumption⟩⟩
    · exact ⟨mem_univ _,⟨by change 0≤2*Real.pi-a;dsimp[P] at ha';linarith,by change 2*Real.pi-a≤Real.pi;linarith⟩⟩
  have gO:g p∈translatedCylinderOrbitStrip η:=⟨mem_univ _,⟨by linarith [gp.2.1],by linarith [gp.2.2]⟩⟩
  have eg(z:OrbitPlane):polarFoldExtension f (g z)=polarFoldExtension f z:=by
    dsimp[g]
    split
    · exact e₀ z
    · exact (polarFoldExtension_evenPi f (g₀ z).1 (g₀ z).2).trans (e₀ z)
  apply ContDiffAt.congr_of_eventuallyEq ((hf.contDiffAt (Oopen.mem_nhds gO)).comp p gs.contDiffAt)
  filter_upwards [gs.continuous.continuousAt.preimage_mem_nhds (Oopen.mem_nhds gO)] with z hz
  exact ((eg z).symm.trans (Eq hz))

/-- The genuine regular axial coefficient has a global smooth even
representative equal to the original coefficient on its actual signed
strip; its factorization on the closed principal domain is literal. -/
theorem translatedCylinder_globalAreaFactor {η J:ℝ}(hη:0<η)(hηπ:η≤Real.pi){v:Fin 4→E₂→ℝ}
    (hv:∀i,ContDiffOn ℝ ∞ (v i) (nativeCornerStrip (-η) (Real.pi+η)))
    (hf:∀K:Set E₂,IsCompact K→K⊆translatedCylinderPrincipal→∃m>0,∀z∈K,m≤v 0 z∧m≤v 1 z)
    (hr:∀i x y,microscopicEuclidean (x,y)∈nativeCornerStrip (-η) (Real.pi+η)→
        (microscopicEuclidean (x,-y)∈nativeCornerStrip (-η) (Real.pi+η)→
          v i (microscopicEuclidean (x,-y))=v i (microscopicEuclidean (x,y)))∧
        (microscopicEuclidean (x,2*Real.pi-y)∈nativeCornerStrip (-η) (Real.pi+η)→
          v i (microscopicEuclidean (x,2*Real.pi-y))=v i (microscopicEuclidean (x,y)))):
    let A:=polarFoldExtension (translatedCylinderAreaFactor v)
    ContDiff ℝ ∞ A∧(∀x y,A (x,-y)=A (x,y))∧
      (∀x y,A (x,2*Real.pi-y)=A (x,y))∧
      (∀p∈infiniteAreaStrip,0<A p)∧
      EqOn A (translatedCylinderAreaFactor v) (translatedCylinderOrbitStrip η)∧
      (∀p∈infiniteAreaStrip,completionDensity (translatedCylinderComparisonFields J v) p=Real.sin p.2*A p):=by
  intro A
  obtain ⟨As,Ap,Ae,_,_,_⟩:=translatedCylinder_geometry_regular (J:=J) hη hηπ hv hf hr
  have Eq:=polarFoldExtension_signed_agreement hη hηπ (translatedCylinderAreaFactor v) Ae
  refine ⟨polarFoldExtension_smooth hη hηπ _ As Ae,polarFoldExtension_even0 _,polarFoldExtension_evenPi _,?_,Eq,?_⟩
  · intro p hp
    change 0<polarFoldExtension (translatedCylinderAreaFactor v) p
    rw [polarFoldExtension_principal _ hp]
    exact Ap p ⟨mem_univ _,⟨by linarith [hp.2.1],by linarith [hp.2.2]⟩⟩
  · intro p hp
    rw [translatedCylinder_completionDensity_factor]
    change Real.sin p.2*translatedCylinderAreaFactor v p=Real.sin p.2*polarFoldExtension (translatedCylinderAreaFactor v) p
    rw [polarFoldExtension_principal _ hp]

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
