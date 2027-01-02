/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeOrbitFlatConvolution
import Mathlib.Tactic

/-! # The actual Euclidean two-block split for unweighted radial lifting

The split is built from the canonical sum-index linear isometry and the
ordinary product Haar measure. Signed single-coordinate blocks are
true one-dimensional Euclidean isometries, with no absolute-value
identification in the signed variable.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric MeasureTheory
open scoped ENNReal
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift

namespace TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson

def euclideanTwoBlockIso (m n:ℕ):
    Euclidean (m+n) ≃ₗᵢ[ℝ] WithLp 2 (Euclidean m×Euclidean n):=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
    (finSumFinEquiv (m:=m) (n:=n)).symm).trans
    (PiLp.sumPiLpEquivProdLpPiLp (𝕜:=ℝ) 2 (fun _:Fin m⊕Fin n=>ℝ))

def euclideanTwoBlockSplit (m n:ℕ)(z:Euclidean (m+n)):Euclidean m×Euclidean n:=
  WithLp.ofLp (euclideanTwoBlockIso m n z)

theorem euclideanTwoBlockSplit_fst_apply (m n:ℕ)(z:Euclidean (m+n))(i:Fin m):
    (euclideanTwoBlockSplit m n z).1 i=z (Fin.castAdd n i):=rfl

theorem euclideanTwoBlockSplit_snd_apply (m n:ℕ)(z:Euclidean (m+n))(i:Fin n):
    (euclideanTwoBlockSplit m n z).2 i=z (Fin.natAdd m i):=rfl

theorem euclideanTwoBlockSplit_measurePreserving (m n:ℕ):
    MeasurePreserving (euclideanTwoBlockSplit m n) volume
      ((volume:Measure (Euclidean m)).prod (volume:Measure (Euclidean n))):=
  (WithLp.volume_preserving_ofLp (Euclidean m) (Euclidean n)).comp
    (euclideanTwoBlockIso m n).measurePreserving

theorem euclideanTwoBlockSplit_distance (m n:ℕ)(x y:Euclidean (m+n)):
    orbitProductDistance (euclideanTwoBlockSplit m n x).1 (euclideanTwoBlockSplit m n x).2
      (euclideanTwoBlockSplit m n y)=‖x-y‖:=by
  rw [←(euclideanTwoBlockIso m n).norm_map (x-y),map_sub,WithLp.prod_norm_eq_of_L2]
  rfl

/-- The signed coordinate of a one-dimensional Euclidean block. -/
def euclideanOneSignedIso : Euclidean 1 ≃ₗᵢ[ℝ] ℝ where
  toLinearEquiv:=(PiLp.equivOfUnique 2 ℝ (fun _:Fin 1=>ℝ)).toLinearEquiv
  norm_map':=by
    intro x
    change ‖x (default:Fin 1)‖=‖x‖
    rw [EuclideanSpace.norm_eq,Fintype.sum_unique,Real.norm_eq_abs,sq_abs,Real.sqrt_sq_eq_abs]

def euclideanSignedRadialSplit (n:ℕ)(z:Euclidean (1+n)):ℝ×Euclidean n:=
  Prod.map euclideanOneSignedIso id (euclideanTwoBlockSplit 1 n z)

def euclideanRadialSignedSplit (n:ℕ)(z:Euclidean (n+1)):Euclidean n×ℝ:=
  Prod.map id euclideanOneSignedIso (euclideanTwoBlockSplit n 1 z)

theorem euclideanSignedRadialSplit_measurePreserving (n:ℕ):
    MeasurePreserving (euclideanSignedRadialSplit n) volume
      ((volume:Measure ℝ).prod (volume:Measure (Euclidean n))):=
  (euclideanOneSignedIso.measurePreserving.prod (MeasurePreserving.id volume)).comp
    (euclideanTwoBlockSplit_measurePreserving 1 n)

theorem euclideanRadialSignedSplit_measurePreserving (n:ℕ):
    MeasurePreserving (euclideanRadialSignedSplit n) volume
      ((volume:Measure (Euclidean n)).prod (volume:Measure ℝ)):=
  ((MeasurePreserving.id volume).prod euclideanOneSignedIso.measurePreserving).comp
    (euclideanTwoBlockSplit_measurePreserving n 1)

theorem euclideanSignedRadialSplit_distance (n:ℕ)(x y:Euclidean (1+n)):
    orbitProductDistance (euclideanSignedRadialSplit n x).1 (euclideanSignedRadialSplit n x).2
      (euclideanSignedRadialSplit n y)=‖x-y‖:=by
  rw [←euclideanTwoBlockSplit_distance 1 n x y]
  unfold euclideanSignedRadialSplit orbitProductDistance
  simp only [Prod.map_fst,Prod.map_snd,id_eq,←map_sub,LinearIsometryEquiv.norm_map]

theorem euclideanRadialSignedSplit_distance (n:ℕ)(x y:Euclidean (n+1)):
    orbitProductDistance (euclideanRadialSignedSplit n x).1 (euclideanRadialSignedSplit n x).2
      (euclideanRadialSignedSplit n y)=‖x-y‖:=by
  rw [←euclideanTwoBlockSplit_distance n 1 x y]
  unfold euclideanRadialSignedSplit orbitProductDistance
  simp only [Prod.map_fst,Prod.map_snd,id_eq,←map_sub,LinearIsometryEquiv.norm_map]

/-- Exact pullback of the actual ball-weighted integral through a
measure-preserving Euclidean block split. The concrete splits above
discharge both the distance and measure premises. -/
theorem euclidean_block_kernel_lintegral {n:ℕ}{A B:Type*}
    [NormedAddCommGroup A][NormedAddCommGroup B][MeasurableSpace A][MeasurableSpace B]
    [BorelSpace A][BorelSpace B][SecondCountableTopology A][SecondCountableTopology B]
    (μ:Measure A)(ν:Measure B)(split:Euclidean n→A×B)
    (hmp:MeasurePreserving split volume (μ.prod ν))
    (hD:∀x y,orbitProductDistance (split x).1 (split x).2 (split y)=‖x-y‖)
    {u:A→ℝ}{v:B→ℝ}(hu:Measurable u)(hv:Measurable v)
    (c:Euclidean n)(r:ℝ)(k:ℕ){f:Euclidean 2→ℝ≥0∞}(hf:Measurable f):
    (∫⁻ y in ball c r,ENNReal.ofReal ((‖c-y‖^k)⁻¹)*
       f (microscopicEuclidean (u (split y).1,v (split y).2)))=
    ∫⁻ z in {z|orbitProductDistance (split c).1 (split c).2 z<r},
      ENNReal.ofReal ((orbitProductDistance (split c).1 (split c).2 z^k)⁻¹)*
        f (microscopicEuclidean (u z.1,v z.2)) ∂μ.prod ν:=by
  let P:=orbitProductDistance (split c).1 (split c).2
  let S:Set (A×B):={z|P z<r}
  let F:=fun z:A×B=>ENNReal.ofReal ((P z^k)⁻¹)*f (microscopicEuclidean (u z.1,v z.2))
  have hS:MeasurableSet S:=measurableSet_lt
    (orbitProductDistance_continuous _ _).measurable measurable_const
  have hF:Measurable F:=((Measurable.inv (Measurable.pow_const
    (orbitProductDistance_continuous _ _).measurable _)).ennreal_ofReal).mul
    (hf.comp (microscopicMeasureEquiv.measurable.comp
      ((hu.comp measurable_fst).prodMk (hv.comp measurable_snd))))
  rw [←lintegral_indicator measurableSet_ball,←lintegral_indicator hS,←hmp.lintegral_comp (hF.indicator hS)]
  apply lintegral_congr
  intro y
  have E:P (split y)=‖c-y‖:=hD c y
  have H:split y∈S↔y∈ball c r:=by
    change P (split y)<r↔_
    rw [E,mem_ball,dist_eq_norm,norm_sub_rev]
  by_cases hy:y∈ball c r
  · rw [indicator_of_mem hy,indicator_of_mem (H.2 hy)]
    unfold F
    rw [E]
  · rw [indicator_of_notMem hy,indicator_of_notMem (fun h=>hy (H.1 h))]

end TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson
