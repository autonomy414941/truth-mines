module

public import TruthMines.Results.VacuumBlackLensNonexistence.Reduction.OrbitManifold.BochnerSliceBase
public import TruthMines.Results.VacuumBlackLensNonexistence.OrbitSpace.TimelikeSpan
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Actual axial positivity and regular Killing independence

Proposition 3 and Theorem B, steps 1 and 2, of the interior-hypothesis
removal argument. The native slice marking supplies positive axial
directions; the stationary flow transports them isometrically to the
exterior. No regular-orbit Gram assumption is used.
-/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace TruthMines.Results.VacuumBlackLensNonexistence.Reduction.OrbitManifold

open Bundle Set
open scoped Classical Manifold ContDiff Matrix
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumBlackLensNonexistence
open TruthMines.Results.VacuumBlackLensNonexistence.Reduction

noncomputable section

/-- Every actual nonzero axial combination in the exterior is
spacelike, independently of the sign of the stationary norm. -/
theorem axial_tangent_spacelike_in_exterior (S : SmoothVacuumBlackHoleExterior)
    {p : S.M} (hp : p ∈ S.exterior) (a b : ℝ)
    (hne : a • S.Φ₁ p+b • S.Φ₂ p ≠ 0) :
    0 < S.g.form p (a • S.Φ₁ p+b • S.Φ₂ p) (a • S.Φ₁ p+b • S.Φ₂ p) := by
  obtain ⟨⟨s,q⟩, hq⟩:=sliceFlow_surj_exterior S hp
  rw [←hq] at hne ⊢
  let v : TangentSpace 𝓘(ℝ, Coord4) q := a • ΦSlice₁ S q+b • ΦSlice₂ S q
  let L:=mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord5) S.sliceMarking.map q
  let P:=mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (S.stationFlow s) (S.sliceMarking.map q)
  have hL:L v=a • S.Φ₁ (S.sliceMarking.map q)+b • S.Φ₂ (S.sliceMarking.map q):=by
    dsimp [L,v]
    rw [map_add,map_smul,map_smul,mfderiv_sliceMarking_ΦSlice₁,mfderiv_sliceMarking_ΦSlice₂]
  have hP:P (L v)=a • S.Φ₁ (sliceFlow S (s,q))+b • S.Φ₂ (sliceFlow S (s,q)):=by
    rw [hL]
    dsimp [P,sliceFlow]
    rw [map_add,map_smul,map_smul,mfderiv_stationFlow_Φ₁,mfderiv_stationFlow_Φ₂]
  have hv:v≠0:=fun h=>hne (by rw [←hP,h,map_zero,map_zero])
  rw [←hP]
  exact (S.station_isom s (S.sliceMarking.map q) (L v) (L v)).trans_gt
    (S.sliceMarking.spacelike q v hv)

/-- The axial positivity part of the old regular-orbit Gram field
follows directly from the remaining geometric hypotheses. -/
theorem regular_axial_gram_pos (S : SmoothVacuumBlackHoleExterior)
    {p : S.M} (hp : p ∈ regularExterior S) (c : Fin 2 → ℝ) (hc : c ≠ 0) :
    0 < S.g.form p (c 0 • S.Φ₁ p+c 1 • S.Φ₂ p) (c 0 • S.Φ₁ p+c 1 • S.Φ₂ p) :=
  axial_tangent_spacelike_in_exterior S hp.1 _ _ (fun h=>hc (hp.2 c h))

/-- The stationary generator is transverse to the two axial
generators at every regular exterior point. -/
theorem regular_killing_combination_zero (S : SmoothVacuumBlackHoleExterior)
    {p : S.M} (hp : p ∈ regularExterior S) (c : Fin 3 → ℝ)
    (hc : c 0 • S.T p+c 1 • S.Φ₁ p+c 2 • S.Φ₂ p=0) :
    c=0 := by
  obtain ⟨⟨s,q⟩,hq⟩:=sliceFlow_surj_exterior S hp.1
  rw [←hq] at hp hc
  let m:=S.sliceMarking.map q
  let n:=S.sliceMarking.normal q
  let L:=mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord5) S.sliceMarking.map q
  let P:=mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (S.stationFlow s) m
  have hP:Function.Injective P:=
    (S.g.toPseudoRiemannianMetric.mfderiv_isInvertible_of_metric_isometry
      S.g.toPseudoRiemannianMetric (S.stationFlow s) rfl
      (fun q u v=>(S.station_isom s q u v).symm) m).injective
  have hcomb:c 0 • S.T m+c 1 • S.Φ₁ m+c 2 • S.Φ₂ m=0:=by
    apply hP
    dsimp [P,m]
    rw [map_add,map_add,map_smul,map_smul,map_smul,map_zero,
      mfderiv_stationFlow_T,mfderiv_stationFlow_Φ₁,mfderiv_stationFlow_Φ₂]
    exact hc
  have h1:S.g.form m n (S.Φ₁ m)=0:=by
    dsimp [m,n]
    rw [←mfderiv_sliceMarking_ΦSlice₁ S q]
    exact S.sliceMarking.orth q _
  have h2:S.g.form m n (S.Φ₂ m)=0:=by
    dsimp [m,n]
    rw [←mfderiv_sliceMarking_ΦSlice₂ S q]
    exact S.sliceMarking.orth q _
  have ht:S.g.form m n (S.T m)≠0:=S.slice_T_transverse q
  have htest:=congrArg (S.g.form m n) hcomb
  rw [map_add,map_add,map_smul,map_smul,map_smul,map_zero,h1,h2,smul_zero,smul_zero,add_zero,add_zero] at htest
  have hc0:c 0=0:= (mul_eq_zero.mp htest).resolve_right ht
  have hrem:c 1 • S.Φ₁ (sliceFlow S (s,q))+c 2 • S.Φ₂ (sliceFlow S (s,q))=0:=by
    simpa [hc0] using hc
  have hc12:(![c 1,c 2] : Fin 2 → ℝ)=0:=hp.2 _ (by simpa using hrem)
  funext i
  fin_cases i
  · exact hc0
  · exact congrFun hc12 0
  · exact congrFun hc12 1

/-- Linear independence of the three true Killing directions. -/
theorem regular_killing_linearIndependent (S : SmoothVacuumBlackHoleExterior)
    {p : S.M} (hp : p ∈ regularExterior S) :
    LinearIndependent ℝ (![S.T p,S.Φ₁ p,S.Φ₂ p] : Fin 3→TangentSpace 𝓘(ℝ, Coord5) p) := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc
  have h:=regular_killing_combination_zero S hp c (by simpa [Fin.sum_univ_three,add_assoc] using hc)
  intro i
  exact congrFun h i

/-- The determinant of the true axial block is strictly positive,
even at a point where the full Killing Gram may be degenerate. -/
theorem regular_axial_block_det_pos (S : SmoothVacuumBlackHoleExterior)
    {p : S.M} (hp : p ∈ regularExterior S) :
    0 < (OrbitSpace.axialBlock (S.killingGram p)).det := by
  let G:=S.killingGram p
  have hsym:G.IsSymm:=by
    ext i j
    exact S.g.symmetric p _ _
  have haxsym:(OrbitSpace.axialBlock G).IsSymm:=by
    ext i j
    exact congrFun (congrFun hsym i.succ) j.succ
  have haxquad (c : Fin 2→ℝ):
      c ⬝ᵥ OrbitSpace.axialBlock G *ᵥ c=
        S.g.form p (c 0 • S.Φ₁ p+c 1 • S.Φ₂ p) (c 0 • S.Φ₁ p+c 1 • S.Φ₂ p):=by
    simp [G,OrbitSpace.axialBlock,SmoothVacuumBlackHoleExterior.killingGram,Matrix.mulVec,
      dotProduct,Fin.sum_univ_two,map_add,map_smul]
    ring
  have hLI:LinearIndependent ℝ (![S.Φ₁ p,S.Φ₂ p] : Fin 2→TangentSpace 𝓘(ℝ,Coord5) p):=by
    apply Fintype.linearIndependent_iff.mpr
    intro c hc i
    exact congrFun (hp.2 c (by simpa [Fin.sum_univ_two] using hc)) i
  exact (OrbitSpace.axial_gram_posSemidef_and_det_pos (S.Φ₁ p) (S.Φ₂ p)
    (OrbitSpace.axialBlock G) haxsym
    (fun c hc=>by rw [haxquad];exact axial_tangent_spacelike_in_exterior S hp.1 _ _ hc)
    (fun c hc=>by rw [haxquad,hc,map_zero];simp)).2 hLI

end

end TruthMines.Results.VacuumBlackLensNonexistence.Reduction.OrbitManifold
