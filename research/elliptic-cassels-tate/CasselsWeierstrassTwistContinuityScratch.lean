import CasselsWeierstrassDivisorActionsScratch
import TruthMines.Core.NumberTheory.EllipticArithmetic.Selmer.Finite

set_option autoImplicit false
noncomputable section

namespace CasselsWeierstrassTwistContinuityScratch

open WeierstrassCurve Affine Polynomial Filter
open TruthMines.Core.NumberTheory.Arith TruthMines.Core.NumberTheory.Transcendence
open CasselsWeierstrassTranslationScratch CasselsWeierstrassFunctionFieldMapScratch
open CasselsWeierstrassTwistScratch CasselsWeierstrassDivisorActionsScratch
open CasselsDegreeZeroOmitPointScratch
open scoped Classical Topology Polynomial.Bivariate

variable {K F : Type} [Field K] [Field F] [IsAlgClosed F] [Algebra K F]
variable [hAlg : Algebra.IsAlgebraic K F]
variable (W : WeierstrassCurve.Affine K) [W.IsElliptic]
local notation "V" => W.baseChange F
local notation "A" => Affine.CoordinateRing V
local notation "L" => Affine.FunctionField V
local notation "E" => Affine.Point V
local notation "D₀" => AddMonoidHom.ker (degree E)
local notation "G" => Gal(F/K)

local instance : (W.baseChange F).IsElliptic :=
  inferInstanceAs (W.map (algebraMap K F)).IsElliptic

include hAlg in
private theorem polynomialCoeff_eventually_eq (p : F[X]) (g : G) :
    ∀ᶠ h in 𝓝 g, p.map h.toRingHom = p.map g.toRingHom := by
  have H : ∀ᶠ h in 𝓝 g, ∀ i ∈ p.support, h (p.coeff i) = g (p.coeff i) :=
    (Filter.eventually_all_finset p.support).2
      (fun i _ => eventually_krull_apply_eq (Algebra.IsAlgebraic.isAlgebraic (p.coeff i)) g)
  apply H.mono
  intro h hh
  ext i
  rw [Polynomial.coeff_map,Polynomial.coeff_map]
  by_cases hi : i ∈ p.support
  · exact hh i hi
  · rw [notMem_support_iff.mp hi,map_zero,map_zero]

include hAlg in
private theorem coordinateCoeff_eventually_eq (z : A) (g : G) :
    ∀ᶠ h in 𝓝 g, coordinateMap W h.toAlgHom z = coordinateMap W g.toAlgHom z := by
  obtain ⟨p,q,rfl⟩ := CoordinateRing.exists_smul_basis_eq z
  filter_upwards [polynomialCoeff_eventually_eq p g,polynomialCoeff_eventually_eq q g] with h hp hq
  simp only [map_add, coordinateMap_smul, map_one]
  change p.map h.toRingHom • (1 : A) +
      q.map h.toRingHom • coordinateMap W h.toAlgHom (AdjoinRoot.root (V).polynomial) =
    p.map g.toRingHom • (1 : A) +
      q.map g.toRingHom • coordinateMap W g.toAlgHom (AdjoinRoot.root (V).polynomial)
  rw [hp,hq,coordinateMap_Y,coordinateMap_Y]

/-- The actual scalar action has open stabilizers on rational
functions, since a fraction in the two-coordinate basis has
only finitely many coefficients. -/
theorem functionCoeff_locallyConstant (f : L) :
    IsLocallyConstant (fun g : G => functionFieldMap W g.toAlgHom f) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro g
  obtain ⟨a,b,_,h⟩ := IsFractionRing.div_surjective A f
  rw [← h]
  filter_upwards [coordinateCoeff_eventually_eq W a g, coordinateCoeff_eventually_eq W b g]
    with g' ha hb
  simp only [map_div₀,functionFieldMap_coord,ha,hb]

/-- Local constancy of the geometric point action for the native
absolute Galois group, with no restriction on a point's coordinates. -/
theorem pointCoeff_locallyConstant (P : E) :
    IsLocallyConstant (fun g : G => pointCoeff W g P) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro g
  cases P with
  | zero => exact Eventually.of_forall (fun h => (map_zero (pointCoeff W h)).trans
      (map_zero (pointCoeff W g)).symm)
  | some x y h =>
    filter_upwards [eventually_krull_apply_eq (Algebra.IsAlgebraic.isAlgebraic x) g,
      eventually_krull_apply_eq (Algebra.IsAlgebraic.isAlgebraic y) g] with g' hx hy
    change Point.map (W' := W) g'.toAlgHom (Point.some x y h) =
      Point.map (W' := W) g.toAlgHom (Point.some x y h)
    rw [Point.map_some,Point.map_some,Point.some.injEq]
    exact ⟨hx,hy⟩

theorem twistPoint_locallyConstant (a : PointCocycle (F := F) W) (ha : IsLocallyConstant a.toFun)
    (P : E) : IsLocallyConstant (fun g : G => twistPointPerm W a g P) := by
  rw [IsLocallyConstant.iff_eventually_eq] at ha ⊢
  intro g
  have hp := pointCoeff_locallyConstant W P
  rw [IsLocallyConstant.iff_eventually_eq] at hp
  filter_upwards [ha g,hp g] with h hh hp'
  rw [twistPointPerm_apply,twistPointPerm_apply,hh,hp']

theorem twistFunction_locallyConstant (a : PointCocycle (F := F) W) (ha : IsLocallyConstant a.toFun)
    (f : L) : IsLocallyConstant (fun g : G => twistFunctionHom W a g f) := by
  rw [IsLocallyConstant.iff_eventually_eq] at ha ⊢
  intro g
  have hf := functionCoeff_locallyConstant W f
  rw [IsLocallyConstant.iff_eventually_eq] at hf
  filter_upwards [ha g,hf g] with h hh hf'
  change translationHom V (-a.toFun h) (functionFieldMap W h.toAlgHom f) =
    translationHom V (-a.toFun g) (functionFieldMap W g.toAlgHom f)
  rw [hh,hf']

theorem twistUnit_locallyConstant (a : PointCocycle (F := F) W) (ha : IsLocallyConstant a.toFun)
    (f : Lˣ) : IsLocallyConstant (fun g : G => Units.map (twistFunctionHom W a g).toMonoidHom f) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro g
  have hf := twistFunction_locallyConstant W a ha (f : L)
  rw [IsLocallyConstant.iff_eventually_eq] at hf
  exact (hf g).mono (fun _ he => Units.ext he)

theorem twistDivisor_locallyConstant (a : PointCocycle (F := F) W) (ha : IsLocallyConstant a.toFun)
    (D : D₀) : IsLocallyConstant (fun g : G => pushDegreeZero (twistPointPerm W a g) D) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro g
  have hD : ∀ᶠ h in 𝓝 g, ∀ P ∈ D.val.support, twistPointPerm W a h P = twistPointPerm W a g P :=
    (Filter.eventually_all_finset D.val.support).2
      (fun P _ => by
        have hP := twistPoint_locallyConstant W a ha P
        rw [IsLocallyConstant.iff_eventually_eq] at hP
        exact hP g)
  apply hD.mono
  intro h hh
  apply Subtype.ext
  change Finsupp.domCongr (twistPointPerm W a h) D.val =
    Finsupp.domCongr (twistPointPerm W a g) D.val
  rw [Finsupp.domCongr_apply,Finsupp.domCongr_apply,Finsupp.equivMapDomain_eq_mapDomain,
    Finsupp.equivMapDomain_eq_mapDomain]
  change (∑ P ∈ D.val.support, Finsupp.single (twistPointPerm W a h P) (D.val P)) =
    ∑ P ∈ D.val.support, Finsupp.single (twistPointPerm W a g P) (D.val P)
  exact Finset.sum_congr rfl fun P hP => by rw [hh P hP]

#print axioms twistUnit_locallyConstant
#print axioms twistDivisor_locallyConstant

end CasselsWeierstrassTwistContinuityScratch
