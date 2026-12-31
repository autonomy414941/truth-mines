module
public import TruthMines.Core.AlgebraicGeometry.Hodge.ComplexTori.DolbeaultSymbols
public import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic.Ring

/-!
# Constant two-form multiplication on smooth torus de Rham cohomology

The ordinary exterior multiplication by a constant covector is a smooth operator on
the quotient. Its sign in the exterior derivative formula is minus, so multiplication
by a constant two-form commutes with the differential. This induces a map on the
existing closed-modulo-exact cohomology, not just on a complex of invariant forms.
-/

@[expose] public section

namespace TruthMines.Core.AlgebraicGeometry.Hodge

namespace TorusLefschetzWedge

open TruthMines.Core.AlgebraicGeometry.Hodge TruthMines.Core.AlgebraicGeometry.Hodge.TorusHodge
open TruthMines.Core.AlgebraicGeometry.Hodge.TorusDolbeaultSymbols
open ContinuousAlternatingMap
open scoped ContDiff

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ}

private theorem leftWedge_add_form (ξ : E →L[ℝ] ℂ) (a b : Alt k E) :
    leftWedge ξ (a+b) = leftWedge ξ a + leftWedge ξ b := by
  simp only [← leftWedgeCLM_apply, map_add]

/-- The ordinary two-form shuffle formula for wedging with a decomposable pair. -/
theorem leftWedge_pair_shuffle (ξ η : E →L[ℝ] ℂ) (a : Alt k E) (v : Fin (k+2) → E) :
    leftWedge ξ (leftWedge η a) v =
      ∑ i : Fin (k+1), ∑ j ≥ i, (-1 : ℤ) ^ (i+j : ℕ) •
        ((ξ (v i.castSucc) * η (v j.succ) - ξ (v j.succ) * η (v i.castSucc)) *
          a (j.removeNth (i.castSucc.removeNth v))) := by
  have hl {d : ℕ} (ζ : E →L[ℝ] ℂ) (b : Alt d E) :
      (leftWedge ζ b).toAlternatingMap =
        AlternatingMap.alternatizeUncurryFin (ζ.toLinearMap.smulRight b.toAlternatingMap) := by
    ext u
    simp only [coe_toAlternatingMap, leftWedge_apply, AlternatingMap.alternatizeUncurryFin_apply,
      LinearMap.smulRight_apply, ContinuousLinearMap.coe_coe, _root_.smul_apply, smul_eq_mul]
  let G : E →ₗ[ℝ] E →ₗ[ℝ] E [⋀^Fin k]→ₗ[ℝ] ℂ :=
    ξ.toLinearMap.smulRight (η.toLinearMap.smulRight a.toAlternatingMap)
  have h : (AlternatingMap.alternatizeUncurryFinLM (n := k)).comp G =
      ξ.toLinearMap.smulRight (leftWedge η a).toAlternatingMap := by
    apply LinearMap.ext
    intro x
    simp only [G, LinearMap.comp_apply, LinearMap.smulRight_apply,
      AlternatingMap.alternatizeUncurryFinLM_apply, AlternatingMap.alternatizeUncurryFin_smul, hl]
  change (leftWedge ξ (leftWedge η a)).toAlternatingMap v = _
  rw [hl, ← h, AlternatingMap.alternatizeUncurryFin_alternatizeUncurryFinLM_comp_apply]
  simp only [G, LinearMap.smulRight_apply, LinearMap.smul_apply, _root_.smul_apply,
    ContinuousLinearMap.coe_coe, coe_toAlternatingMap, smul_eq_mul, sub_mul, mul_assoc]

public theorem leftWedge_flip (ξ η : E →L[ℝ] ℂ) (a : Alt k E) :
    leftWedge ξ (leftWedge η a) = -leftWedge η (leftWedge ξ a) := by
  ext v
  rw [leftWedge_pair_shuffle, ContinuousAlternatingMap.neg_apply, leftWedge_pair_shuffle,
    ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [← smul_neg]
  congr 1
  ring

public theorem leftWedge_self (ξ : E →L[ℝ] ℂ) (a : Alt k E) :
    leftWedge ξ (leftWedge ξ a) = 0 := by
  ext v
  have h := ContinuousAlternatingMap.ext_iff.1 (leftWedge_flip ξ ξ a) v
  rw [ContinuousAlternatingMap.neg_apply] at h
  change leftWedge ξ (leftWedge ξ a) v = 0
  linear_combination h / 2

variable [FiniteDimensional ℝ E]

/-- A real basis coordinate, regarded as a complex-valued real covector. -/
def coordinate {ι : Type*} (b : Module.Basis ι ℝ E) (i : ι) : E →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (LinearMap.toContinuousLinearMap (b.coord i))

theorem coordinate_apply {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ E) (i : ι) (v : E) :
    coordinate b i v = (b.equivFun v i : ℝ) := by
  simp only [coordinate, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
    LinearMap.coe_toContinuousLinearMap', Module.Basis.equivFun_apply, Module.Basis.coord_apply]

theorem mat_expansion {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ E)
    (A : E →L[ℝ] Alt k E) :
    A = ∑ i, (coordinate b i).smulRight (A (b i)) := by
  classical
  apply ContinuousLinearMap.ext
  intro x
  have hcast (c : ℝ) (v : Alt k E) : (c : ℂ) • v = c • v := by
    change (algebraMap ℝ ℂ c) • v = c • v
    exact algebraMap_smul ℂ c v
  simp only [_root_.sum_apply, ContinuousLinearMap.smulRight_apply, coordinate_apply,
    hcast, ← _root_.map_smul A]
  rw [← _root_.map_sum, Module.Basis.sum_equivFun]

private theorem extDeriv_in_real_basis {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ E)
    (f : E → Alt k E) (x : E) :
    extDeriv f x = ∑ i, leftWedge (coordinate b i) (fderiv ℝ f x (b i)) := by
  classical
  change alternatizeUncurryFinCLM (n := k) ℝ E ℂ (fderiv ℝ f x) = _
  calc
    _ = alternatizeUncurryFinCLM (n := k) ℝ E ℂ
        (∑ i, (coordinate b i).smulRight (fderiv ℝ f x (b i))) :=
      congrArg (alternatizeUncurryFinCLM (n := k) ℝ E ℂ) (mat_expansion b (fderiv ℝ f x))
    _ = _ := by rw [_root_.map_sum]; rfl

theorem extDeriv_fixed_wedge_one (ξ : E →L[ℝ] ℂ) (f : E → Alt k E)
    (hf : Differentiable ℝ f) (x : E) :
    extDeriv (fun y => leftWedge ξ (f y)) x = -leftWedge ξ (extDeriv f x) := by
  classical
  let A : Alt k E →L[ℝ] Alt (k+1) E := (leftWedgeCLM ξ).restrictScalars ℝ
  let b := Module.finBasis ℝ E
  have hfun : (⇑A ∘ f) = fun y => leftWedge ξ (f y) := by
    funext y
    simp only [Function.comp_apply, A, ContinuousLinearMap.coe_restrictScalars', leftWedgeCLM_apply]
  have hd : HasFDerivAt (fun y => leftWedge ξ (f y)) (A.comp (fderiv ℝ f x)) x := by
    rw [← hfun]
    exact A.hasFDerivAt.comp x (hf x).hasFDerivAt
  simp only [extDeriv_in_real_basis b, hd.fderiv, ContinuousLinearMap.comp_apply,
    A, ContinuousLinearMap.coe_restrictScalars', leftWedgeCLM_apply]
  have hu (i : Fin (Module.finrank ℝ E)) (u : Alt k E) :
      leftWedge (coordinate b i) (leftWedge ξ u) =
        -leftWedge ξ (leftWedge (coordinate b i) u) := leftWedge_flip _ _ _
  simp_rw [hu]
  rw [Finset.sum_neg_distrib]
  congr 1
  simpa only [leftWedgeCLM_apply] using
    (_root_.map_sum (leftWedgeCLM (k := k+1) ξ)
      (fun i => leftWedge (coordinate b i) (fderiv ℝ f x (b i))) Finset.univ).symm

variable (L : Submodule ℤ E) [DiscreteTopology L]

def wedgeOneRaw (ξ : E →L[ℝ] ℂ) (a : TorusSmoothForm L k) :
    TorusSmoothForm L (k+1) :=
  let A : Alt k E →L[ℝ] Alt (k+1) E := (leftWedgeCLM ξ).restrictScalars ℝ
  TorusSmoothForm.ofPeriodic (A ∘ a.lift) (A.contDiff.comp a.lift_contDiff)
    (fun v hv x => congrArg A (a.period v hv x))

omit [FiniteDimensional ℝ E] in
private theorem lift_wedgeOneRaw (ξ : E →L[ℝ] ℂ) (a : TorusSmoothForm L k) :
    (wedgeOneRaw L ξ a).lift = fun x => leftWedge ξ (a.lift x) := by
  unfold wedgeOneRaw
  rw [TorusSmoothForm.lift_ofPeriodic]
  funext x
  simp only [Function.comp_apply, ContinuousLinearMap.coe_restrictScalars', leftWedgeCLM_apply]

def wedgeOneForm (ξ : E →L[ℝ] ℂ) : TorusSmoothForm L k →ₗ[ℂ] TorusSmoothForm L (k+1) where
  toFun := wedgeOneRaw L ξ
  map_add' a b := by
    apply TorusSmoothForm.ext_of_lift
    simp only [TorusSmoothForm.lift_add, lift_wedgeOneRaw]
    funext x
    exact leftWedge_add_form ξ _ _
  map_smul' z a := by
    apply TorusSmoothForm.ext_of_lift
    simp only [TorusSmoothForm.lift_smul, lift_wedgeOneRaw, RingHom.id_apply]
    funext x
    simp only [Pi.smul_apply, ← leftWedgeCLM_apply, map_smul]

omit [FiniteDimensional ℝ E] in
theorem lift_wedgeOneForm (ξ : E →L[ℝ] ℂ) (a : TorusSmoothForm L k) :
    (wedgeOneForm L ξ a).lift = fun x => leftWedge ξ (a.lift x) :=
  lift_wedgeOneRaw L ξ a

theorem d_wedgeOneForm (ξ : E →L[ℝ] ℂ) (a : TorusSmoothForm L k) :
    TorusSmoothForm.exteriorD L (k+1) (wedgeOneForm L ξ a) =
      (-1 : ℂ) • wedgeOneForm L ξ (TorusSmoothForm.exteriorD L k a) := by
  apply TorusSmoothForm.ext_of_lift
  funext x
  simp only [TorusSmoothForm.lift_exteriorD, TorusSmoothForm.lift_smul,
    lift_wedgeOneForm, Pi.smul_apply]
  rw [extDeriv_fixed_wedge_one ξ a.lift (a.lift_contDiff.differentiable (by simp)) x]
  ext v
  simp only [ContinuousAlternatingMap.neg_apply, ContinuousAlternatingMap.smul_apply,
    smul_eq_mul, neg_mul, one_mul]

/-- Left wedge multiplication by a constant decomposable two-form on smooth forms. -/
def wedgePairForms (ξ η : E →L[ℝ] ℂ) :
    TorusSmoothForm L k →ₗ[ℂ] TorusSmoothForm L (k+2) :=
  (wedgeOneForm L ξ).comp (wedgeOneForm L η)

/-- Multiplying by a constant two-form commutes with exterior differentiation. -/
theorem d_wedgePairForms (ξ η : E →L[ℝ] ℂ) (a : TorusSmoothForm L k) :
    TorusSmoothForm.exteriorD L (k+2) (wedgePairForms L ξ η a) =
      wedgePairForms L ξ η (TorusSmoothForm.exteriorD L k a) := by
  change TorusSmoothForm.exteriorD L (k+2) (wedgeOneForm L ξ (wedgeOneForm L η a)) =
    wedgeOneForm L ξ (wedgeOneForm L η (TorusSmoothForm.exteriorD L k a))
  rw [d_wedgeOneForm, d_wedgeOneForm, _root_.map_smul, smul_smul]
  simp only [neg_mul_neg, one_mul, one_smul]

end
end TorusLefschetzWedge

namespace TorusLefschetzWedge

open TruthMines.Core.AlgebraicGeometry.Hodge TruthMines.Core.AlgebraicGeometry.Hodge.TorusHodge
open TruthMines.Core.AlgebraicGeometry.Hodge.TorusDolbeaultSymbols

noncomputable section

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable [Fintype ι]
variable (L : Submodule ℤ E) [DiscreteTopology L]
variable (ξ η : ι → E →L[ℝ] ℂ)

def wedgePairs (k : ℕ) :
    TorusSmoothForm L k →ₗ[ℂ] TorusSmoothForm L (k+2) :=
  ∑ i, wedgePairForms L (ξ i) (η i)

def wedgePairsCovector (k : ℕ) : Alt k E →ₗ[ℂ] Alt (k+2) E :=
  ∑ i, (leftWedgeCLM (ξ i)).toLinearMap.comp (leftWedgeCLM (η i)).toLinearMap

theorem d_wedgePairs (k : ℕ) (a : TorusSmoothForm L k) :
    TorusSmoothForm.exteriorD L (k+2) (wedgePairs L ξ η k a) =
      wedgePairs L ξ η (k+1) (TorusSmoothForm.exteriorD L k a) := by
  simp only [wedgePairs, LinearMap.sum_apply, map_sum, d_wedgePairForms]

def closedWedgePairs (k : ℕ) :
    torusClosedForms L k →ₗ[ℂ] torusClosedForms L (k+2) :=
  ((wedgePairs L ξ η k).comp (torusClosedForms L k).subtype).codRestrict _
    (fun a => by
      have ha : TorusSmoothForm.exteriorD L k a.val = 0 := a.property
      change TorusSmoothForm.exteriorD L (k+2) (wedgePairs L ξ η k a.val) = 0
      rw [d_wedgePairs, ha, map_zero])

theorem exact_wedgePairs (k : ℕ) :
    torusExactForms L k ≤ (torusExactForms L (k+2)).comap (closedWedgePairs L ξ η k) := by
  intro a ha
  change closedWedgePairs L ξ η k a ∈ torusExactForms L (k+2)
  cases k with
  | zero =>
    rw [torusExactForms_zero] at ha
    obtain rfl := (Submodule.mem_bot ℂ).1 ha
    rw [map_zero]
    exact (torusExactForms L 2).zero_mem
  | succ k =>
    obtain ⟨c, hc⟩ := (mem_torusExactForms_succ_iff L a).1 ha
    refine (mem_torusExactForms_succ_iff L _).2 ⟨wedgePairs L ξ η k c, ?_⟩
    rw [d_wedgePairs, hc]
    rfl

/-- The induced de Rham map for multiplication by a finite sum of decomposable constant two-forms. -/
def cohomWedgePairs (k : ℕ) :
    TorusDeRhamCohomology L k →ₗ[ℂ] TorusDeRhamCohomology L (k+2) :=
  (torusExactForms L k).mapQ (torusExactForms L (k+2)) (closedWedgePairs L ξ η k)
    (exact_wedgePairs L ξ η k)

omit [FiniteDimensional ℝ E] in
theorem wedgeOne_constant (k : ℕ) (ζ : E →L[ℝ] ℂ) (c : Alt k E) :
    wedgeOneForm L ζ (TorusSmoothForm.constant L k c) =
      TorusSmoothForm.constant L (k+1) (leftWedge ζ c) := by
  apply TorusSmoothForm.ext_of_lift
  rw [lift_wedgeOneForm, TorusSmoothForm.lift_constant, TorusSmoothForm.lift_constant]

omit [FiniteDimensional ℝ E] in
theorem wedgePairs_constant (k : ℕ) (c : Alt k E) :
    wedgePairs L ξ η k (TorusSmoothForm.constant L k c) =
      TorusSmoothForm.constant L (k+2) (wedgePairsCovector ξ η k c) := by
  simp only [wedgePairs, wedgePairsCovector, LinearMap.sum_apply, map_sum, wedgePairForms,
    LinearMap.comp_apply, wedgeOne_constant, ContinuousLinearMap.coe_coe, leftWedgeCLM_apply]

/-- The cohomology operator agrees with exterior multiplication on invariant representatives. -/
theorem cohomWedgePairs_constant (k : ℕ) (c : Alt k E) :
    cohomWedgePairs L ξ η k (torusDeRhamClass L k c) =
      torusDeRhamClass L (k+2) (wedgePairsCovector ξ η k c) := by
  rw [torusDeRhamClass_eq_mkQ_constant, torusDeRhamClass_eq_mkQ_constant]
  rw [cohomWedgePairs, Submodule.mkQ_apply, Submodule.mapQ_apply]
  congr 1
  apply Subtype.ext
  exact wedgePairs_constant L ξ η k c

end
end TorusLefschetzWedge

end TruthMines.Core.AlgebraicGeometry.Hodge
