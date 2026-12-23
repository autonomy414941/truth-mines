import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.OSWNativeSpatialBridgeProbe
import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.OSWIntrinsicSpatialRealTimeProbe
import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.OSWActualWickRigidCovarianceProbe
import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.OSWFiniteBoostProbe
import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.OSWProperLorentzGenerationProbe
import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.OSWActualGradedEnergyProbe

import TruthMines.Core.OperatorTheory.OsterwalderSchrader.SchwingerTestFunctions
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Analysis.Distribution.Support
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.DirectSum.Algebra
import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv
import Mathlib.Analysis.Normed.Module.FiniteDimension
import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Completion
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.Tactic.NoncommRing
import Mathlib.Analysis.Distribution.TemperedDistribution
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Integral.Prod

open scoped BigOperators InnerProductSpace
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger

noncomputable section




noncomputable section

open TruthMines.Core.OperatorTheory.OsterwalderSchrader
open scoped InnerProductSpace

namespace WightmanInvariantDomainProbe

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]

structure PositiveFunctional (A : Type*) [Ring A] [StarRing A] [Algebra ℂ A]
    [StarModule ℂ A] where
  value : A →ₗ[ℂ] ℂ
  hermit : ∀ a, value (star a) = star (value a)
  positive : ∀ a, 0 ≤ (value (star a * a)).re
  normalized : value 1 = 1

namespace PositiveFunctional

variable (ω : PositiveFunctional A)

@[instance_reducible] noncomputable def form : PreInnerProductSpace.Core ℂ A where
  inner a b := ω.value (star a * b)
  conj_inner_symm a b := by
    change star (ω.value (star b * a)) = _
    rw [← ω.hermit, star_mul, star_star]
  re_inner_nonneg := ω.positive
  add_left a b c := by rw [star_add, add_mul, map_add]
  smul_left a b c := by
    change ω.value (star (c • a) * b) = star c * _
    rw [star_smul, smul_mul_assoc, map_smul, smul_eq_mul]

abbrev Hilbert := FormDomain.PhysicalHilbert ω.form
abbrev Q : A →ₗ[ℂ] ω.Hilbert := FormDomain.quantize ω.form
abbrev Dom := LinearMap.range ω.Q
abbrev q : A →ₗ[ℂ] ω.Dom := ω.Q.rangeRestrict

@[simp] theorem inner_Q (a b : A) :
    inner ℂ (ω.Q a) (ω.Q b) = ω.value (star a * b) :=
  FormDomain.inner_quantize ω.form _ _

theorem q_surjective : Function.Surjective ω.q := by
  rintro ⟨y, ⟨x,rfl⟩⟩
  exact ⟨x,rfl⟩

theorem radical_mul_left (a b : A) (hb : ω.Q b = 0) : ω.Q (a*b) = 0 := by
  apply (inner_self_eq_zero (𝕜 := ℂ)).1
  calc
    inner ℂ (ω.Q (a*b)) (ω.Q (a*b)) =
      inner ℂ (ω.Q b) (ω.Q (star a * (a*b))) := by
        simp only [inner_Q, star_mul, mul_assoc]
    _ = 0 := by rw [hb, inner_zero_left]

def leftMul (a : A) : A →ₗ[ℂ] A where
  toFun b := a*b
  map_add' _ _ := mul_add _ _ _
  map_smul' _ _ := mul_smul_comm _ _ _

private theorem mul_preserves_ker (a : A) :
    LinearMap.ker ω.q ≤ LinearMap.ker (ω.q.comp (leftMul a)) := by
  intro b hb
  have hb' : ω.Q b = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp hb)
  apply LinearMap.mem_ker.mpr
  apply Subtype.ext
  exact radical_mul_left ω a b hb'

/-- Left multiplication on the dense invariant core. It need not be bounded. -/
def fieldAct (a : A) : ω.Dom →ₗ[ℂ] ω.Dom :=
  ω.q.liftOfSurjective (q_surjective ω)
    ⟨ω.q.comp (leftMul a), mul_preserves_ker ω a⟩

@[simp] theorem fieldAct_q (a b : A) :
    fieldAct ω a (ω.q b) = ω.q (a*b) :=
  LinearMap.equivOfSurjective_apply (q_surjective ω) (mul_preserves_ker ω a)

def fieldRepresentation : A →ₐ[ℂ] Module.End ℂ ω.Dom where
  toFun := fieldAct ω
  map_one' := by
    ext b
    obtain ⟨b,rfl⟩ := q_surjective ω b
    simp
  map_mul' a b := by
    ext c
    obtain ⟨c,rfl⟩ := q_surjective ω c
    simp [Module.End.mul_apply, mul_assoc]
  map_zero' := by
    ext b
    obtain ⟨b,rfl⟩ := q_surjective ω b
    simp
  map_add' a b := by
    ext c
    obtain ⟨c,rfl⟩ := q_surjective ω c
    simp [add_mul]
  commutes' c := by
    ext b
    obtain ⟨b,rfl⟩ := q_surjective ω b
    simp [Algebra.algebraMap_eq_smul_one]

theorem fieldAct_adjoint_identity (a : A) (x y : ω.Dom) :
    inner ℂ ((fieldAct ω a x : ω.Dom) : ω.Hilbert) (y : ω.Hilbert) =
      inner ℂ (x : ω.Hilbert) ((fieldAct ω (star a) y : ω.Dom) : ω.Hilbert) := by
  obtain ⟨x,rfl⟩ := q_surjective ω x
  obtain ⟨y,rfl⟩ := q_surjective ω y
  simp only [fieldAct_q]
  change inner ℂ (ω.Q (a*x)) (ω.Q y) = inner ℂ (ω.Q x) (ω.Q (star a*y))
  rw [inner_Q, inner_Q, star_mul, mul_assoc]

def vacuum : ω.Dom := ω.q 1

theorem vacuum_norm : ‖(vacuum ω : ω.Hilbert)‖ = 1 := by
  have hE : inner ℂ (ω.Q 1) (ω.Q 1) = 1 := by
    rw [inner_Q, star_one, one_mul, ω.normalized]
  change ‖ω.Q 1‖ = 1
  have hR : RCLike.re (inner ℂ (ω.Q 1) (ω.Q 1)) = RCLike.re (1 : ℂ) :=
    congrArg (RCLike.re (K := ℂ)) hE
  rw [inner_self_eq_norm_sq] at hR
  exact (sq_eq_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 1)).mp (by simpa using hR)

theorem fieldAct_vacuum (a : A) : fieldAct ω a (vacuum ω) = ω.q a := by
  simp [vacuum]

theorem vacuum_recovers (a : A) :
    inner ℂ (vacuum ω : ω.Hilbert) (fieldAct ω a (vacuum ω) : ω.Hilbert) = ω.value a := by
  rw [fieldAct_vacuum]
  change inner ℂ (ω.Q 1) (ω.Q a) = _
  rw [inner_Q, star_one, one_mul]

theorem vac_orbit_dense :
    DenseRange (fun a => (fieldAct ω a (vacuum ω) : ω.Hilbert)) := by
  have h : (fun a => (fieldAct ω a (vacuum ω) : ω.Hilbert)) = (ω.Q : A → ω.Hilbert) := by
    funext a
    rw [fieldAct_vacuum]
    rfl
  rw [h]
  exact FormDomain.denseRange_quantize ω.form

/-- Unitarly identify any other Hilbert realization of the same vector pairing. -/
def compare {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (V : A →ₗ[ℂ] H) (hV : DenseRange V)
    (hinner : ∀ a b, inner ℂ (V a) (V b) = ω.value (star a * b)) :
    ω.Hilbert ≃ₗᵢ[ℂ] H :=
  (LinearEquiv.refl ℂ A).extendOfIsometry ω.Q V
    (FormDomain.denseRange_quantize ω.form) hV (by
      intro a
      have hE : inner ℂ (V a) (V a) = inner ℂ (ω.Q a) (ω.Q a) := by
        rw [hinner, inner_Q]
      have hR : RCLike.re (inner ℂ (V a) (V a)) = RCLike.re (inner ℂ (ω.Q a) (ω.Q a)) :=
        congrArg (RCLike.re (K := ℂ)) hE
      rw [inner_self_eq_norm_sq, inner_self_eq_norm_sq] at hR
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hR)

theorem compare_apply_Q {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (V : A →ₗ[ℂ] H) (hV : DenseRange V)
    (hinner : ∀ a b, inner ℂ (V a) (V b) = ω.value (star a * b)) (a : A) :
    compare ω V hV hinner (ω.Q a) = V a := by simp [compare]


/-- A vacuum-functional preserving *-automorphism acts unitarily on the original
physical completion. No field operator is extended by this construction. -/
def symmetry (e : A ≃ₐ[ℂ] A)
    (hstar : ∀ x, e (star x) = star (e x))
    (hω : ∀ x, ω.value (e x) = ω.value x) :
    ω.Hilbert ≃ₗᵢ[ℂ] ω.Hilbert :=
  e.toLinearEquiv.extendOfIsometry ω.Q ω.Q (FormDomain.denseRange_quantize ω.form)
    (FormDomain.denseRange_quantize ω.form) (by
      intro x
      change ‖ω.Q (e x)‖ = ‖ω.Q x‖
      have hE : inner ℂ (ω.Q (e x)) (ω.Q (e x)) = inner ℂ (ω.Q x) (ω.Q x) := by
        rw [inner_Q, inner_Q, ← hstar, ← map_mul, hω]
      have hR := congrArg (RCLike.re (K := ℂ)) hE
      rw [inner_self_eq_norm_sq, inner_self_eq_norm_sq] at hR
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hR)

@[simp] theorem symmetry_Q (e : A ≃ₐ[ℂ] A)
    (hstar : ∀ x, e (star x) = star (e x))
    (hω : ∀ x, ω.value (e x) = ω.value x) (a : A) :
    symmetry ω e hstar hω (ω.Q a) = ω.Q (e a) := by simp [symmetry]

theorem symmetry_vacuum (e : A ≃ₐ[ℂ] A)
    (hstar : ∀ x, e (star x) = star (e x))
    (hω : ∀ x, ω.value (e x) = ω.value x) :
    symmetry ω e hstar hω (vacuum ω : ω.Hilbert) = (vacuum ω : ω.Hilbert) := by
  change symmetry ω e hstar hω (ω.Q 1) = ω.Q 1
  rw [symmetry_Q, map_one]

theorem symmetry_covariance_Q (e : A ≃ₐ[ℂ] A)
    (hstar : ∀ x, e (star x) = star (e x))
    (hω : ∀ x, ω.value (e x) = ω.value x) (a b : A) :
    symmetry ω e hstar hω (fieldAct ω a (ω.q b) : ω.Hilbert) =
      (fieldAct ω (e a) (ω.q (e b)) : ω.Hilbert) := by
  rw [fieldAct_q, fieldAct_q]
  change symmetry ω e hstar hω (ω.Q (a*b)) = ω.Q (e a*e b)
  rw [symmetry_Q, map_mul]

#print axioms radical_mul_left
#print axioms fieldRepresentation
#print axioms fieldAct_adjoint_identity
#print axioms vacuum_recovers
#print axioms vac_orbit_dense
#print axioms compare

end PositiveFunctional

end WightmanInvariantDomainProbe


noncomputable section

open scoped DirectSum SchwartzMap ContDiff
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger

namespace BorchersSchwartzProbe

/-- Degree zero consists of the honest functions of the unique zero-tuple. -/
private def const0 (c : ℂ) : Test 0 where
  toFun _ := c
  smooth' := contDiff_const
  decay' k j := by
    refine ⟨‖c‖, fun x => ?_⟩
    have hx : x = 0 := Subsingleton.elim _ _
    rw [hx]
    cases j with
    | zero =>
      rw [norm_iteratedFDeriv_zero]
      change ‖(0 : Fin 0 → Euclidean4)‖ ^ k * ‖c‖ ≤ ‖c‖
      rw [norm_zero]
      cases k <;> simp
    | succ j =>
      have h := iteratedFDeriv_const_of_ne (𝕜 := ℝ) (E := Fin 0 → Euclidean4)
        (n := j+1) (c := c) (by omega)
      rw [h]
      simp

@[simp] private theorem const0_apply (c : ℂ) (x : Fin 0 → Euclidean4) :
    const0 c x = c := rfl

private theorem eval_degree_cast {m n : ℕ} (h : m = n) (f : Test m)
    (x : Fin n → Euclidean4) :
    (cast (congrArg Test h) f) x = f (fun j => x (Fin.cast h j)) := by
  subst n
  rfl

private theorem prod_add_left {m n : ℕ} (f g : Test m) (h : Test n) :
    combineTests (f+g) h = combineTests f h + combineTests g h := by
  ext x
  simp [combineTests_apply, add_mul]

private theorem prod_add_right {m n : ℕ} (f : Test m) (g h : Test n) :
    combineTests f (g+h) = combineTests f g + combineTests f h := by
  ext x
  simp [combineTests_apply, mul_add]

private theorem prod_assoc {m n p : ℕ} (f : Test m) (g : Test n) (h : Test p) :
    cast (congrArg Test (Nat.add_assoc m n p)) (combineTests (combineTests f g) h) =
      combineTests f (combineTests g h) := by
  ext x
  rw [eval_degree_cast (Nat.add_assoc m n p) (combineTests (combineTests f g) h) x]
  simp only [combineTests_apply, mul_assoc]
  congr 2
  apply congrArg h
  funext i
  apply congrArg x
  apply Fin.ext
  simp [Nat.add_assoc]

local instance : GradedMonoid.GOne Test where
  one := const0 1

local instance : GradedMonoid.GMul Test where
  mul := combineTests

local instance : GradedMonoid.GMonoid Test where
  one_mul a := by
    obtain ⟨n, f⟩ := a
    apply Sigma.ext (Nat.zero_add n)
    apply heq_of_cast_eq
    change cast (congrArg Test (Nat.zero_add n)) (combineTests (const0 1) f) = f
    ext x
    rw [eval_degree_cast (Nat.zero_add n) (combineTests (const0 1) f) x]
    simp only [combineTests_apply, const0_apply, one_mul]
    congr 1
    funext i
    apply congrArg x
    apply Fin.ext
    change 0 + (i : ℕ) = i
    omega
  mul_one a := by
    obtain ⟨n, f⟩ := a
    apply Sigma.ext (Nat.add_zero n)
    apply heq_of_eq
    change combineTests f (const0 1) = f
    ext x
    simp only [combineTests_apply, const0_apply, mul_one]
    rfl
  mul_assoc a b c := by
    obtain ⟨m, f⟩ := a
    obtain ⟨n, g⟩ := b
    obtain ⟨p, h⟩ := c
    apply Sigma.ext (Nat.add_assoc m n p)
    exact heq_of_cast_eq _ (prod_assoc f g h)

local instance : DirectSum.GNonUnitalNonAssocSemiring Test where
  mul_zero {i j} f := by
    ext x
    change combineTests f (0 : Test j) x = 0
    rw [combineTests_apply]
    simp
  zero_mul {i j} f := by
    ext x
    change combineTests (0 : Test i) f x = 0
    rw [combineTests_apply]
    simp
  mul_add := prod_add_right
  add_mul := prod_add_left

local instance : DirectSum.GSemiring Test where
  natCast n := n • const0 1
  natCast_zero := zero_nsmul _
  natCast_succ n := succ_nsmul (const0 1) n

local instance : DirectSum.GRing Test where
  intCast
    | .ofNat n => n • const0 1
    | .negSucc n => -((n + 1) • const0 1)
  intCast_ofNat _ := rfl
  intCast_negSucc_ofNat _ := rfl

local instance : DirectSum.GAlgebra ℂ Test where
  toFun :=
    { toFun := const0
      map_zero' := by ext x; rfl
      map_add' _ _ := by ext x; rfl }
  map_one := rfl
  map_mul a b := by
    apply Sigma.ext rfl
    apply heq_of_eq
    change const0 (a*b) = combineTests (const0 a) (const0 b)
    ext x
    rw [combineTests_apply (m := 0) (n := 0)]
    rfl
  commutes c a := by
    obtain ⟨i,f⟩ := a
    apply Sigma.ext (show 0+i = i+0 by omega)
    apply heq_of_cast_eq
    change cast (congrArg Test (show 0+i = i+0 by omega)) (combineTests (const0 c) f) =
      combineTests f (const0 c)
    ext x
    rw [eval_degree_cast (show 0+i = i+0 by omega) (combineTests (const0 c) f) x]
    simp only [combineTests_apply, const0_apply]
    rw [mul_comm]
    congr 1
    apply congrArg f
    funext j
    apply congrArg x
    apply Fin.ext
    change 0 + (j : ℕ) = (j : ℕ) + 0
    omega
  smul_def c a := by
    obtain ⟨i,f⟩ := a
    apply Sigma.ext (Nat.zero_add i).symm
    apply heq_of_cast_eq
    change cast (congrArg Test (Nat.zero_add i).symm) (c • f) = combineTests (const0 c) f
    ext x
    rw [eval_degree_cast (Nat.zero_add i).symm (c • f) x]
    simp only [combineTests_apply, const0_apply, smul_apply, smul_eq_mul]
    congr 1
    apply congrArg f
    funext j
    apply congrArg x
    apply Fin.ext
    change (j : ℕ) = 0 + (j : ℕ)
    omega

/-- The standard Borchers–Uhlmann tensor algebra with arbitrary Schwartz kernels. -/
abbrev BU := ⨁ n : ℕ, Test n

abbrev homogeneous (n : ℕ) : Test n →ₗ[ℂ] BU := DirectSum.lof ℂ ℕ Test n

@[simp] theorem of_product {m n : ℕ} (x : Test m) (y : Test n) :
    homogeneous m x * homogeneous n y = homogeneous (m+n) (combineTests x y) :=
  DirectSum.of_mul_of _ _

private def adjGrade {n : ℕ} (f : Test n) : Test n :=
  reflectedAdjoint (LinearIsometryEquiv.refl ℝ Euclidean4) f

@[simp] theorem adjGrade_apply {n : ℕ} (f : Test n) (x : Fin n → Euclidean4) :
    adjGrade f x = star (f (fun i => x (Fin.rev i))) := by
  simp [adjGrade, reflectedAdjoint_apply]

private def adjGradeAdd (n : ℕ) : Test n →+ Test n where
  toFun := adjGrade
  map_zero' := by ext x; simp
  map_add' a b := by ext x; simp

private def adj : BU →+ BU :=
  DirectSum.toAddMonoid (fun n => (DirectSum.of Test n).comp (adjGradeAdd n))

@[simp] private theorem adj_of (n : ℕ) (a : Test n) :
    adj (homogeneous n a) = homogeneous n (adjGrade a) :=
  DirectSum.toAddMonoid_of _ _ _

private theorem adj_involutive : Function.Involutive adj := by
  intro x
  induction x using DirectSum.induction_on with
  | zero => simp
  | of i x =>
    rw [show DirectSum.of Test i x = homogeneous i x by rfl, adj_of, adj_of]
    congr 1
    ext y
    simp
  | add x y hx hy => simp [hx,hy]

private theorem adj_prod_homogeneous {m n : ℕ} (a : Test m) (b : Test n) :
    adjGrade (combineTests a b) =
      cast (congrArg Test (Nat.add_comm n m)) (combineTests (adjGrade b) (adjGrade a)) := by
  ext x
  rw [eval_degree_cast (Nat.add_comm n m) (combineTests (adjGrade b) (adjGrade a)) x]
  simp only [adjGrade_apply, combineTests_apply, star_mul]
  congr 2
  · apply congrArg b
    funext i
    apply congrArg x
    apply Fin.ext
    simp [Fin.rev]
    omega
  · apply congrArg a
    funext i
    apply congrArg x
    apply Fin.ext
    simp [Fin.rev]
    omega

private theorem hom_cast {n m : ℕ} (h : n = m) (x : Test n) :
    homogeneous m (cast (congrArg Test h) x) = homogeneous n x := by
  subst m; rfl

private theorem adj_mul (x y : BU) : adj (x*y) = adj y * adj x := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | add x z hx hz => simp [add_mul, mul_add, hx,hz]
  | of i x =>
    induction y using DirectSum.induction_on with
    | zero => simp
    | add y z hy hz => simp [add_mul, mul_add, hy,hz]
    | of j y =>
      change adj (homogeneous i x * homogeneous j y) = adj (homogeneous j y) * adj (homogeneous i x)
      rw [of_product, adj_of, adj_of, adj_of, of_product, adj_prod_homogeneous, hom_cast (Nat.add_comm j i)]

instance : StarRing BU where
  star := adj
  star_involutive := adj_involutive
  star_mul := adj_mul
  star_add := map_add adj

@[simp] theorem star_homogeneous (n : ℕ) (a : Test n) :
    star (homogeneous n a) = homogeneous n (adjGrade a) := adj_of n a

private theorem adjGrade_smul {n : ℕ} (c : ℂ) (a : Test n) :
    adjGrade (c • a) = star c • adjGrade a := by
  ext x
  simp [smul_eq_mul, star_mul, mul_comm]

instance : StarModule ℂ BU where
  star_smul c x := by
    induction x using DirectSum.induction_on with
    | zero => simp
    | add x y hx hy => simp [smul_add, hx,hy]
    | of n x =>
      change star (c • homogeneous n x) = star c • star (homogeneous n x)
      rw [← map_smul, star_homogeneous, star_homogeneous, adjGrade_smul, map_smul]

/-- Actual vacuum functional associated to the entire family, on arbitrary finite-degree tests. -/
def vacuumFunctional (W : Family PUnit) : BU →ₗ[ℂ] ℂ :=
  DirectSum.toModule ℂ ℕ ℂ (fun n => (W n (fun _ => PUnit.unit)).toLinearMap)

@[simp] theorem vacuumFunctional_homogeneous (W : Family PUnit) (n : ℕ) (f : Test n) :
    vacuumFunctional W (homogeneous n f) = W n (fun _ => PUnit.unit) f :=
  DirectSum.toModule_lof ℂ _ _

#print axioms of_product
#print axioms star_homogeneous
#print axioms vacuumFunctional_homogeneous

open WightmanInvariantDomainProbe

/-- R0-type genuine distributions, vacuum normalization, and true Wightman R2
on arbitrary finite sums of test kernels. Other Minkowski axioms are separate. -/
structure PositiveWightman (W : Family PUnit) : Prop where
  hermitian : ∀ x : BU, vacuumFunctional W (star x) = star (vacuumFunctional W x)
  positive : ∀ x : BU, 0 ≤ (vacuumFunctional W (star x * x)).re
  normalized : ∀ f : Test 0, W 0 (fun _ => PUnit.unit) f = f 0

def makeState {W : Family PUnit} (h : PositiveWightman W) : PositiveFunctional BU where
  value := vacuumFunctional W
  hermit := h.hermitian
  positive := h.positive
  normalized := by
    change vacuumFunctional W (homogeneous 0 (const0 1)) = 1
    rw [vacuumFunctional_homogeneous, h.normalized]
    rfl

abbrev H {W : Family PUnit} (h : PositiveWightman W) := (makeState h).Hilbert
abbrev D {W : Family PUnit} (h : PositiveWightman W) := (makeState h).Dom

/-- Actual neutral scalar field on the dense invariant algebraic domain. -/
def field {W : Family PUnit} (h : PositiveWightman W) :
    Test 1 →ₗ[ℂ] Module.End ℂ (D h) :=
  (makeState h).fieldRepresentation.toLinearMap.comp (homogeneous 1)

def Omega {W : Family PUnit} (h : PositiveWightman W) : D h := (makeState h).vacuum

theorem Omega_unit {W : Family PUnit} (h : PositiveWightman W) :
    ‖(Omega h : H h)‖ = 1 := (makeState h).vacuum_norm

private theorem field_eq {W : Family PUnit} (h : PositiveWightman W) (f : Test 1) :
    field h f = (makeState h).fieldRepresentation (homogeneous 1 f) := rfl

/-- Neutral field adjointness is an identity on its *actual* common core. -/
theorem field_adjoint_core {W : Family PUnit} (h : PositiveWightman W) (f : Test 1)
    (x y : D h) :
    inner ℂ ((field h f x : D h) : H h) (y : H h) =
      inner ℂ (x : H h) ((field h (adjGrade f) y : D h) : H h) := by
  change inner ℂ ((makeState h).fieldAct (homogeneous 1 f) x : H h) (y : H h) =
    inner ℂ (x : H h) ((makeState h).fieldAct (homogeneous 1 (adjGrade f)) y : H h)
  simpa only [star_homogeneous] using (makeState h).fieldAct_adjoint_identity (homogeneous 1 f) x y

/-- Every genuine n-point distribution is evaluated on the physical domain, not
just point kernels or finite windows. -/
theorem vacuum_eval_homogeneous {W : Family PUnit} (h : PositiveWightman W)
    (n : ℕ) (f : Test n) :
    inner ℂ (Omega h : H h)
        ((makeState h).fieldRepresentation (homogeneous n f) (Omega h) : H h) =
      W n (fun _ => PUnit.unit) f := by
  change inner ℂ ((makeState h).vacuum : H h)
      ((makeState h).fieldAct (homogeneous n f) (makeState h).vacuum : H h) = _
  rw [(makeState h).vacuum_recovers]
  exact vacuumFunctional_homogeneous W n f

def orderedTest : (fs : List (Test 1)) → Test fs.length
  | [] => const0 1
  | f::fs => cast (congrArg Test (Nat.add_comm 1 fs.length))
      (combineTests f (orderedTest fs))

theorem product_homogeneous (fs : List (Test 1)) :
    (fs.map (homogeneous 1)).prod = homogeneous fs.length (orderedTest fs) := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    simp only [List.map_cons, List.prod_cons, ih, of_product, orderedTest]
    exact (hom_cast (Nat.add_comm 1 fs.length) (combineTests f (orderedTest fs))).symm

/-- The vacuum coefficients of all ordered *products of the actual smeared fields*
recover the given Wightman distributions on their canonical exterior tensors. -/
theorem vacuum_eval_fields {W : Family PUnit} (h : PositiveWightman W) (fs : List (Test 1)) :
    inner ℂ (Omega h : H h) ((List.prod (fs.map (field h)) (Omega h) : D h) : H h) =
      W fs.length (fun _ => PUnit.unit) (orderedTest fs) := by
  have hmap : fs.map (field h) = (fs.map (homogeneous 1)).map (makeState h).fieldRepresentation := by
    rw [List.map_map]
    rfl
  rw [hmap, ← map_list_prod, product_homogeneous]
  exact vacuum_eval_homogeneous h fs.length (orderedTest fs)

theorem dense_BU_orbit {W : Family PUnit} (h : PositiveWightman W) :
    DenseRange (fun x => ((makeState h).fieldRepresentation x (Omega h) : H h)) :=
  (makeState h).vac_orbit_dense

#print axioms vacuum_eval_homogeneous
#print axioms vacuum_eval_fields
#print axioms field_adjoint_core
#print axioms dense_BU_orbit

abbrev Affine4 := Euclidean4 ≃ᵃ[ℝ] Euclidean4

/-- Actual flat Lorentz interval, using the existing Schwartz coordinate space. -/
abbrev intervalSquare := WightmanLightConeProbe.intervalSquare
abbrev forwardCone := WightmanLightConeProbe.forwardCone

def affineLinear : Affine4 →* (Euclidean4 ≃ₗ[ℝ] Euclidean4) where
  toFun a := a.linear
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Inhomogeneous proper orthochronous Lorentz group, as a subgroup of the
Mathlib affine group. No Euclidean isometry or time-axis restriction. -/
def ProperPoincare : Subgroup Affine4 where
  carrier := {g | LinearEquiv.det (affineLinear g) = 1 ∧
    (∀ x, intervalSquare (affineLinear g x) = intervalSquare x) ∧
    (∀ x, affineLinear g x ∈ forwardCone ↔ x ∈ forwardCone)}
  one_mem' := by
    change LinearEquiv.det (affineLinear 1) = 1 ∧ _
    simp
  mul_mem' := by
    intro a b ha hb
    change _ ∧ _ ∧ _ at ha hb ⊢
    rcases ha with ⟨ha, haQ, haC⟩
    rcases hb with ⟨hb, hbQ, hbC⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [map_mul, map_mul, ha, hb, mul_one]
    · intro x
      rw [map_mul]
      exact (haQ (affineLinear b x)).trans (hbQ x)
    · intro x
      rw [map_mul]
      exact (haC (affineLinear b x)).trans (hbC x)
  inv_mem' := by
    intro a ha
    change _ ∧ _ ∧ _ at ha ⊢
    rcases ha with ⟨ha, haQ, haC⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [map_inv, map_inv, ha, inv_one]
    · intro x
      rw [map_inv]
      simpa using (haQ ((affineLinear a).symm x)).symm
    · intro x
      rw [map_inv]
      simpa using (haC ((affineLinear a).symm x)).symm

def affineGrade (g : Affine4) (n : ℕ) : Test n →L[ℂ] Test n :=
  (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (ContinuousLinearEquiv.piCongrRight
    (fun _ : Fin n => g.symm.linear.toContinuousLinearEquiv))).comp
      (translationTest n (g.symm 0))

@[simp] theorem affineGrade_apply (g : Affine4) (n : ℕ) (f : Test n)
    (x : Fin n → Euclidean4) :
    affineGrade g n f x = f (fun j => g.symm (x j)) := by
  simp only [affineGrade, ContinuousLinearMap.comp_apply,
    SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply, translationTest_apply,
    ContinuousLinearEquiv.piCongrRight_apply, LinearEquiv.coe_toContinuousLinearEquiv']
  congr 1
  funext j
  have he := g.symm.map_vadd (0 : Euclidean4) (x j)
  simpa only [vadd_eq_add, add_zero] using he.symm

theorem affineGrade_prod (g : Affine4) {m n : ℕ} (f : Test m) (h : Test n) :
    affineGrade g (m+n) (combineTests f h) =
      combineTests (affineGrade g m f) (affineGrade g n h) := by
  ext x
  simp [combineTests_apply]

private theorem affineGrade_adj (g : Affine4) (n : ℕ) (f : Test n) :
    affineGrade g n (adjGrade f) = adjGrade (affineGrade g n f) := by
  ext x
  simp

private def affineMap (g : Affine4) : BU →ₗ[ℂ] BU :=
  DirectSum.toModule ℂ ℕ BU (fun n => (homogeneous n).comp (affineGrade g n).toLinearMap)

@[simp] private theorem affineMap_of (g : Affine4) (n : ℕ) (f : Test n) :
    affineMap g (homogeneous n f) = homogeneous n (affineGrade g n f) :=
  DirectSum.toModule_lof ℂ n f

private theorem affineMap_one_arg (a : BU) : affineMap 1 a = a := by
  induction a using DirectSum.induction_on with
  | zero => simp
  | add a b ha hb => simp [ha,hb]
  | of n f =>
    change affineMap 1 (homogeneous n f) = homogeneous n f
    rw [affineMap_of]
    congr 1
    ext x
    rw [affineGrade_apply]
    rfl

private theorem affineMap_one_value (g : Affine4) : affineMap g 1 = 1 := by
  change affineMap g (homogeneous 0 (const0 1)) = homogeneous 0 (const0 1)
  rw [affineMap_of]
  congr 1

private theorem affineMap_mul_value (g : Affine4) (a b : BU) :
    affineMap g (a*b) = affineMap g a * affineMap g b := by
  induction a using DirectSum.induction_on with
  | zero => simp
  | add a a' ha ha' => simp [add_mul,ha,ha']
  | of m f =>
    induction b using DirectSum.induction_on with
    | zero => simp
    | add b b' hb hb' => simp [mul_add,hb,hb']
    | of n h =>
      change affineMap g (homogeneous m f * homogeneous n h) =
        affineMap g (homogeneous m f) * affineMap g (homogeneous n h)
      simp only [of_product, affineMap_of, affineGrade_prod]

private theorem affineMap_comp_arg (g h : Affine4) (a : BU) :
    affineMap g (affineMap h a) = affineMap (g*h) a := by
  induction a using DirectSum.induction_on with
  | zero => simp
  | add a b ha hb => simp [ha,hb]
  | of n f =>
    change affineMap g (affineMap h (homogeneous n f)) = affineMap (g*h) (homogeneous n f)
    simp only [affineMap_of]
    congr 1
    ext x
    simp only [affineGrade_apply]
    rfl

private def allAffineAction (g : Affine4) : BU ≃ₐ[ℂ] BU where
  toFun := affineMap g
  invFun := affineMap g⁻¹
  left_inv x := by rw [affineMap_comp_arg, inv_mul_cancel, affineMap_one_arg]
  right_inv x := by rw [affineMap_comp_arg, mul_inv_cancel, affineMap_one_arg]
  map_mul' := affineMap_mul_value g
  map_add' := map_add _
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one, map_smul, affineMap_one_value]

private theorem allAffineAction_star (g : Affine4) (a : BU) :
    allAffineAction g (star a) = star (allAffineAction g a) := by
  induction a using DirectSum.induction_on with
  | zero => simp
  | add a b ha hb => simp [ha,hb]
  | of n f =>
    change affineMap g (star (homogeneous n f)) = star (affineMap g (homogeneous n f))
    simp only [star_homogeneous, affineMap_of, affineGrade_adj]

/-- Genuine scalar covariance of all original Wightman distributions. -/
def WInvariant (W : Family PUnit) : Prop :=
  ∀ (g : ProperPoincare) n (f : Test n),
    W n (fun _ => PUnit.unit) (affineGrade g n f) = W n (fun _ => PUnit.unit) f

private theorem vacuumFunctional_invariant {W : Family PUnit} (hW : WInvariant W)
    (g : ProperPoincare) (a : BU) :
    vacuumFunctional W (allAffineAction g a) = vacuumFunctional W a := by
  induction a using DirectSum.induction_on with
  | zero => simp
  | add a b ha hb => simp [ha,hb]
  | of n f =>
    change vacuumFunctional W (affineMap g (homogeneous n f)) =
      vacuumFunctional W (homogeneous n f)
    simpa only [affineMap_of, vacuumFunctional_homogeneous] using hW g n f

/-- Actual unitary of every proper orthochronous Poincare transformation, on
the very same completion as the scalar fields. -/
def poincareU {W : Family PUnit} (h : PositiveWightman W) (hW : WInvariant W)
    (g : ProperPoincare) : H h ≃ₗᵢ[ℂ] H h :=
  (makeState h).symmetry (allAffineAction g) (allAffineAction_star g)
    (vacuumFunctional_invariant hW g)

private theorem poincareU_apply {W : Family PUnit} (h : PositiveWightman W) (hW : WInvariant W)
    (g : ProperPoincare) (a : BU) :
    poincareU h hW g ((makeState h).Q a) = (makeState h).Q (affineMap g a) :=
  (makeState h).symmetry_Q _ _ _ _

/-- Scalar spacetime covariance on every vector of the invariant core. -/
theorem poincare_field_covariance {W : Family PUnit} (h : PositiveWightman W)
    (hW : WInvariant W) (g : ProperPoincare) (f : Test 1) (x : D h) :
    ∃ x' : D h, (x' : H h) = poincareU h hW g (x : H h) ∧
      poincareU h hW g ((field h f x : D h) : H h) =
        ((field h (affineGrade g 1 f) x' : D h) : H h) := by
  obtain ⟨a,rfl⟩ := (makeState h).q_surjective x
  refine ⟨(makeState h).q (affineMap g a), ?_, ?_⟩
  · exact (poincareU_apply h hW g a).symm
  · change poincareU h hW g ((makeState h).fieldAct (homogeneous 1 f)
        ((makeState h).q a) : H h) =
      ((makeState h).fieldAct (homogeneous 1 (affineGrade g 1 f))
        ((makeState h).q (affineMap g a)) : H h)
    rw [PositiveFunctional.fieldAct_q, PositiveFunctional.fieldAct_q]
    change poincareU h hW g ((makeState h).Q (homogeneous 1 f * a)) =
      (makeState h).Q (homogeneous 1 (affineGrade g 1 f) * affineMap g a)
    rw [poincareU_apply, affineMap_mul_value, affineMap_of]

theorem poincare_vacuum {W : Family PUnit} (h : PositiveWightman W)
    (hW : WInvariant W) (g : ProperPoincare) :
    poincareU h hW g (Omega h : H h) = (Omega h : H h) :=
  (makeState h).symmetry_vacuum _ _ _

theorem poincareU_mul {W : Family PUnit} (h : PositiveWightman W)
    (hW : WInvariant W) (g k : ProperPoincare) (x : H h) :
    poincareU h hW (g*k) x = poincareU h hW g (poincareU h hW k x) := by
  refine (FormDomain.denseRange_quantize (makeState h).form).induction ?_
    (isClosed_eq (poincareU h hW (g*k)).continuous
      ((poincareU h hW g).continuous.comp (poincareU h hW k).continuous)) x
  rintro _ ⟨a,rfl⟩
  simp only [poincareU_apply, affineMap_comp_arg]
  rfl

#print axioms ProperPoincare
#print axioms poincare_field_covariance
#print axioms poincare_vacuum
#print axioms poincareU_mul

/-- The genuine distributional local commutativity axiom \(R3\). The support
restriction is on an arbitrary full \(n\)-argument Schwartz test. -/
def WLocal (W : Family PUnit) : Prop :=
  ∀ (n : ℕ) (i j : Fin n), j.val = i.val + 1 → ∀ f : Test n,
    tsupport (f : (Fin n → Euclidean4) → ℂ) ⊆
      {x | intervalSquare (x i - x j) < 0} →
    W n (fun _ => PUnit.unit) (permutationTest n (Equiv.swap i j) f) =
      W n (fun _ => PUnit.unit) f

def SmearsSpacelike (f g : Test 1) : Prop :=
  ∀ (x : Fin 1 → Euclidean4), x ∈ tsupport (f : (Fin 1 → Euclidean4) → ℂ) →
    ∀ (y : Fin 1 → Euclidean4), y ∈ tsupport (g : (Fin 1 → Euclidean4) → ℂ) →
      intervalSquare (x 0 - y 0) < 0

private def mid₀ (m n : ℕ) : Fin (m+1+1+n) := ⟨m, by omega⟩
private def mid₁ (m n : ℕ) : Fin (m+1+1+n) := ⟨m+1, by omega⟩

private def middleTest {m n : ℕ} (a : Test m) (f g : Test 1) (b : Test n) :
    Test (m+1+1+n) := combineTests (combineTests (combineTests a f) g) b

private theorem middleTest_apply {m n : ℕ} (a : Test m) (f g : Test 1) (b : Test n)
    (x : Fin (m+1+1+n) → Euclidean4) :
    middleTest a f g b x =
      a (fun i => x (Fin.castAdd n (Fin.castAdd 1 (Fin.castAdd 1 i)))) *
      f (fun _ => x (mid₀ m n)) * g (fun _ => x (mid₁ m n)) *
      b (fun i => x (Fin.natAdd (m+1+1) i)) := by
  simp only [middleTest, combineTests_apply]
  have hf : (fun i : Fin 1 => x (Fin.castAdd n (Fin.castAdd 1 (Fin.natAdd m i)))) =
      (fun _ : Fin 1 => x (mid₀ m n)) := by
    funext i
    have hi : i=0 := Subsingleton.elim _ _
    subst i
    apply congrArg x
    exact Fin.ext (by simp [Fin.natAdd, mid₀])
  have hg : (fun i : Fin 1 => x (Fin.castAdd n (Fin.natAdd (m+1) i))) =
      (fun _ : Fin 1 => x (mid₁ m n)) := by
    funext i
    have hi : i=0 := Subsingleton.elim _ _
    subst i
    apply congrArg x
    exact Fin.ext (by simp [Fin.natAdd, mid₁])
  rw [hf,hg]

private theorem middleTest_swapped {m n : ℕ} (a : Test m) (f g : Test 1) (b : Test n) :
    permutationTest _ (Equiv.swap (mid₀ m n) (mid₁ m n)) (middleTest a f g b) =
      middleTest a g f b := by
  classical
  ext x
  rw [permutationTest_apply, Equiv.symm_swap, middleTest_apply, middleTest_apply]
  have hpre (i : Fin m) :
      (Equiv.swap (mid₀ m n) (mid₁ m n)) (Fin.castAdd n (Fin.castAdd 1 (Fin.castAdd 1 i))) =
        Fin.castAdd n (Fin.castAdd 1 (Fin.castAdd 1 i)) := by
    apply Equiv.swap_apply_of_ne_of_ne
    · intro h
      have h' := Fin.ext_iff.mp h
      simp [mid₀] at h'
      exact (ne_of_lt i.isLt) h'
    · intro h
      have h' := Fin.ext_iff.mp h
      simp [mid₁] at h'
      omega
  have hpost (i : Fin n) :
      (Equiv.swap (mid₀ m n) (mid₁ m n)) (Fin.natAdd (m+1+1) i) =
        Fin.natAdd (m+1+1) i := by
    apply Equiv.swap_apply_of_ne_of_ne <;> intro h
    · have h' := Fin.ext_iff.mp h
      simp [mid₀] at h'
      omega
    · have h' := Fin.ext_iff.mp h
      simp [mid₁] at h'
      omega
  simp only [hpre,hpost,Equiv.swap_apply_left,Equiv.swap_apply_right]
  ring

private theorem middleTest_support {m n : ℕ} (a : Test m) (f g : Test 1) (b : Test n)
    (hfg : SmearsSpacelike f g) :
    tsupport (middleTest a f g b : (Fin (m+1+1+n) → Euclidean4) → ℂ) ⊆
      {x | intervalSquare (x (mid₀ m n) - x (mid₁ m n)) < 0} := by
  let s₀ : (Fin (m+1+1+n) → Euclidean4) → Fin 1 → Euclidean4 := fun x _ => x (mid₀ m n)
  let s₁ : (Fin (m+1+1+n) → Euclidean4) → Fin 1 → Euclidean4 := fun x _ => x (mid₁ m n)
  have hc₀ : Continuous s₀ := continuous_pi fun _ => continuous_apply _
  have hc₁ : Continuous s₁ := continuous_pi fun _ => continuous_apply _
  have hs : tsupport (middleTest a f g b : (Fin (m+1+1+n) → Euclidean4) → ℂ) ⊆
      s₀ ⁻¹' tsupport (f : (Fin 1 → Euclidean4) → ℂ) ∩
      s₁ ⁻¹' tsupport (g : (Fin 1 → Euclidean4) → ℂ) := by
    apply closure_minimal _ (((isClosed_tsupport _).preimage hc₀).inter ((isClosed_tsupport _).preimage hc₁))
    intro x hx
    change middleTest a f g b x ≠ 0 at hx
    rw [middleTest_apply] at hx
    constructor
    · apply subset_closure
      change f (s₀ x) ≠ 0
      intro hz
      apply hx
      change f (fun _ => x (mid₀ m n)) = 0 at hz
      simp [hz]
    · apply subset_closure
      change g (s₁ x) ≠ 0
      intro hz
      apply hx
      change g (fun _ => x (mid₁ m n)) = 0 at hz
      simp [hz]
  intro x hx
  obtain ⟨h₀,h₁⟩ := hs hx
  exact hfg (s₀ x) h₀ (s₁ x) h₁

private theorem middleTest_W {W : Family PUnit} (hW : WLocal W)
    {m n : ℕ} (a : Test m) (f g : Test 1) (b : Test n) (hfg : SmearsSpacelike f g) :
    W _ (fun _ => PUnit.unit) (middleTest a g f b) =
      W _ (fun _ => PUnit.unit) (middleTest a f g b) := by
  have ht := hW (m+1+1+n) (mid₀ m n) (mid₁ m n) rfl (middleTest a f g b)
    (middleTest_support a f g b hfg)
  rw [middleTest_swapped] at ht
  exact ht

private theorem vacuum_commutator_matrix {W : Family PUnit} (hW : WLocal W)
    {f g : Test 1} (hfg : SmearsSpacelike f g) (a b : BU) :
    vacuumFunctional W (star a * ((homogeneous 1 f * homogeneous 1 g -
      homogeneous 1 g * homogeneous 1 f) * b)) = 0 := by
  induction a using DirectSum.induction_on with
  | zero => simp
  | add a₁ a₂ h₁ h₂ => rw [star_add, add_mul, map_add, h₁, h₂, add_zero]
  | of m a =>
    induction b using DirectSum.induction_on with
    | zero => simp
    | add b₁ b₂ h₁ h₂ => rw [mul_add, mul_add, map_add, h₁, h₂, add_zero]
    | of n b =>
      change vacuumFunctional W (star (homogeneous m a) *
        ((homogeneous 1 f * homogeneous 1 g - homogeneous 1 g * homogeneous 1 f) *
          homogeneous n b)) = 0
      rw [sub_mul, mul_sub, map_sub]
      rw [← mul_assoc (star (homogeneous m a)) (homogeneous 1 f * homogeneous 1 g),
          ← mul_assoc (star (homogeneous m a)) (homogeneous 1 f) (homogeneous 1 g),
          ← mul_assoc (star (homogeneous m a)) (homogeneous 1 g * homogeneous 1 f),
          ← mul_assoc (star (homogeneous m a)) (homogeneous 1 g) (homogeneous 1 f)]
      simp only [star_homogeneous, of_product, vacuumFunctional_homogeneous]
      exact sub_eq_zero.mpr (middleTest_W hW (adjGrade a) f g b hfg).symm

set_option maxHeartbeats 350000 in
/-- The actual smeared fields commute on every vector of the reconstructed
common dense domain whenever the supports are Minkowski-spacelike. -/
theorem fields_local {W : Family PUnit} (h : PositiveWightman W) (hW : WLocal W)
    {f g : Test 1} (hfg : SmearsSpacelike f g) (x : D h) :
    field h f (field h g x) = field h g (field h f x) := by
  let st := makeState h
  obtain ⟨b,hb⟩ : ∃ b : BU, st.q b = x := st.q_surjective x
  rw [← hb]
  let w := (homogeneous 1 f * homogeneous 1 g - homogeneous 1 g * homogeneous 1 f) * b
  have hzero : (makeState h).Q w = 0 := by
    apply (inner_self_eq_zero (𝕜 := ℂ)).1
    rw [PositiveFunctional.inner_Q]
    exact vacuum_commutator_matrix hW hfg w b
  change (makeState h).fieldAct (homogeneous 1 f)
      ((makeState h).fieldAct (homogeneous 1 g) ((makeState h).q b)) =
    (makeState h).fieldAct (homogeneous 1 g)
      ((makeState h).fieldAct (homogeneous 1 f) ((makeState h).q b))
  simp only [PositiveFunctional.fieldAct_q]
  apply Subtype.ext
  apply sub_eq_zero.mp
  change (makeState h).Q (homogeneous 1 f * (homogeneous 1 g * b)) -
    (makeState h).Q (homogeneous 1 g * (homogeneous 1 f * b)) = 0
  rw [← map_sub]
  have he : homogeneous 1 f * (homogeneous 1 g * b) -
      homogeneous 1 g * (homogeneous 1 f * b) = w := by dsimp [w]; noncomm_ring
  rw [he]
  exact hzero

#print axioms fields_local

/-- All four continuous physical translations in the actual Poincare subgroup. -/
def realTranslation (a : Euclidean4) : ProperPoincare :=
  ⟨AffineEquiv.constVAdd ℝ Euclidean4 a, by
     change LinearEquiv.det (affineLinear (AffineEquiv.constVAdd ℝ Euclidean4 a)) = 1 ∧ _
     have hlin : affineLinear (AffineEquiv.constVAdd ℝ Euclidean4 a) = 1 := rfl
     simp [hlin]⟩

private theorem affineGrade_realTranslation (a : Euclidean4) (n : ℕ) (f : Test n) :
    affineGrade (realTranslation a : ProperPoincare) n f = translationTest n (-a) f := by
  ext x
  simp only [affineGrade_apply, translationTest_apply, realTranslation, AffineEquiv.constVAdd_symm]
  congr 1
  funext i
  change -a + x i = x i + -a
  exact add_comm _ _

private def shiftLast (m n : ℕ) (a : Euclidean4) : Fin (m+n) → Euclidean4 :=
  fun i => if i.val < m then 0 else a

private theorem continuous_shiftLast (m n : ℕ) : Continuous (shiftLast m n) :=
  continuous_pi fun i => by
    by_cases h : i.val < m
    · simpa [shiftLast,h] using (continuous_const : Continuous fun _ : Euclidean4 => (0 : Euclidean4))
    · simp only [shiftLast,h,↓reduceIte]
      exact continuous_id

private theorem translation_secondBlock {m n : ℕ} (f : Test m) (g : Test n) (a : Euclidean4) :
    combineTests f (affineGrade (realTranslation a : ProperPoincare) n g) =
      (combineTests f g).compSubConstCLM ℂ (shiftLast m n a) := by
  rw [affineGrade_realTranslation]
  ext x
  simp only [SchwartzMap.compSubConstCLM_apply, combineTests_apply, translationTest_apply,
    shiftLast, Pi.sub_apply]
  have hl (i : Fin m) : (Fin.castAdd n i).val < m := i.isLt
  have hr (j : Fin n) : ¬ (Fin.natAdd m j).val < m := by change ¬ m+j.val < m; omega
  simp only [hl, hr, ↓reduceIte, sub_eq_add_neg, neg_zero, add_zero]

private theorem matrix_coeff_translation_cont {W : Family PUnit} (a b : BU) :
    Continuous (fun t : Euclidean4 => vacuumFunctional W
      (star a * affineMap (realTranslation t : ProperPoincare) b)) := by
  induction a using DirectSum.induction_on with
  | zero =>
    simp only [star_zero, zero_mul, map_zero]
    exact continuous_const
  | add a a' ha ha' =>
    simp only [star_add, add_mul, map_add]
    exact ha.add ha'
  | of m f =>
    induction b using DirectSum.induction_on with
    | zero =>
      simp only [map_zero, mul_zero]
      exact continuous_const
    | add b b' hb hb' =>
      simp only [mul_add, map_add]
      exact hb.add hb'
    | of n g =>
      change Continuous (fun t : Euclidean4 => vacuumFunctional W
        (star (homogeneous m f) * affineMap (realTranslation t : ProperPoincare) (homogeneous n g)))
      simp only [star_homogeneous, affineMap_of, of_product, vacuumFunctional_homogeneous,
        translation_secondBlock]
      exact (W (m+n) (fun _ => PUnit.unit)).continuous.comp
        ((translation_parameter_continuous (combineTests (adjGrade f) g)).comp
          (continuous_shiftLast m n))

private theorem poincareU_q_cont_of_coeff {W : Family PUnit} (h : PositiveWightman W)
    (hW : WInvariant W) {T : Type*} [PseudoMetricSpace T] (g : T → ProperPoincare)
    (hc : ∀ a b : BU, Continuous (fun t : T => vacuumFunctional W
      (star a * affineMap (g t : ProperPoincare) b))) (u : BU) :
    Continuous (fun t => poincareU h hW (g t) ((makeState h).Q u)) := by
  let U := fun t => poincareU h hW (g t)
  let q := (makeState h).Q u
  apply continuous_iff_continuousAt.mpr
  intro t₀
  apply tendsto_iff_dist_tendsto_zero.mpr
  have he (t : T) :
      dist (U t q) (U t₀ q) =
      Real.sqrt (‖q‖^2 - 2*(vacuumFunctional W
        (star (affineMap (g t₀ : ProperPoincare) u) * affineMap (g t : ProperPoincare) u)).re +
        ‖q‖^2) := by
    rw [dist_eq_norm, ← Real.sqrt_sq (norm_nonneg (U t q - U t₀ q))]
    congr 1
    rw [norm_sub_sq (𝕜 := ℂ), (U t).norm_map, (U t₀).norm_map, inner_re_symm]
    have hI : inner ℂ (U t₀ q) (U t q) =
        vacuumFunctional W (star (affineMap (g t₀ : ProperPoincare) u) *
          affineMap (g t : ProperPoincare) u) := by
      dsimp only [U,q]
      rw [poincareU_apply, poincareU_apply, PositiveFunctional.inner_Q]
      rfl
    rw [hI]
    rfl
  have hcore : Continuous (fun t => (vacuumFunctional W
      (star (affineMap (g t₀ : ProperPoincare) u) * affineMap (g t : ProperPoincare) u)).re) :=
    Complex.continuous_re.comp (hc (affineMap (g t₀ : ProperPoincare) u) u)
  have hcont : Continuous (fun t => dist (U t q) (U t₀ q)) := by
    simp_rw [he]
    exact ((continuous_const.sub (continuous_const.mul hcore)).add continuous_const).sqrt
  have hh := hcont.continuousAt (x := t₀)
  simpa only [ContinuousAt, dist_self] using hh

/-- Strong convergence of the actual isometries on all physical vectors follows
from continuous correlations of genuine finite-degree Schwartz tests. -/
theorem poincareU_cont_of_coeff {W : Family PUnit} (h : PositiveWightman W)
    (hW : WInvariant W) {T : Type*} [PseudoMetricSpace T] (g : T → ProperPoincare)
    (hc : ∀ a b : BU, Continuous (fun t : T => vacuumFunctional W
      (star a * affineMap (g t : ProperPoincare) b))) (x : H h) :
    Continuous (fun t => poincareU h hW (g t) x) := by
  apply Metric.continuous_iff.mpr
  intro t ε hε
  have hε' : 0 < ε / 3 := by positivity
  obtain ⟨v, hv⟩ := (FormDomain.denseRange_quantize (makeState h).form).exists_dist_lt x hε'
  let q := (makeState h).Q v
  obtain ⟨δ, hδ, he⟩ := Metric.continuous_iff.mp (poincareU_q_cont_of_coeff h hW g hc v) t _ hε'
  refine ⟨δ, hδ, fun s hs => ?_⟩
  have hh := he s hs
  have h₁ := dist_triangle (poincareU h hW (g s) x) (poincareU h hW (g s) q)
    (poincareU h hW (g t) x)
  have h₂ := dist_triangle (poincareU h hW (g s) q) (poincareU h hW (g t) q)
    (poincareU h hW (g t) x)
  rw [(poincareU h hW (g s)).isometry.dist_eq] at h₁
  rw [(poincareU h hW (g t)).isometry.dist_eq, dist_comm q x] at h₂
  change dist x q < ε / 3 at hv
  change dist (poincareU h hW (g s) q) (poincareU h hW (g t) q) < ε / 3 at hh
  linarith

theorem realTranslations_stronglyContinuous {W : Family PUnit} (h : PositiveWightman W)
    (hW : WInvariant W) (x : H h) :
    Continuous (fun t : Euclidean4 => poincareU h hW (realTranslation t) x) :=
  poincareU_cont_of_coeff h hW realTranslation (matrix_coeff_translation_cont (W := W)) x

#print axioms realTranslations_stronglyContinuous

theorem poincareU_one {W : Family PUnit} (h : PositiveWightman W)
    (hW : WInvariant W) (x : H h) : poincareU h hW 1 x = x := by
  apply (poincareU h hW 1).injective
  simpa only [one_mul] using (poincareU_mul h hW 1 1 x).symm

def poincareRepresentation {W : Family PUnit} (h : PositiveWightman W)
    (hW : WInvariant W) : ProperPoincare →* (H h ≃ₗᵢ[ℂ] H h) where
  toFun := poincareU h hW
  map_one' := by
    ext x
    exact poincareU_one h hW x
  map_mul' g k := by
    ext x
    exact poincareU_mul h hW g k x

#print axioms poincareRepresentation

open scoped InnerProductSpace SchwartzMap FourierTransform ENNReal
open MeasureTheory
open WightmanLightConeProbe

def properBoost (u : Spatial) (hu : dot u u = 1) (r : ℝ) (hr : 0 < r) : ProperPoincare :=
  ⟨(boost u hu r hr.ne').toAffineEquiv, by
    change (boost u hu r hr.ne').det = 1 ∧
      (∀ x, intervalSquare (boost u hu r hr.ne' x) = intervalSquare x) ∧
      (∀ x, boost u hu r hr.ne' x ∈ forwardCone ↔ x ∈ forwardCone)
    refine ⟨?_, boost_interval u hu r hr.ne', boost_future_iff u hu r hr⟩
    apply Units.val_inj.mp
    rw [LinearEquiv.coe_det, Units.val_one]
    exact boost_det u hu r hr.ne'⟩

private theorem translate_transformed (g : ProperPoincare) (t : Euclidean4) :
    g * realTranslation t = realTranslation (affineLinear (g : Affine4) t) * g := by
  apply Subtype.ext
  apply AffineEquiv.ext
  intro x
  change (g : Affine4) (t+x) = affineLinear (g : Affine4) t + (g : Affine4) x
  exact (g : Affine4).map_vadd x t

def translationCoeff {W : Family PUnit} (h : PositiveWightman W) (hW : WInvariant W)
    (x y : H h) (t : Euclidean4) : ℂ :=
  inner ℂ x (poincareU h hW (realTranslation t) y)

theorem translationCoeff_memLp {W : Family PUnit} (h : PositiveWightman W) (hW : WInvariant W)
    (x y : H h) : MemLp (translationCoeff h hW x y) ∞ volume := by
  have hc : Continuous (translationCoeff h hW x y) :=
    (innerSL ℂ x).continuous.comp (realTranslations_stronglyContinuous h hW y)
  refine memLp_top_of_bound hc.aestronglyMeasurable (‖x‖*‖y‖)
    (Filter.Eventually.of_forall fun t => ?_)
  exact (norm_inner_le_norm x _).trans_eq (congrArg (‖x‖ * ·) ((poincareU h hW (realTranslation t)).norm_map y))

private theorem translationCoeff_reparam {W : Family PUnit} (h : PositiveWightman W) (hW : WInvariant W)
    (g : ProperPoincare) (x y : H h) :
    translationCoeff h hW x y ∘ (affineLinear (g : Affine4) : Euclidean4 → Euclidean4) =
    translationCoeff h hW ((poincareU h hW g).symm x) ((poincareU h hW g).symm y) := by
  funext t
  let V := poincareU h hW g
  have he := congrArg (fun a => poincareU h hW a (V.symm y)) (translate_transformed g t)
  rw [poincareU_mul, poincareU_mul] at he
  change V (poincareU h hW (realTranslation t) (V.symm y)) =
    poincareU h hW (realTranslation (affineLinear (g : Affine4) t)) (V (V.symm y)) at he
  rw [V.apply_symm_apply] at he
  change inner ℂ x (poincareU h hW (realTranslation (affineLinear (g : Affine4) t)) y) =
    inner ℂ (V.symm x) (poincareU h hW (realTranslation t) (V.symm y))
  rw [← he]
  simpa only [V.apply_symm_apply] using V.inner_map_map (V.symm x)
    (poincareU h hW (realTranslation t) (V.symm y))

/-- The relativistic spectrum condition in the actual reconstructed scalar
Hilbert space, in the matrix-coefficient tempered-distribution formulation.
The sole spectral premise concerns positive time momentum in the unboosted
frame for all vectors. Lorentz covariance forces the full cone. -/
theorem physical_forwardSpectrum {W : Family PUnit} (h : PositiveWightman W) (hW : WInvariant W)
    (hE : ∀ (x y : H h), VanishesOutside (translationCoeff h hW x y) (halfSpace id))
    (x y : H h) :
    Distribution.dsupport (fun q : ST =>
      (𝓕 (embeddedCoeff (translationCoeff h hW x y) (translationCoeff_memLp h hW x y))) q) ⊆ forwardCone := by
  apply forwardCone_of_energy_in_frames _ _ (hE x y)
  intro u hu r hr
  let b := properBoost u hu r hr
  have he := translationCoeff_reparam h hW b x y
  change translationCoeff h hW x y ∘ (boost u hu r hr.ne' : Euclidean4 → Euclidean4) =
    translationCoeff h hW ((poincareU h hW b).symm x) ((poincareU h hW b).symm y) at he
  rw [he]
  exact hE _ _

#print axioms physical_forwardSpectrum

open OSWPointJetsComplex

theorem actualWick_timeEmbedding {OSHilbert : Type*} [NormedAddCommGroup OSHilbert]
    [InnerProductSpace ℂ OSHilbert] [CompleteSpace OSHilbert]
    {W : ScalarFamily} (G : ActualWickBorchersGram OSHilbert W)
    (h : PositiveWightman W) (hW : WInvariant W) :
    ∃ J : H h→ₗᵢ[ℂ]OSHilbert,
      (∀ a : BU, J ((makeState h).Q a)=DirectSum.toModule ℂ ℕ OSHilbert G.q a) ∧
      ∀ (s : ℝ) (b : H h),
        J (poincareU h hW (realTranslation (timeVector s)) b)=G.timeAction s (J b) := by
  let V : BU→ₗ[ℂ]OSHilbert := DirectSum.toModule ℂ ℕ OSHilbert G.q
  have hV (n : ℕ) (f : Test n) : V (homogeneous n f)=G.q n f :=
    DirectSum.toModule_lof ℂ _ _
  have hHom (m n : ℕ) (f : Test m) (g : Test n) :
      inner ℂ (V (homogeneous m f)) (V (homogeneous n g))=
        vacuumFunctional W (star (homogeneous m f)*homogeneous n g) := by
    rw [hV,hV,star_homogeneous,of_product,vacuumFunctional_homogeneous]
    exact G.gram m n f g
  have hCross (a b : BU) : inner ℂ (V a) (V b)=vacuumFunctional W (star a*b) := by
    induction a using DirectSum.induction_on generalizing b with
    | zero => simp
    | of m f =>
      induction b using DirectSum.induction_on with
      | zero => simp
      | of n g => exact hHom m n f g
      | add b c hb hc => simp only [mul_add,map_add,inner_add_right,hb,hc]
    | add a c ha hc => simp only [star_add,add_mul,map_add,inner_add_left,ha,hc]
  have hTime (s : ℝ) (a : BU) : V (affineMap (realTranslation (timeVector s)) a)=G.timeAction s (V a) := by
    induction a using DirectSum.induction_on with
    | zero => simp
    | of n f =>
      change V (affineMap (realTranslation (timeVector s)) (homogeneous n f))=
        G.timeAction s (V (homogeneous n f))
      rw [affineMap_of,hV,hV,affineGrade_realTranslation]
      exact G.time_covariance s n f
    | add a b ha hb => simp only [map_add,ha,hb]
  let B := V.range.topologicalClosure
  let VB : BU→ₗ[ℂ]B := V.codRestrict B (fun a => V.range.le_topologicalClosure ⟨a,rfl⟩)
  have hImage : ((↑) : B→OSHilbert) '' Set.range VB=Set.range V := by
    ext z
    constructor
    · rintro ⟨_,⟨a,rfl⟩,rfl⟩
      exact ⟨a,rfl⟩
    · rintro ⟨a,rfl⟩
      exact ⟨VB a,⟨a,rfl⟩,rfl⟩
  have hDense : DenseRange VB := by
    intro b
    rw [closure_subtype,hImage]
    exact b.property
  have hVB (a b : BU) : inner ℂ (VB a) (VB b)=(makeState h).value (star a*b) :=
    hCross a b
  let E := (makeState h).compare VB hDense hVB
  let i : B →ₗᵢ[ℂ]OSHilbert := ⟨B.subtype,fun _ => rfl⟩
  let J := i.comp E.toLinearIsometry
  have hJ (a : BU) : J ((makeState h).Q a)=V a := by
    change (↑(E ((makeState h).Q a)) : OSHilbert)=V a
    rw [WightmanInvariantDomainProbe.PositiveFunctional.compare_apply_Q]
    rfl
  have hU (s : ℝ) (b : H h) :
      J (poincareU h hW (realTranslation (timeVector s)) b)=G.timeAction s (J b) := by
    have e : DenseRange (makeState h).Q := FormDomain.denseRange_quantize _
    have e' := e.equalizer
      (J.continuous.comp (poincareU h hW (realTranslation (timeVector s))).continuous)
      ((G.timeAction s).continuous.comp J.continuous)
      (by
        funext a
        simp only [Function.comp_apply,poincareU_apply,hJ,hTime])
    exact congrFun e' b
  exact ⟨J,hJ,hU⟩

theorem actualWick_timeEmbedding_vacuum {OSHilbert : Type*} [NormedAddCommGroup OSHilbert]
    [InnerProductSpace ℂ OSHilbert] [CompleteSpace OSHilbert]
    {W : ScalarFamily} (G : ActualWickBorchersGram OSHilbert W)
    (h : PositiveWightman W) (hW : WInvariant W)
    (Ω : OSHilbert) (hΩ : G.q 0 vacuumTest=Ω) :
    ∃ J : H h→ₗᵢ[ℂ]OSHilbert, J (Omega h : H h)=Ω ∧
      ∀ (s : ℝ) (b : H h),
        J (poincareU h hW (realTranslation (timeVector s)) b)=G.timeAction s (J b) := by
  obtain ⟨J,hJ,hU⟩ := actualWick_timeEmbedding G h hW
  refine ⟨J,?_ ,hU⟩
  change J ((makeState h).Q (homogeneous 0 (const0 1)))=Ω
  rw [hJ, DirectSum.toModule_lof]
  have he : const0 1=vacuumTest := by ext x; rfl
  rw [he,hΩ]

theorem positiveWightman_of_grade_gram {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (W : Family PUnit) (q : ∀ n,Test n→ₗ[ℂ]H)
    (hAd : ∀ n (f : Test n),W n (fun _ => PUnit.unit) (adjGrade f)=star (W n (fun _ => PUnit.unit) f))
    (hNorm : ∀ f : Test 0,W 0 (fun _ => PUnit.unit) f=f 0)
    (hGram : ∀ m n (f : Test m) (g : Test n),
      inner ℂ (q m f) (q n g)=W (m+n) (fun _ => PUnit.unit) (combineTests (adjGrade f) g)) :
    PositiveWightman W := by
  let Q : BU→ₗ[ℂ]H := DirectSum.toModule ℂ ℕ H q
  have hQ (n : ℕ) (f : Test n) : Q (homogeneous n f)=q n f :=
    DirectSum.toModule_lof ℂ _ _
  have hHerm (x : BU) : vacuumFunctional W (star x)=star (vacuumFunctional W x) := by
    induction x using DirectSum.induction_on with
    | zero => simp
    | of n f =>
      change vacuumFunctional W (star (homogeneous n f))=star (vacuumFunctional W (homogeneous n f))
      exact (by simpa only [star_homogeneous,vacuumFunctional_homogeneous] using hAd n f)
    | add x y hx hy => simp only [star_add,map_add,hx,hy]
  have hHom (m n : ℕ) (f : Test m) (g : Test n) :
      vacuumFunctional W (star (homogeneous m f)*homogeneous n g)=
        inner ℂ (Q (homogeneous m f)) (Q (homogeneous n g)) := by
    rw [star_homogeneous,of_product,vacuumFunctional_homogeneous,hQ,hQ]
    exact (hGram m n f g).symm
  have hWhole (x y : BU) : vacuumFunctional W (star x*y)=inner ℂ (Q x) (Q y) := by
    induction x using DirectSum.induction_on generalizing y with
    | zero => simp
    | of m f =>
      induction y using DirectSum.induction_on with
      | zero => simp
      | of n g => exact hHom m n f g
      | add y z hy hz => simp only [mul_add,map_add,inner_add_right,hy,hz]
    | add x z hx hz => simp only [star_add,add_mul,map_add,inner_add_left,hx,hz]
  refine ⟨hHerm,?_,hNorm⟩
  intro x
  rw [hWhole]
  change 0 ≤ RCLike.re (inner ℂ (Q x) (Q x))
  exact inner_self_nonneg

#print axioms positiveWightman_of_grade_gram

end BorchersSchwartzProbe


open MeasureTheory FourierTransform
open scoped InnerProductSpace SchwartzMap FourierTransform ENNReal

noncomputable section

namespace WightmanTemporalSliceProbe

variable {E : Type*}

abbrev Box (E : Type*) := WithLp 2 (ℝ × E)

def pack (t : ℝ) (x : E) : Box E := WithLp.toLp 2 (t,x)

@[simp] private theorem pack_fst (t : ℝ) (x : E) : (pack t x).fst = t := rfl

@[simp] private theorem pack_snd (t : ℝ) (x : E) : (pack t x).snd = x := rfl

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private def incl : ℝ →L[ℝ] Box E :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.inl ℝ ℝ E)

@[simp] private theorem incl_apply (t : ℝ) : (incl (E := E)) t = pack t 0 := rfl

private theorem incl_isometry : Isometry (incl (E := E)) := by
  apply Isometry.of_dist_eq
  intro x y
  rw [incl_apply, incl_apply]
  exact WithLp.dist_toLp_fst 2 ℝ E x y

/-- The time Schwartz slice of a genuine joint spacetime Schwartz function. -/
def timeSlice (x : E) (q : 𝓢(Box E,ℂ)) : 𝓢(ℝ,ℂ) :=
  SchwartzMap.compCLMOfAntilipschitz ℂ (incl (E := E)).hasTemperateGrowth
    (incl_isometry (E := E)).antilipschitzWith
    (q.compSubConstCLM ℂ (-pack 0 x))

@[simp] theorem timeSlice_apply (x : E) (q : 𝓢(Box E,ℂ)) (t : ℝ) :
    timeSlice x q t = q (pack t x) := by
  simp only [timeSlice, SchwartzMap.compCLMOfAntilipschitz_apply, Function.comp_apply,
    incl_apply, SchwartzMap.compSubConstCLM_apply, sub_neg_eq_add]
  congr 1
  change pack (t+0) (0+x) = pack t x
  simp

private def phase (t : ℝ) : ℂ := Complex.exp (↑(-2 * Real.pi * t) * Complex.I)

@[simp] private theorem norm_phase (t : ℝ) : ‖phase t‖ = 1 := by
  simp [phase, Complex.norm_exp, Complex.mul_re]

private theorem phase_add (s t : ℝ) : phase (s+t) = phase s*phase t := by
  unfold phase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem continuous_phase : Continuous phase := by unfold phase; fun_prop

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The spatial Fourier slice at parameter x, viewed initially as an ordinary
one-dimensional function of the time momentum. -/
def sliceMomentum (q : 𝓢(Box E,ℂ)) (x : E) (s : ℝ) : ℂ :=
  ∫ p : E, phase (inner ℝ p x) * q (pack s p) ∂(volume : Measure E)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem continuous_pack : Continuous (fun p : ℝ × E => pack p.1 p.2) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.continuous

private theorem pack_integrable (q : 𝓢(Box E,ℂ)) :
    Integrable (fun p : ℝ × E => q (pack p.1 p.2)) ((volume : Measure ℝ).prod (volume : Measure E)) := by
  simpa only [pack, Measure.volume_eq_prod, Function.comp_def] using
    (WithLp.volume_preserving_toLp (U := ℝ) (V := E)).integrable_comp_of_integrable
      (q.integrable (μ := volume))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem continuous_momentum_integrand (q : 𝓢(Box E,ℂ)) (x : E) :
    Continuous (fun p : ℝ × E => phase (inner ℝ p.2 x) * q (pack p.1 p.2)) :=
  (continuous_phase.comp (continuous_snd.inner continuous_const)).mul
    (q.continuous.comp continuous_pack)

private theorem sliceMomentum_integrable (q : 𝓢(Box E,ℂ)) (x : E) :
    Integrable (sliceMomentum q x) := by
  have h : Integrable (fun p : ℝ × E => phase (inner ℝ p.2 x) * q (pack p.1 p.2))
      ((volume : Measure ℝ).prod (volume : Measure E)) :=
    (pack_integrable q).norm.mono' (continuous_momentum_integrand q x).aestronglyMeasurable <|
      Filter.Eventually.of_forall fun p => by simp
  change Integrable (fun s : ℝ => ∫ p : E, phase (inner ℝ p x) * q (pack s p) ∂(volume : Measure E))
  exact h.integral_prod_left

private theorem sliceMomentum_continuous (q : 𝓢(Box E,ℂ)) (x : E) :
    Continuous (sliceMomentum q x) := by
  let d := (volume : Measure E).integrablePower
  let C := (2:ℝ)^d * (SchwartzMap.seminorm ℂ 0 0 q + SchwartzMap.seminorm ℂ d 0 q)
  let B (p : E) := C * (1+‖p‖)^(-(d:ℝ))
  have hDom (s : ℝ) (p : E) : ‖phase (inner ℝ p x) * q (pack s p)‖ ≤ B p := by
    rw [norm_mul, norm_phase, one_mul]
    have hh₁ := SchwartzMap.norm_le_seminorm ℂ q (pack s p)
    have hh₂' := SchwartzMap.le_seminorm ℂ d 0 q (pack s p)
    rw [norm_iteratedFDeriv_zero] at hh₂'
    have hs : ‖p‖ ≤ ‖pack s p‖ := WithLp.norm_snd_le ℝ (pack s p)
    have hh₂ : ‖p‖^d * ‖q (pack s p)‖ ≤ SchwartzMap.seminorm ℂ d 0 q :=
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg p) hs _) (norm_nonneg _)).trans hh₂'
    simpa [B,C] using (pow_mul_le_of_le_of_pow_mul_le (k := 0) (l := d)
      (norm_nonneg p) (norm_nonneg (q (pack s p))) hh₁ (by simpa using hh₂))
  unfold sliceMomentum
  refine continuous_of_dominated (μ := (volume : Measure E)) (bound := B) ?_ ?_ ?_ ?_
  · intro s
    exact ((continuous_momentum_integrand q x).comp
      (continuous_const.prodMk continuous_id : Continuous fun p : E => (s,p))).aestronglyMeasurable
  · intro s; exact Filter.Eventually.of_forall (hDom s)
  · exact ((volume : Measure E).integrable_pow_neg_integrablePower).const_mul C
  · exact Filter.Eventually.of_forall fun p =>
      (continuous_momentum_integrand q x).comp
        (continuous_id.prodMk continuous_const : Continuous fun s : ℝ => (s,p))

theorem fourier_timeSlice (q : 𝓢(Box E,ℂ)) (t : ℝ) (x : E) :
    (𝓕 q) (pack t x) = 𝓕 (sliceMomentum q x) t := by
  let F : Box E → ℂ := fun w => phase (inner ℝ w (pack t x)) * q w
  have hFcont : Continuous F :=
    (continuous_phase.comp (continuous_id.inner continuous_const)).mul q.continuous
  have hF : Integrable F :=
    (q.integrable (μ := volume)).norm.mono' hFcont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun _ => by simp [F])
  have hFp : Integrable (fun p : ℝ × E => F (pack p.1 p.2))
      ((volume : Measure ℝ).prod (volume : Measure E)) := by
    simpa only [pack, Measure.volume_eq_prod, Function.comp_def] using
      (WithLp.volume_preserving_toLp (U := ℝ) (V := E)).integrable_comp_of_integrable hF
  change 𝓕 (q : Box E → ℂ) (pack t x) = _
  rw [Real.fourier_eq', Real.fourier_eq']
  change (∫ w : Box E, F w) = ∫ s : ℝ, phase (inner ℝ s t) * sliceMomentum q x s
  calc
    _ = ∫ p : ℝ × E, F (pack p.1 p.2) := by
      simpa only [pack] using ((WithLp.volume_preserving_toLp (U := ℝ) (V := E)).integral_comp
        (MeasurableEquiv.toLp 2 (ℝ × E)).measurableEmbedding F).symm
    _ = ∫ s : ℝ, ∫ p : E, F (pack s p) := integral_prod _ hFp
    _ = _ := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun s => by
        change (∫ p : E, F (pack s p)) =
          phase (inner ℝ s t) * ∫ p : E, phase (inner ℝ p x) * q (pack s p)
        rw [← integral_const_mul]
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun p => by
          simp only [F, WithLp.prod_inner_apply, phase_add, mul_assoc]
          rfl

/-- Exact identification of the partial Fourier slice, without a
distribution-to-integral interchange or a new Fourier convention. -/
theorem actual_sliceMomentum (q : 𝓢(Box E,ℂ)) (x : E) :
    ((𝓕⁻ (timeSlice x (𝓕 q)) : 𝓢(ℝ,ℂ)) : ℝ → ℂ) = sliceMomentum q x := by
  have h : (𝓕 (sliceMomentum q x)) = ⇑(timeSlice x (𝓕 q)) := by
    funext t
    rw [timeSlice_apply, fourier_timeSlice]
  have hf : Integrable (𝓕 (sliceMomentum q x)) := by rw [h]; exact (timeSlice x (𝓕 q)).integrable
  have hi := (sliceMomentum_continuous q x).fourierInv_fourier_eq (sliceMomentum_integrable q x) hf
  rw [h] at hi
  rw [SchwartzMap.fourierInv_coe]
  exact hi

/-- Positive temporal Fourier support for every spatial slice implies joint
four-dimensional temporal-halfspace support; nothing about the 3 spatial
momentum signs is assumed. -/
theorem halfSpace_from_timeSlices {f : Box E → ℂ} (hf : Continuous f) (C : ℝ)
    (hC : ∀ z, ‖f z‖ ≤ C)
    (hs : ∀ (x : E) (g : 𝓢(ℝ,ℂ)), (∀ p ≥ 0, g p = 0) →
      (∫ t : ℝ, (𝓕 g) t * f (pack t x)) = 0)
    (q : 𝓢(Box E,ℂ)) (hq : ∀ z : Box E, 0 ≤ z.fst → q z = 0) :
    (∫ z : Box E, (𝓕 q) z * f z) = 0 := by
  let K : Box E → ℂ := fun z => (𝓕 q) z * f z
  have hK : Integrable K :=
    (𝓕 q).integrable.mul_bdd hf.aestronglyMeasurable (Filter.Eventually.of_forall hC)
  have hKp : Integrable (fun p : ℝ × E => K (pack p.1 p.2))
      ((volume : Measure ℝ).prod (volume : Measure E)) := by
    simpa only [pack, Measure.volume_eq_prod, Function.comp_def] using
      (WithLp.volume_preserving_toLp (U := ℝ) (V := E)).integrable_comp_of_integrable hK
  change (∫ z, K z) = 0
  calc
    _ = ∫ p : ℝ × E, K (pack p.1 p.2) := by
      simpa only [pack] using ((WithLp.volume_preserving_toLp (U := ℝ) (V := E)).integral_comp
        (MeasurableEquiv.toLp 2 (ℝ × E)).measurableEmbedding K).symm
    _ = ∫ x : E, ∫ t : ℝ, K (pack t x) := integral_prod_symm _ hKp
    _ = 0 := by
      have hzero (x : E) : (∫ t : ℝ, K (pack t x)) = 0 := by
        let g := 𝓕⁻ (timeSlice x (𝓕 q))
        have hg (p : ℝ) (hp : 0 ≤ p) : g p = 0 := by
          have he := congrFun (actual_sliceMomentum q x) p
          change g p = sliceMomentum q x p at he
          rw [he]
          have heq (y : E) : q (pack p y) = 0 := hq (pack p y) hp
          simp [sliceMomentum, heq]
        have he : (∫ t : ℝ, K (pack t x)) = ∫ t : ℝ, (𝓕 g) t * f (pack t x) := by
          apply integral_congr_ae
          exact Filter.Eventually.of_forall fun t => by
            simp only [g, fourier_fourierInv_eq, timeSlice_apply, K]
        rw [he]
        exact hs x g hg
      simp [hzero]

#print axioms halfSpace_from_timeSlices

end WightmanTemporalSliceProbe


namespace BorchersSchwartzProbe

open MeasureTheory FourierTransform
open scoped InnerProductSpace SchwartzMap FourierTransform ENNReal

open WightmanLightConeProbe
open WightmanTemporalSliceProbe

abbrev SpatialEuclidean := EuclideanSpace ℝ (Fin 3)
abbrev TimeSpatial := Box SpatialEuclidean

private def timeSpaceLinear : TimeSpatial ≃ₗ[ℝ] Euclidean4 where
  toFun z := point z.fst (fun i => z.snd i)
  invFun w := pack (w 0) (WithLp.toLp 2 (sp w))
  left_inv z := by
    change WithLp.toLp 2 (z.fst, WithLp.toLp 2 (fun i => z.snd i)) = z
    rfl
  right_inv w := point_decompose w
  map_add' x y := by
    ext i
    exact Fin.cases rfl (fun _ => rfl) i
  map_smul' c x := by
    ext i
    exact Fin.cases rfl (fun _ => rfl) i

private theorem timeSpace_inner (x y : TimeSpatial) :
    inner ℝ (timeSpaceLinear x) (timeSpaceLinear y) = inner ℝ x y := by
  rw [PiLp.inner_apply, WithLp.prod_inner_apply, PiLp.inner_apply, Fin.sum_univ_succ]
  rfl

private def timeSpace : TimeSpatial ≃ₗᵢ[ℝ] Euclidean4 where
  toLinearEquiv := timeSpaceLinear
  norm_map' := (timeSpaceLinear.toLinearMap.isometryOfInner timeSpace_inner).norm_map

@[simp] private theorem timeSpace_pack (t : ℝ) (x : SpatialEuclidean) :
    timeSpace (pack t x) = point t (fun i => x i) := rfl

@[simp] private theorem timeSpace_time (z : TimeSpatial) : timeSpace z 0 = z.fst := rfl

private theorem timeSpace_pack_add (t : ℝ) (x : SpatialEuclidean) :
    timeSpace (pack t x) = timeSpace (pack t 0) + timeSpace (pack 0 x) := by
  ext i
  refine Fin.cases ?_ (fun j => ?_) i
  · change t = t + 0
    simp
  · change x j = 0 + x j
    simp

private def spacetimePull (q : ST) : 𝓢(TimeSpatial,ℂ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ timeSpace.toContinuousLinearEquiv q

private theorem spacetimePull_apply (q : ST) (z : TimeSpatial) :
    spacetimePull q z = q (timeSpace z) := rfl

private theorem spacetimePull_fourier (q : ST) (z : TimeSpatial) :
    (𝓕 (spacetimePull q)) z = (𝓕 q) (timeSpace z) := by
  change 𝓕 (spacetimePull q : TimeSpatial → ℂ) z = 𝓕 (q : Euclidean4 → ℂ) (timeSpace z)
  rw [Real.fourier_eq', Real.fourier_eq']
  let F : Euclidean4 → ℂ :=
    fun w => Complex.exp (↑(-2*Real.pi*inner ℝ w (timeSpace z))*Complex.I) • q w
  change (∫ w : TimeSpatial, Complex.exp (↑(-2*Real.pi*inner ℝ w z)*Complex.I) •
    q (timeSpace w)) = ∫ w, F w
  calc
    _ = ∫ w : TimeSpatial, F (timeSpace w) := by
      simp only [F, timeSpace.inner_map_map]
    _ = _ := timeSpace.measurePreserving.integral_comp
      timeSpace.toHomeomorph.toMeasurableEquiv.measurableEmbedding F

private theorem realTranslation_add (t z : Euclidean4) :
    realTranslation (t+z) = realTranslation t * realTranslation z := by
  apply Subtype.ext
  exact AffineEquiv.constVAdd_add ℝ _ t z

private theorem temporal_coeff_slice {W : Family PUnit} (h : PositiveWightman W)
    (hW : WInvariant W) (x y : H h) (z : SpatialEuclidean) (t : ℝ) :
    translationCoeff h hW x y (timeSpace (pack t z)) =
      translationCoeff h hW x (poincareU h hW (realTranslation (timeSpace (pack 0 z))) y)
        (timeSpace (pack t 0)) := by
  unfold translationCoeff
  rw [timeSpace_pack_add t z, realTranslation_add, poincareU_mul]

/-- The only spectral input is positive time translation energy on the actual
Wightman Hilbert space. Fourier slicing plus Poincare covariance promotes it
to the full four-dimensional forward-cone spectrum condition. -/
theorem physical_forwardSpectrum_of_temporal {W : Family PUnit}
    (h : PositiveWightman W) (hW : WInvariant W)
    (hE : ∀ (x y : H h) (g : 𝓢(ℝ,ℂ)), (∀ p ≥ 0, g p = 0) →
      (∫ t : ℝ, (𝓕 g) t * translationCoeff h hW x y (point t 0)) = 0)
    (x y : H h) :
    Distribution.dsupport (fun q : ST =>
      (𝓕 (embeddedCoeff (translationCoeff h hW x y) (translationCoeff_memLp h hW x y))) q) ⊆
        forwardCone := by
  apply physical_forwardSpectrum h hW _ x y
  intro a b q hq
  let f := translationCoeff h hW a b
  have hfc : Continuous f :=
    (innerSL ℂ a).continuous.comp (realTranslations_stronglyContinuous h hW b)
  have hfB : ∀ w : Euclidean4, ‖f w‖ ≤ ‖a‖*‖b‖ := fun w =>
    (norm_inner_le_norm a _).trans_eq
      (congrArg (‖a‖ * ·) ((poincareU h hW (realTranslation w)).norm_map b))
  have hS (z : TimeSpatial) (hz : 0 ≤ z.fst) : spacetimePull q z = 0 := by
    rw [spacetimePull_apply]
    apply image_eq_zero_of_notMem_tsupport
    intro hs
    have hnot := hq hs
    exact hnot (show 0 ≤ timeSpace z 0 by rw [timeSpace_time]; exact hz)
  have hSlices (z : SpatialEuclidean) (g : 𝓢(ℝ,ℂ)) (hg : ∀ p ≥ 0, g p = 0) :
      (∫ t : ℝ, (𝓕 g) t * (f ∘ timeSpace) (pack t z)) = 0 := by
    change (∫ t : ℝ, (𝓕 g) t * translationCoeff h hW a b (timeSpace (pack t z))) = 0
    simp_rw [temporal_coeff_slice h hW a b z]
    exact hE a (poincareU h hW (realTranslation (timeSpace (pack 0 z))) b) g hg
  have hz := halfSpace_from_timeSlices (hfc.comp timeSpace.continuous)
    (‖a‖*‖b‖) (fun z => hfB (timeSpace z)) hSlices (spacetimePull q) hS
  simp_rw [spacetimePull_fourier] at hz
  change (∫ z : TimeSpatial, (𝓕 q) (timeSpace z) * f (timeSpace z)) = 0 at hz
  let g : Euclidean4 → ℂ := fun w => (𝓕 q) w * f w
  have he := timeSpace.measurePreserving.integral_comp
    timeSpace.toHomeomorph.toMeasurableEquiv.measurableEmbedding g
  exact he.symm.trans hz

#print axioms physical_forwardSpectrum_of_temporal

open OSWPointJetsComplex

theorem actualTimeVector_point (s : ℝ) : point s 0=timeVector s := by
  ext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [point,timeVector,EuclideanSpace.single]
  · simp [point,timeVector,EuclideanSpace.single]

/-- Once scalar Poincare covariance has been proved for the same
Wick boundary, its actual reconstructed translation group has the
full forward-cone spectrum. The OS Hilbert embedding below uses the
closed image of the Borchers vectors and does not assume that those
vectors are dense in the *entire* Euclidean completion. -/
theorem actual_Wick_forwardSpectrum_of_covariance {OSHilbert : Type*} [NormedAddCommGroup OSHilbert]
    [InnerProductSpace ℂ OSHilbert] [CompleteSpace OSHilbert]
    {W : ScalarFamily} (G : ActualWickBorchersGram OSHilbert W)
    (h : PositiveWightman W) (hW : WInvariant W) (x y : H h) :
    Distribution.dsupport (fun q : ST =>
      (𝓕 (embeddedCoeff (translationCoeff h hW x y) (translationCoeff_memLp h hW x y))) q) ⊆
        forwardCone := by
  obtain ⟨J,_,hU⟩ := actualWick_timeEmbedding G h hW
  apply physical_forwardSpectrum_of_temporal h hW ?_ x y
  intro a b g hg
  have hf (s : ℝ) : translationCoeff h hW a b (point s 0)=inner ℂ (J a) (G.timeAction s (J b)) := by
    rw [actualTimeVector_point]
    unfold translationCoeff
    rw [←J.inner_map_map a (poincareU h hW (realTranslation (timeVector s)) b),hU]
  simp_rw [hf]
  exact G.positive_time_energy (J a) (J b) g hg

#print axioms actual_Wick_forwardSpectrum_of_covariance

end BorchersSchwartzProbe



namespace BorchersSchwartzProbe

open WightmanLightConeProbe
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
open scoped SchwartzMap

private def linearPull (n : ℕ) (L : Euclidean4 ≃ₗ[ℝ] Euclidean4) : Test n →L[ℂ] Test n :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    (ContinuousLinearEquiv.piCongrRight (fun _ : Fin n => L.toContinuousLinearEquiv))

private theorem linearPull_trans (n : ℕ) (L M : Euclidean4≃ₗ[ℝ]Euclidean4) (f : Test n) :
    linearPull n (L.trans M) f=linearPull n L (linearPull n M f) := by
  ext X
  rfl

private theorem linearPull_spatial (n : ℕ) (R : Euclidean4≃ₗᵢ[ℝ]Euclidean4) (f : Test n) :
    linearPull n R.toLinearEquiv f=rotateTest n R f := by
  ext X
  rfl

/-- The affine proper orthochronous Poincaré group is exhausted by the
actual translations, proper spatial rotations, and boosted rapidity
curves, so invariance under those three operations proves R1 on the
original family, not on an auxiliary representation. -/
theorem WInvariant_of_actual_rigid_and_boost {W : Family PUnit}
    (hT : ∀ n (f : Test n) (a : Euclidean4),
      W n (fun _=>PUnit.unit) (translationTest n a f)=W n (fun _=>PUnit.unit) f)
    (hR : ∀ (R : Euclidean4≃ₗᵢ[ℝ]Euclidean4),
      LinearMap.det R.toLinearEquiv.toLinearMap=1 → (∀ x : Euclidean4,R x 0=x 0) →
      ∀ n (f : Test n), W n (fun _=>PUnit.unit) (rotateTest n R f)=W n (fun _=>PUnit.unit) f)
    (hB : ∀ (u : Spatial) (hu : dot u u=1) (s : ℝ) n (f : Test n),
      W n (fun _=>PUnit.unit) (linearPull n (boost u hu (Real.exp s) (Real.exp_pos s).ne') f)=
        W n (fun _=>PUnit.unit) f) :
    WInvariant W := by
  intro g n f
  let L : Euclidean4≃ₗ[ℝ]Euclidean4 := g.val.symm.linear
  have hG := (g⁻¹ : ProperPoincare).property
  change LinearEquiv.det L=1 ∧
    (∀ x,intervalSquare (L x)=intervalSquare x) ∧ (∀ x,L x∈forwardCone ↔ x∈forwardCone) at hG
  have hd : LinearMap.det L.toLinearMap=1 := by
    simpa only [LinearEquiv.coe_det,Units.val_one] using congrArg (fun z : ℝˣ=>(z:ℝ)) hG.1
  obtain ⟨u,hu,s,R,hRdet,hRt,hRB⟩ :=
    OSWProperLorentzGeneration.decompose_proper_lorentz L hd hG.2.1 hG.2.2
  change W n (fun _=>PUnit.unit) (linearPull n L (translationTest n (g.val.symm 0) f))=_
  rw [hRB,linearPull_trans,linearPull_spatial,hR R hRdet hRt,hB u hu s,hT]

#print axioms WInvariant_of_actual_rigid_and_boost
end BorchersSchwartzProbe



namespace BorchersSchwartzProbe

open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut.Wick
open OSWPointJetsComplex OSWAbsoluteNormalization OSWActualTemporalBoundary OSWActualRealRotation WightmanTemporalSliceProbe WightmanLightConeProbe
open scoped Topology SchwartzMap FourierTransform

/-- The same genuine all-arity absolute Wick boundary is normalized,
positive, proper-orthochronous Poincare covariant and has the joint
forward cone spectrum. No covariance or spectral hypothesis on W is
assumed; both are derived from the original corrected scalar OS input. -/
theorem corrected_OSII_actual_R0_R1_R2_R5 {F : ScalarFamily} (h : CorrectedScalarOSAxioms F) :
    ∃ (K : TemperedSchwingerTimeTube F) (W : ScalarFamily)
      (hPos : PositiveWightman W) (hInv : WInvariant W),
        IsAbsoluteWickBoundary K W ∧ ∀ x y : H hPos,
          Distribution.dsupport (fun q : ST =>
            (𝓕 (embeddedCoeff (translationCoeff hPos hInv x y)
              (translationCoeff_memLp hPos hInv x y))) q) ⊆ forwardCone := by
  obtain ⟨K,hHol,hTrace⟩ := corrected_OSII_tempered_time_tube_with_real_trace h.analyticInput
  obtain ⟨V⟩ := actual_native_whole_time_states h.analyticInput K hHol hTrace
  obtain ⟨W,hW,⟨G⟩⟩ := actual_Wick_borchers_gram h V hTrace
  let hPos : PositiveWightman W := positiveWightman_of_grade_gram W G.q G.hermitian G.vacuum_values G.gram
  have hInv : WInvariant W := by
    apply WInvariant_of_actual_rigid_and_boost
      (actual_absolute_Wick_translationInvariant hW)
      (fun R hR hFix => actual_absolute_Wick_spatialRotation h K hTrace hW R hR hFix)
    intro u hu s n f
    exact OSWFiniteBoost.actual_Wick_boundary_finite_boost h K hTrace hW u hu s f
  exact ⟨K,W,hPos,hInv,hW,actual_Wick_forwardSpectrum_of_covariance G hPos hInv⟩

#print axioms corrected_OSII_actual_R0_R1_R2_R5
end BorchersSchwartzProbe


open Set Filter MeasureTheory Complex
open scoped Topology NNReal SchwartzMap InnerProductSpace FourierTransform
open TruthMines.Core.OperatorTheory.OsterwalderSchrader
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut.Wick
open OSWPointJetsComplex OSWAbsoluteNormalization OSWActualTemporalBoundary OSWActualRealRotation
open OSWIntrinsicSpatial OSWIntrinsicSpatialRealTime OSWNativeSpatial

namespace OSWNativeWickCluster

private theorem spatialWord_vacuum {L : Type*} (a : Euclidean4) (ha : a 0=0) :
    spatialWord a ha (vacuumWord L)=vacuumWord L := by
  have e : translationTest 0 a vacuumTest=vacuumTest := by
    ext X
    rw [translationTest_apply,vacuumTest_apply,vacuumTest_apply]
  have H {f g : Test 0} {hf : PositiveOrdered f} {hg : PositiveOrdered g} (hfg : f=g) :
      PositiveWord.mk 0 (Fin.elim0 : Fin 0→L) f hf=PositiveWord.mk 0 Fin.elim0 g hg := by
    subst g
    rfl
  exact H e

private theorem intrinsicSpatial_vacuum {L : Type*} {F : Family L} (d : ReflectedOSTimeData F)
    (a : Euclidean4) (ha : a 0=0) :
    intrinsicSpatial d a ha (intrinsicVacuum d)=intrinsicVacuum d := by
  change intrinsicSpatial d a ha
      (FormDomain.quantize (schwingerForm F d.reflected) (wordPolynomial (vacuumWord L)))=
    FormDomain.quantize (schwingerForm F d.reflected) (wordPolynomial (vacuumWord L))
  rw [intrinsicSpatial_q]
  simp only [wordPolynomial,spatialPolynomial,realizePolynomial_single,one_smul,spatialWord_vacuum]

/-- On the actual real-trace tube, the same absolute boundary admits
a normalized positive OS Gram whose spatial translations have the
original E4 limit, expressed as clustering on the Wick distributions. -/
theorem actual_Wick_continuum_spatial_cluster {F : ScalarFamily} (h : CorrectedScalarOSAxioms F)
    (K : TemperedSchwingerTimeTube F)
    (hHol : ∀ k x, AnalyticOnNhd ℂ (fun z => K.eval k z x) (positiveProductTube k))
    (hTrace : ∀ k x t,(∀ i,0<t i) → K.eval k (OSWPhysicalChartGlue.realPoint t) x=actualRealSchwinger h.analyticInput t x) :
    ∃ W : ScalarFamily, IsAbsoluteWickBoundary K W ∧
      ∃ G : ActualWickBorchersGram (Hilb h.reflectedTimeData) W,
        G.timeAction=intrinsicPhysicalTime h.reflectedTimeData ∧ ActualSpatialWightmanCluster W := by
  obtain ⟨V,U,hMask,hReal⟩ := actual_native_whole_time_states_with_mask_trace h.analyticInput K hHol hTrace
  obtain ⟨W,hW,G,hTime,hVac,hTr⟩ := actual_Wick_borchers_gram_with_transport h V hTrace
  let d := h.reflectedTimeData
  let S (a : Euclidean4) (ha : a 0=0) := intrinsicSpatial d a ha
  have hS (a : Euclidean4) (ha : a 0=0) (n : ℕ) (f : Test n) :
      G.q n (translationTest n a f)=S a ha (G.q n f) := by
    apply hTr a _ (intrinsicSpatial_vacuum d a ha)
    intro m e he X
    exact physicalSpacetimePacket_spatial_shift h V a ha _
      (intrinsicSpatial_commutes_physical d a ha)
      (fun m e he p z hz => actual_native_spatial_covariance h V U hMask hReal a ha e he p hz)
      m e he X
  refine ⟨W,hW,G,hTime,actual_Wick_spatial_cluster_from_gram h G hVac S hS ?_⟩
  intro a ha hne x y
  exact intrinsicSpatial_E4_weak h a ha hne x y

#print axioms actual_Wick_continuum_spatial_cluster
end OSWNativeWickCluster


namespace BorchersSchwartzProbe
open WightmanLightConeProbe OSWNativeWickCluster

/-- The genuine corrected scalar Wick boundary jointly satisfies R0,
R1, R2, physical spatial R4 and the full forward spectral R5.
Local commutativity is a separate, still necessary assertion. -/
theorem corrected_OSII_actual_R0_R1_R2_R4_R5 {F : ScalarFamily} (h : CorrectedScalarOSAxioms F) :
    ∃ (K : TemperedSchwingerTimeTube F) (W : ScalarFamily)
      (hPos : PositiveWightman W) (hInv : WInvariant W),
        IsAbsoluteWickBoundary K W ∧ ActualSpatialWightmanCluster W ∧ ∀ x y : H hPos,
          Distribution.dsupport (fun q : WightmanLightConeProbe.ST =>
            (𝓕 (embeddedCoeff (translationCoeff hPos hInv x y)
              (translationCoeff_memLp hPos hInv x y))) q) ⊆ forwardCone := by
  obtain ⟨K,hAnalytic,hTrace⟩ := corrected_OSII_tempered_time_tube_with_real_trace h.analyticInput
  obtain ⟨W,hW,G,_,hClu⟩ := actual_Wick_continuum_spatial_cluster h K hAnalytic hTrace
  let hPos : PositiveWightman W := positiveWightman_of_grade_gram W G.q G.hermitian G.vacuum_values G.gram
  have hInv : WInvariant W := by
    apply WInvariant_of_actual_rigid_and_boost
      (actual_absolute_Wick_translationInvariant hW)
      (fun R hR hFix => actual_absolute_Wick_spatialRotation h K hTrace hW R hR hFix)
    intro u hu s n f
    exact OSWFiniteBoost.actual_Wick_boundary_finite_boost h K hTrace hW u hu s f
  exact ⟨K,W,hPos,hInv,hW,hClu,actual_Wick_forwardSpectrum_of_covariance G hPos hInv⟩

#print axioms corrected_OSII_actual_R0_R1_R2_R4_R5
end BorchersSchwartzProbe
