module

public import TruthMines.HodgeChernLifting.Coefficients
import Mathlib.Tactic.Abel

/-!
# Relative Maurer–Cartan equations in a transverse chart

At a solution with a lifted tangent frame we separate the transverse
linear terms and the pure tangent quadrics. Every other term belongs
to the product of the maximal ideal with the transverse ideal.
-/

@[expose] public section
noncomputable section

namespace TruthMines.HodgeChernLifting.Frame

open IsLocalRing TensorProduct

variable {A U W ι κ : Type*} [CommRing A]
  [AddCommGroup U] [Module A U] [AddCommGroup W] [Module A W]
  (C : Frame A U W ι)

/-- Linear term at a point. -/
def linearAt (x : U) : U →ₗ[A] W := C.d + C.bracket x

theorem linearAt_apply (x u : U) :
    C.linearAt x u = C.d u + (C.prod x u + C.prod u x) := rfl

variable [Fintype ι] [Fintype κ]

/-- The transverse differential and the second-order tangent products.
Indexing the latter by unordered pairs removes the skew kernel. -/
def columns (x : U) (w : ι → U) (h : κ → U) : ((κ ⊕ Sym2 ι) → A) →ₗ[A] W where
  toFun a := (∑ p, a (.inl p) • C.linearAt x (h p)) +
    ∑ i, ∑ j, a (.inr s(i,j)) • C.prod (w i) (w j)
  map_add' a b := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]; abel
  map_smul' a b := by simp [smul_add, Finset.smul_sum, mul_smul]

variable (B : Type*) [CommRing B] [Algebra A B]

/-- Scalar extension of the actual bilinear product. -/
def productOver : B ⊗[A] U →ₗ[B] B ⊗[A] U →ₗ[B] B ⊗[A] W :=
  LinearMap.liftBaseChange B ((LinearMap.baseChangeHom A B U W).comp C.prod)

/-- The curvature in a test algebra. -/
def curvature (z : B ⊗[A] U) : B ⊗[A] W :=
  (1 : B) ⊗ₜ[A] C.f + C.d.baseChange B z + C.productOver B z z

variable {B}

omit [Fintype ι] in
theorem productOver_tmul (r t : B) (u v : U) :
    C.productOver B (r ⊗ₜ[A] u) (t ⊗ₜ[A] v) = (r*t) ⊗ₜ[A] C.prod u v := by
  simp only [productOver, LinearMap.liftBaseChange_tmul, LinearMap.comp_apply,
    LinearMap.baseChangeHom_apply, LinearMap.smul_apply, LinearMap.baseChange_tmul,
    smul_tmul', smul_eq_mul]

/-- Coordinates in the chart centred at x, with tangent columns w and
transverse columns h. -/
def point (A : Type*) [CommRing A] [Module A U] [Algebra A B]
    (x : U) (w : ι → U) (h : κ → U) (t : ι → B) (y : κ → B) : B ⊗[A] U :=
  (1 : B) ⊗ₜ[A] x + (∑ i, t i ⊗ₜ[A] w i) + ∑ p, y p ⊗ₜ[A] h p

/-- The coefficients whose ideal is to be determined. -/
def parameters (t : ι → B) (y : κ → B) : (κ ⊕ Sym2 ι) → B :=
  Sum.elim y (Sym2.lift ⟨fun i j => t i * t j, fun i j => mul_comm (t i) (t j)⟩)

variable [DecidableEq ι] [DecidableEq κ]

private theorem principal (x : U) (w : ι → U) (h : κ → U) (t : ι → B) (y : κ → B) :
    (∑ d, parameters t y d ⊗ₜ[A] C.columns x w h (basisVec A d)) =
      (∑ p, y p ⊗ₜ[A] C.linearAt x (h p)) +
      ∑ i, ∑ j, (t i*t j) ⊗ₜ[A] C.prod (w i) (w j) := by
  simp only [columns, LinearMap.coe_mk, AddHom.coe_mk, tmul_add, Finset.sum_add_distrib,
    tmul_sum]
  congr 1
  · rw [Finset.sum_comm]
    simp [basisVec, parameters, ite_smul, apply_ite (TensorProduct.tmul A _)]
  · rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
    simp [basisVec, parameters, ite_smul, apply_ite (TensorProduct.tmul A _)]

/-- The terms left after imposing the principal equations. -/
private def mixed (w : ι → U) (h : κ → U) (t : ι → B) (y : κ → B) : B ⊗[A] W :=
  let u := ∑ i, t i ⊗ₜ[A] w i
  let v := ∑ p, y p ⊗ₜ[A] h p
  C.productOver B u v + C.productOver B v u + C.productOver B v v

omit [Fintype ι] [DecidableEq ι] [DecidableEq κ] in
private theorem linear_expansion (x : U) (u : κ → U) (a : κ → B) :
    C.d.baseChange B (∑ p, a p ⊗ₜ[A] u p) +
      (C.productOver B ((1 : B) ⊗ₜ[A] x) (∑ p, a p ⊗ₜ[A] u p) +
       C.productOver B (∑ p, a p ⊗ₜ[A] u p) ((1 : B) ⊗ₜ[A] x)) =
      ∑ p, a p ⊗ₜ[A] C.linearAt x (u p) := by
  simp only [linearAt_apply, tmul_add, Finset.sum_add_distrib, map_sum,
    LinearMap.sum_apply, LinearMap.baseChange_tmul, productOver_tmul, one_mul, mul_one]

private theorem expansion (x : U) (w : ι → U) (h : κ → U)
    (hf : C.f + C.d x + C.prod x x = 0) (hw : ∀ i, C.linearAt x (w i) = 0)
    (t : ι → B) (y : κ → B) :
    C.curvature B (point A x w h t y) =
      (∑ d, parameters t y d ⊗ₜ[A] C.columns x w h (basisVec A d)) + C.mixed w h t y := by
  have e₁ := C.linear_expansion x w t
  simp only [hw, tmul_zero, Finset.sum_const_zero] at e₁
  have e₂ := C.linear_expansion x h y
  have e₀ : (1 : B) ⊗ₜ[A] C.f + C.d.baseChange B ((1 : B) ⊗ₜ[A] x) +
      C.productOver B ((1 : B) ⊗ₜ[A] x) ((1 : B) ⊗ₜ[A] x) = 0 := by
    rw [LinearMap.baseChange_tmul, productOver_tmul, one_mul, ← tmul_add, ← tmul_add,
      hf, tmul_zero]
  have eq : C.productOver B (∑ i, t i ⊗ₜ[A] w i) (∑ i, t i ⊗ₜ[A] w i) =
      ∑ i, ∑ j, (t i*t j) ⊗ₜ[A] C.prod (w i) (w j) := by
    simp only [map_sum, LinearMap.sum_apply, productOver_tmul]
    exact Finset.sum_comm
  rw [C.principal, ← e₂, ← eq]
  unfold curvature point mixed
  simp only [map_add, LinearMap.add_apply]
  conv_rhs =>
    rw [← zero_add (_ + _), ← e₁, ← zero_add (_ + _), ← e₀]
  abel

omit [DecidableEq ι] [DecidableEq κ] in
private theorem sum_thick (a : κ → B) (h : κ → U)
    (I : Ideal B) (ha : ∀ p, a p ∈ I) :
    (∑ p, a p ⊗ₜ[A] h p) ∈ thick (B ⊗[A] U) I :=
  Submodule.sum_mem _ fun p _ => by
    simpa only [smul_tmul', smul_eq_mul, mul_one] using
      (Submodule.smul_mem_smul (ha p) (show (1 : B) ⊗ₜ[A] h p ∈
        (⊤ : Submodule B (B ⊗[A] U)) from Submodule.mem_top))

variable [IsLocalRing B]

omit [DecidableEq ι] [DecidableEq κ] in
private theorem mixed_thick (w : ι → U) (h : κ → U) (t : ι → B) (y : κ → B)
    (ht : ∀ i, t i ∈ maximalIdeal B) (hy : ∀ p, y p ∈ maximalIdeal B) :
    C.mixed w h t y ∈ thick (B ⊗[A] W)
      (Ideal.span (Set.range (parameters t y)) * maximalIdeal B) := by
  let I := Ideal.span (Set.range (parameters t y))
  have hI (p : κ) : y p ∈ I := Ideal.subset_span ⟨.inl p,rfl⟩
  have ha := sum_thick (A := A) y h I hI
  have hb := sum_thick (A := A) t w _ ht
  exact Submodule.add_mem _ (Submodule.add_mem _
    (thick_bilinear (C.productOver B).flip ha hb) (thick_bilinear (C.productOver B) ha hb))
    (thick_bilinear (C.productOver B) ha (sum_thick y h _ hy))

variable {K : Type*} [IsLocalRing A] [Field K] [Algebra K A]
  [IsLocalHom (algebraMap A B)]

/-- Pointwise normal form over every local test algebra, conditional only
on a simultaneous solution and central independence of the columns. -/
theorem curvature_iff (ρ : A →ₐ[K] K)
    (hρ : ∀ a, ρ a = 0 ↔ a ∈ maximalIdeal A) (hs : SeparatesReduction A W)
    (x : U) (w : ι → U) (h : κ → U)
    (hf : C.f + C.d x + C.prod x x = 0) (hw : ∀ i, C.linearAt x (w i) = 0)
    (hi : ∀ a, C.columns x w h a ∈ thick W (maximalIdeal A) → ∀ i, a i ∈ maximalIdeal A)
    (t : ι → B) (y : κ → B) (ht : ∀ i, t i ∈ maximalIdeal B) (hy : ∀ p, y p ∈ maximalIdeal B) :
    C.curvature B (point A x w h t y) = 0 ↔ y = 0 ∧ ∀ i j, t i * t j = 0 := by
  rw [C.expansion x w h hf hw, C.principal]
  constructor
  · intro he
    have hz := C.mixed_thick w h t y ht hy
    rw [← C.principal] at he
    have e := detect_coefficients ρ hρ hs _ hi (parameters t y) (by
      rw [eq_neg_of_add_eq_zero_left he]
      exact Submodule.neg_mem _ hz)
    exact ⟨funext fun p => e (.inl p), fun i j => e (.inr s(i,j))⟩
  · rintro ⟨rfl,he⟩
    simp [mixed, he]

end TruthMines.HodgeChernLifting.Frame
