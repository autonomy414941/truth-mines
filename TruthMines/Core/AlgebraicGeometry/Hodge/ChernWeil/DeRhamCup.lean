module

public import TruthMines.Core.AlgebraicGeometry.Hodge.ChernWeil.DeRham
public import TruthMines.Core.AlgebraicGeometry.Hodge.ChernWeil.WedgeLeibniz
import Mathlib.Tactic.Abel

/-!
# The de Rham cup product

The true exterior wedge respects closed and exact forms by the
graded Leibniz rule, so it defines a product on smooth de Rham
cohomology. Its degree transports, associativity and graded
commutativity all come from the same geometric wedge.
-/

namespace TruthMines.Core.AlgebraicGeometry.Hodge

open TorusHodgeRiemann
open scoped ContDiff Manifold

noncomputable section

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [FiniteDimensional ℝ E]

@[simp] private theorem wedge_zero {k l : ℕ} (a : SmoothForm E M k) :
    a.wedge (0 : SmoothForm E M l) = 0 := (SmoothForm.wedgeFixedLeft a).map_zero

@[simp] private theorem zero_wedge {k l : ℕ} (b : SmoothForm E M l) :
    (0 : SmoothForm E M k).wedge b = 0 := (SmoothForm.wedgeFixedRight b).map_zero

omit [FiniteDimensional ℝ E] in
private theorem cast_smoothForm_zero {k l : ℕ} (h : k = l) :
    cast (congrArg (SmoothForm E M) h) (0 : SmoothForm E M k) = 0 := by
  cases h
  rfl

variable [IsManifold 𝓘(ℝ, E) ∞ M]

private abbrev Closed (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] (k : ℕ) :=
  ↥(closedForms (E := E) (M := M) k)

local instance (k : ℕ) : AddCommGroup (Closed E M k) :=
  Submodule.addCommGroup (R := ℝ) (M := SmoothForm E M k)
    (closedForms (E := E) (M := M) k)

omit [FiniteDimensional ℝ E] in
private theorem derivative_closed {k : ℕ} (a : Closed E M k) :
    a.val.exteriorDerivative = 0 :=
  LinearMap.mem_ker.mp a.property

/-- The wedge of two closed forms is closed. -/
public def closedWedge {k l : ℕ} (a : ↥(closedForms (E := E) (M := M) k))
    (b : ↥(closedForms (E := E) (M := M) l)) : ↥(closedForms (E := E) (M := M) (k + l)) :=
  ⟨a.val.wedge b.val, LinearMap.mem_ker.mpr (by
    change (a.val.wedge b.val).exteriorDerivative = 0
    rw [SmoothForm.exteriorDerivative_wedge, derivative_closed a, derivative_closed b,
      zero_wedge, wedge_zero, cast_smoothForm_zero (Nat.add_right_comm k 1 l),
      cast_smoothForm_zero (Nat.add_assoc k l 1).symm, smul_zero, add_zero])⟩

/-- The form underlying a closed wedge is the geometric wedge of its representatives. -/
@[simp] public theorem closedWedge_val {k l : ℕ} (a : ↥(closedForms (E := E) (M := M) k))
    (b : ↥(closedForms (E := E) (M := M) l)) :
    (closedWedge a b).val = a.val.wedge b.val := by
  simp [closedWedge]

private theorem closedWedge_sub_left {k l : ℕ} (a a' : Closed E M k) (b : Closed E M l) :
    closedWedge (a - a') b = closedWedge a b - closedWedge a' b := by
  apply Subtype.ext
  let F := SmoothForm.wedgeFixedRight (k := k) b.val
  change F (a.val - a'.val) = F a.val - F a'.val
  exact _root_.map_sub F a.val a'.val

private theorem closedWedge_sub_right {k l : ℕ} (a : Closed E M k) (b b' : Closed E M l) :
    closedWedge a (b - b') = closedWedge a b - closedWedge a b' := by
  apply Subtype.ext
  let F := SmoothForm.wedgeFixedLeft (l := l) a.val
  change F (b.val - b'.val) = F b.val - F b'.val
  exact _root_.map_sub F b.val b'.val

omit [FiniteDimensional ℝ E] in
/-- Reindexing a closed degree transports its underlying smooth form. -/
public theorem cast_closedForm_val {k l : ℕ} (h : k = l)
    (a : ↥(closedForms (E := E) (M := M) k)) :
    ((cast (congrArg (fun j => ↥(closedForms (E := E) (M := M) j)) h) a) :
      ↥(closedForms (E := E) (M := M) l)).val =
      cast (congrArg (SmoothForm E M) h) a.val := by
  cases h
  rfl

omit [FiniteDimensional ℝ E] in
private theorem cast_mem_exactForms {k l : ℕ} (h : k = l) (a : Closed E M k) :
    cast (congrArg (Closed E M) h) a ∈ exactForms (E := E) (M := M) l ↔
      a ∈ exactForms (E := E) (M := M) k := by
  cases h
  rfl

private theorem closedWedge_exact_left {k l : ℕ} (a : Closed E M k) (b : Closed E M l)
    (ha : a ∈ exactForms (E := E) (M := M) k) :
    closedWedge a b ∈ exactForms (E := E) (M := M) (k + l) := by
  cases k with
  | zero =>
    have ha0 : a = 0 := by simpa only [exactForms, Submodule.mem_bot] using ha
    rw [ha0, show closedWedge (0 : Closed E M 0) b = 0 by
      apply Subtype.ext
      exact zero_wedge b.val]
    exact (exactForms _).zero_mem
  | succ k =>
    obtain ⟨u, hu⟩ := ha
    have heq : u.exteriorDerivative = a.val := congrArg Subtype.val hu
    let q : (k + 1) + l = (k + l) + 1 := Nat.add_right_comm k 1 l
    have hd : (u.wedge b.val).exteriorDerivative =
        cast (congrArg (SmoothForm E M) q) (a.val.wedge b.val) := by
      rw [SmoothForm.exteriorDerivative_wedge, derivative_closed b, heq, wedge_zero,
        cast_smoothForm_zero (Nat.add_assoc k l 1).symm, smul_zero, add_zero]
    apply (cast_mem_exactForms q (closedWedge a b)).mp
    refine ⟨u.wedge b.val, ?_⟩
    apply Subtype.ext
    rw [cast_closedForm_val q]
    exact hd

private theorem closedWedge_swap {k l : ℕ} (a : Closed E M k) (b : Closed E M l) :
    cast (congrArg (Closed E M) (Nat.add_comm l k)) (closedWedge b a) =
      ((-1 : ℝ) ^ (k * l)) • closedWedge a b := by
  apply Subtype.ext
  rw [cast_closedForm_val (Nat.add_comm l k)]
  exact SmoothForm.wedge_swap a.val b.val

private theorem closedWedge_exact_right {k l : ℕ} (a : Closed E M k) (b : Closed E M l)
    (hb : b ∈ exactForms (E := E) (M := M) l) :
    closedWedge a b ∈ exactForms (E := E) (M := M) (k + l) := by
  let q : k + l = l + k := Nat.add_comm k l
  apply (cast_mem_exactForms q (closedWedge a b)).mp
  rw [closedWedge_swap b a]
  exact (exactForms (l + k)).smul_mem _ (closedWedge_exact_left b a hb)

/-- The exterior cup product on the actual quotient by exact forms. -/
public def deRhamCup {k l : ℕ} (a : SmoothDeRhamCohomology (E := E) (M := M) k)
    (b : SmoothDeRhamCohomology (E := E) (M := M) l) :
    SmoothDeRhamCohomology (E := E) (M := M) (k + l) :=
  Quotient.liftOn₂ a b (fun x y => deRhamClass (closedWedge x y)) (by
    intro x y x' y' hx hy
    have hx' := (deRhamClass_eq_iff x x').mp (Quotient.sound hx)
    have hy' := (deRhamClass_eq_iff y y').mp (Quotient.sound hy)
    apply (deRhamClass_eq_iff _ _).mpr
    rw [show closedWedge x y - closedWedge x' y' =
          closedWedge (x - x') y + closedWedge x' (y - y') by
      rw [closedWedge_sub_left, closedWedge_sub_right]
      abel]
    exact (exactForms (k + l)).add_mem (closedWedge_exact_left _ _ hx')
      (closedWedge_exact_right _ _ hy'))

/-- Cup multiplication is represented by the genuine exterior wedge. -/
public theorem deRhamCup_class {k l : ℕ} (a : ↥(closedForms (E := E) (M := M) k))
    (b : ↥(closedForms (E := E) (M := M) l)) :
    deRhamCup (deRhamClass a) (deRhamClass b) = deRhamClass (closedWedge a b) := by
  simp [deRhamCup, deRhamClass, Submodule.Quotient.mk]

omit [FiniteDimensional ℝ E] in
/-- Transport of the degree of a de Rham class is transport of its closed representative. -/
public theorem cast_deRhamClass {k l : ℕ} (h : k = l) (a : ↥(closedForms (E := E) (M := M) k)) :
    cast (congrArg (SmoothDeRhamCohomology (E := E) (M := M)) h) (deRhamClass a) =
      deRhamClass (cast (congrArg (fun j => ↥(closedForms (E := E) (M := M) j)) h) a) := by
  cases h
  rfl

private theorem closedWedge_assoc {k l m : ℕ} (a : Closed E M k) (b : Closed E M l)
    (c : Closed E M m) :
    cast (congrArg (Closed E M) (Nat.add_assoc k l m)) (closedWedge (closedWedge a b) c) =
      closedWedge a (closedWedge b c) := by
  apply Subtype.ext
  rw [cast_closedForm_val (Nat.add_assoc k l m)]
  exact SmoothForm.wedge_assoc a.val b.val c.val

/-- Cup multiplication is associative with the canonical reindexing of degrees. -/
public theorem deRhamCup_assoc {k l m : ℕ}
    (a : SmoothDeRhamCohomology (E := E) (M := M) k)
    (b : SmoothDeRhamCohomology (E := E) (M := M) l)
    (c : SmoothDeRhamCohomology (E := E) (M := M) m) :
    cast (congrArg (SmoothDeRhamCohomology (E := E) (M := M)) (Nat.add_assoc k l m))
      (deRhamCup (deRhamCup a b) c) = deRhamCup a (deRhamCup b c) := by
  refine Quotient.inductionOn₃ a b c (fun x y z => ?_)
  change cast (congrArg (SmoothDeRhamCohomology (E := E) (M := M)) (Nat.add_assoc k l m))
    (deRhamCup (deRhamCup (deRhamClass x) (deRhamClass y)) (deRhamClass z)) =
      deRhamCup (deRhamClass x) (deRhamCup (deRhamClass y) (deRhamClass z))
  simp only [deRhamCup_class, cast_deRhamClass (Nat.add_assoc k l m), closedWedge_assoc]


/-- Graded commutativity of the genuine de Rham cup product. -/
public theorem deRhamCup_swap {k l : ℕ}
    (a : SmoothDeRhamCohomology (E := E) (M := M) k)
    (b : SmoothDeRhamCohomology (E := E) (M := M) l) :
    cast (congrArg (SmoothDeRhamCohomology (E := E) (M := M)) (Nat.add_comm l k))
      (deRhamCup b a) = ((-1 : ℝ) ^ (k * l)) • deRhamCup a b := by
  refine Quotient.inductionOn₂ a b (fun x y => ?_)
  change cast (congrArg (SmoothDeRhamCohomology (E := E) (M := M)) (Nat.add_comm l k))
    (deRhamCup (deRhamClass y) (deRhamClass x)) =
      ((-1 : ℝ) ^ (k * l)) • deRhamCup (deRhamClass x) (deRhamClass y)
  rw [deRhamCup_class, deRhamCup_class, cast_deRhamClass (Nat.add_comm l k), closedWedge_swap]
  exact Submodule.Quotient.mk_smul (p := exactForms (E := E) (M := M) (k + l))
    ((-1 : ℝ) ^ (k * l)) (closedWedge x y)

/-- A degree-zero covector multiplies a covector by its scalar value. -/
public theorem wedgeCovector_degreeZero_eval {F : Type*} [TopologicalSpace F]
    [AddCommGroup F] [Module ℝ F] {k : ℕ}
    (a : F [⋀^Fin 0]→L[ℝ] ℂ) (b : F [⋀^Fin k]→L[ℝ] ℂ) (v : Fin k → F) :
    wedgeCovector a b (v ∘ finCongr (Nat.zero_add k)) = a Fin.elim0 * b v := by
  classical
  let q₀ : Equiv.Perm.ModSumCongr (Fin 0) (Fin k) := Quotient.mk'' 1
  have only_q (q : Equiv.Perm.ModSumCongr (Fin 0) (Fin k)) : q = q₀ := by
    apply shuffleEquiv.injective
    apply Subtype.ext
    exact (Finset.card_eq_zero.mp (shuffleEquiv q).property).trans
      (Finset.card_eq_zero.mp (shuffleEquiv q₀).property).symm
  change wedgeAlt a b (v ∘ finCongr (Nat.zero_add k)) = _
  simp only [wedgeAlt, LinearMap.compAlternatingMap_apply, AlternatingMap.domDomCongr_apply,
    AlternatingMap.domCoprod_apply, _root_.sum_apply, map_sum]
  rw [Finset.sum_eq_single q₀]
  · simp only [q₀, AlternatingMap.domCoprod.summand_mk'',
      MultilinearMap.domDomCongr_apply, MultilinearMap.domCoprod_apply,
      Equiv.Perm.sign_one, one_smul, LinearMap.mul'_apply, Equiv.Perm.one_apply]
    have hleft : (v ∘ finCongr (Nat.zero_add k) ∘ finSumFinEquiv ∘ Sum.inl) = Fin.elim0 := by
      funext i
      exact Fin.elim0 i
    have hright : (v ∘ finCongr (Nat.zero_add k) ∘ finSumFinEquiv ∘ Sum.inr) = v := by
      funext j
      apply congrArg v
      simp [finSumFinEquiv_apply_right]
    change a (v ∘ finCongr (Nat.zero_add k) ∘ finSumFinEquiv ∘ Sum.inl) *
      b (v ∘ finCongr (Nat.zero_add k) ∘ finSumFinEquiv ∘ Sum.inr) = _
    rw [hleft, hright]
  · intro q _ hn
    exact (hn (only_q q)).elim
  · simp

private def constantZeroField (z : ℂ) : FormField E M 0 :=
  fun x => ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace 𝓘(ℝ, E) x) (Fin 0) z

omit [IsManifold 𝓘(ℝ, E) ∞ M] [FiniteDimensional ℝ E] in
private theorem chartForm_constantZeroField (z : ℂ) (x : M) :
    chartForm (constantZeroField z) x =
      fun _ => ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) z := by
  funext y
  exact ContinuousAlternatingMap.ext (fun _ => rfl)

/-- The genuine constant smooth zero-form with a complex value. -/
public def constantZeroForm (z : ℂ) : SmoothForm E M 0 :=
  ⟨constantZeroField z, fun x => by rw [chartForm_constantZeroField]; exact contDiffOn_const⟩

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] in
/-- The value of the constant zero-form is its defining scalar. -/
@[simp] public theorem constantZeroForm_apply (z : ℂ) (x : M)
    (v : Fin 0 → TangentSpace 𝓘(ℝ,E) x) :
    (constantZeroForm (E := E) (M := M) z).field x v = z := by
  unfold constantZeroForm constantZeroField
  rfl

/-- A native manifold-smooth complex scalar function is a smooth zero-form. -/
public def smoothZeroFormOfFunction (f : M → ℂ) (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ f) :
    SmoothForm E M 0 := by
  let α : FormField E M 0 :=
    fun x => ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace 𝓘(ℝ, E) x) (Fin 0) (f x)
  refine ⟨α, ?_⟩
  intro x
  have hc : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (chartAt E x).symm (chartAt E x).target :=
    contMDiffOn_chart_symm (I := 𝓘(ℝ, E)) (x := x)
  have hs : ContDiffOn ℝ ∞ (f ∘ (chartAt E x).symm) (chartAt E x).target :=
    contMDiffOn_iff_contDiffOn.mp ((hf.contMDiffOn (s := Set.univ)).comp hc (fun _ _ => Set.mem_univ _))
  let L : ℂ →L[ℝ] (E [⋀^Fin 0]→L[ℝ] ℂ) :=
    (ContinuousAlternatingMap.constOfIsEmptyLIE ℝ E ℂ (Fin 0)).toContinuousLinearEquiv.toContinuousLinearMap
  have hL : chartForm α x = L ∘ (f ∘ (chartAt E x).symm) := by
    funext y
    exact ContinuousAlternatingMap.ext (fun _ => rfl)
  rw [hL]
  exact (L.contDiff.contDiffOn (s := Set.univ)).comp hs (fun _ _ => Set.mem_univ _)

omit [FiniteDimensional ℝ E] in
@[simp] public theorem smoothZeroFormOfFunction_apply (f : M → ℂ)
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ f) (x : M) (v : Fin 0 → TangentSpace 𝓘(ℝ, E) x) :
    (smoothZeroFormOfFunction f hf).field x v = f x := by
  unfold smoothZeroFormOfFunction
  rfl

/-- Evaluate a genuine smooth zero-form at a point of the base. -/
public def evalDegreeZero (x : M) : SmoothForm E M 0 →+ ℂ where
  toFun a := a.field x Fin.elim0
  map_zero' := rfl
  map_add' _ _ := rfl

omit [IsManifold 𝓘(ℝ, E) ∞ M] [FiniteDimensional ℝ E] in
@[simp] public theorem evalDegreeZero_apply (x : M) (a : SmoothForm E M 0) :
    evalDegreeZero x a = a.field x Fin.elim0 := by
  unfold evalDegreeZero
  rfl

omit [IsManifold 𝓘(ℝ, E) ∞ M] in
/-- The exterior product of zero-forms is multiplication of their values. -/
public theorem evalDegreeZero_wedge (x : M) (a b : SmoothForm E M 0) :
    evalDegreeZero x (a.wedge b) = evalDegreeZero x a * evalDegreeZero x b := by
  have h := wedgeCovector_degreeZero_eval (a.field x) (b.field x) (Fin.elim0 : Fin 0 → TangentSpace 𝓘(ℝ, E) x)
  have hv : (Fin.elim0 : Fin 0 → TangentSpace 𝓘(ℝ, E) x) ∘ finCongr (Nat.zero_add 0) =
      (Fin.elim0 : Fin 0 → TangentSpace 𝓘(ℝ, E) x) := by
    funext i
    exact Fin.elim0 (show Fin 0 from i)
  rw [hv] at h
  change (a.wedge b).field x Fin.elim0 = _
  rw [SmoothForm.wedge_field]
  exact h

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] in
/-- The constant zero function is the zero form. -/
@[simp] public theorem constantZeroForm_zero :
    constantZeroForm (E := E) (M := M) 0 = 0 := by
  apply SmoothForm.ext
  funext x
  exact ContinuousAlternatingMap.ext (fun _ => rfl)

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] in
/-- Addition of complex constants is addition of the associated zero-forms. -/
public theorem constantZeroForm_add (z w : ℂ) :
    constantZeroForm (E := E) (M := M) (z + w) = constantZeroForm z + constantZeroForm w := by
  apply SmoothForm.ext
  funext x
  exact ContinuousAlternatingMap.ext (fun _ => rfl)

omit [IsManifold 𝓘(ℝ, E) ∞ M] in
/-- Exterior multiplication of constant zero-forms is ordinary complex multiplication. -/
public theorem constantZeroForm_wedge_constant (z w : ℂ) :
    (constantZeroForm (E := E) (M := M) z).wedge (constantZeroForm w) = constantZeroForm (z * w) := by
  apply SmoothForm.ext
  funext x
  apply ContinuousAlternatingMap.ext
  intro v
  change wedgeCovector (ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace 𝓘(ℝ, E) x) (Fin 0) z)
    (ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace 𝓘(ℝ, E) x) (Fin 0) w)
    (v ∘ finCongr (Nat.zero_add 0)) = z * w
  rw [wedgeCovector_degreeZero_eval (F := TangentSpace 𝓘(ℝ, E) x)]
  rfl

/-- Constant zero-forms are closed. -/
public def closedConstantZeroForm (z : ℂ) : ↥(closedForms (E := E) (M := M) 0) :=
  ⟨constantZeroForm z, LinearMap.mem_ker.mpr (by
    apply SmoothForm.ext
    funext x
    have hc : extDeriv (fun _ : E => ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) z)
        (chartAt E x x) = 0 := by
      rw [extDeriv_constOfIsEmpty, show fderiv ℝ (fun _ : E => z) (chartAt E x x) = 0 by simp]
      exact ContinuousAlternatingMap.ext (fun _ => rfl)
    apply ContinuousAlternatingMap.ext
    intro v
    change extDeriv (chartForm (constantZeroField z) x) (chartAt E x x)
      (fun i => mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E x : M → E) x (v i)) = 0
    rw [chartForm_constantZeroField, hc]
    rfl)⟩

omit [FiniteDimensional ℝ E] in
/-- The underlying form of a constant closed zero-form is the constant form. -/
@[simp] public theorem closedConstantZeroForm_val (z : ℂ) :
    (closedConstantZeroForm (E := E) (M := M) z).val = constantZeroForm z := by
  simp [closedConstantZeroForm]

omit [FiniteDimensional ℝ E] in
/-- The actual exterior derivative of a constant zero-form is zero. -/
public theorem constantZeroForm_exteriorDerivative (z : ℂ) :
    (constantZeroForm (E := E) (M := M) z).exteriorDerivative = 0 :=
  LinearMap.mem_ker.mp (closedConstantZeroForm (E := E) (M := M) z).property

/-- The de Rham class of a constant complex zero-form. -/
public def deRhamConstant (z : ℂ) : SmoothDeRhamCohomology (E := E) (M := M) 0 :=
  deRhamClass (closedConstantZeroForm z)

omit [FiniteDimensional ℝ E] in
/-- Constants are the classes of the corresponding closed zero-forms. -/
public theorem deRhamConstant_eq_class (z : ℂ) :
    deRhamConstant (E := E) (M := M) z = deRhamClass (closedConstantZeroForm z) := by
  unfold deRhamConstant
  rfl

omit [IsManifold 𝓘(ℝ, E) ∞ M] in
/-- The constant function one as a smooth zero-form is the left wedge unit. -/
public theorem constantZeroForm_wedge_one_left {k : ℕ} (a : SmoothForm E M k) :
    cast (congrArg (SmoothForm E M) (Nat.zero_add k)) ((constantZeroForm 1).wedge a) = a := by
  apply SmoothForm.ext
  funext x
  apply ContinuousAlternatingMap.ext
  intro v
  rw [SmoothForm.cast_field_apply (Nat.zero_add k)]
  change wedgeCovector (ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace 𝓘(ℝ, E) x) (Fin 0) 1)
    (a.field x) (v ∘ finCongr (Nat.zero_add k)) = a.field x v
  rw [wedgeCovector_degreeZero_eval (F := TangentSpace 𝓘(ℝ, E) x)]
  exact one_mul _

omit [IsManifold 𝓘(ℝ, E) ∞ M] in
/-- The constant function one as a smooth zero-form is the right wedge unit. -/
public theorem constantZeroForm_wedge_one_right {k : ℕ} (a : SmoothForm E M k) :
    a.wedge (constantZeroForm 1) = a := by
  have h := SmoothForm.wedge_swap (constantZeroForm 1) a
  have hc := congrArg (cast (congrArg (SmoothForm E M) (Nat.zero_add k))) h
  simpa only [Nat.zero_mul, pow_zero, one_smul, cast_cast, cast_eq,
    constantZeroForm_wedge_one_left] using hc

private theorem closedWedge_constOne {k : ℕ} (a : Closed E M k) :
    cast (congrArg (Closed E M) (Nat.zero_add k)) (closedWedge (closedConstantZeroForm 1) a) = a := by
  apply Subtype.ext
  rw [cast_closedForm_val (Nat.zero_add k)]
  exact constantZeroForm_wedge_one_left a.val

/-- The class of the constant function (1) is the left cup unit. -/
public theorem deRhamCup_one_left {k : ℕ} (a : SmoothDeRhamCohomology (E := E) (M := M) k) :
    cast (congrArg (SmoothDeRhamCohomology (E := E) (M := M)) (Nat.zero_add k))
      (deRhamCup (deRhamConstant 1) a) = a := by
  refine Quotient.inductionOn a (fun x => ?_)
  change cast (congrArg (SmoothDeRhamCohomology (E := E) (M := M)) (Nat.zero_add k))
    (deRhamCup (deRhamClass (closedConstantZeroForm 1)) (deRhamClass x)) = deRhamClass x
  rw [deRhamCup_class, cast_deRhamClass (Nat.zero_add k), closedWedge_constOne]

end

end TruthMines.Core.AlgebraicGeometry.Hodge
