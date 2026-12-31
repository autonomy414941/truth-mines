module

public import TruthMines.Core.AlgebraicGeometry.Hodge.ChernWeil.ProjectorChern
public import TruthMines.Core.AlgebraicGeometry.Hodge.ChernWeil.TensorCurvatureRing

/-!
# Tensor products of smooth projectors and their Chern classes

The Kronecker product on genuine homogeneous form matrices realizes
the ordinary Kronecker product over the exterior ring. Applying the
Koszul product rule then gives the sum of the two factor curvatures. Taking
the normalized trace and descending to the genuine de Rham quotient gives
the Chern-character convolution in each even degree for smooth projectors.
-/

namespace TruthMines.Core.AlgebraicGeometry.Hodge.SmoothFormMatrix

open scoped Kronecker DirectSum ContDiff Manifold

noncomputable section

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [FiniteDimensional ℝ E]
  {ι κ ν μ : Type*}

/-- The Kronecker product of homogeneous form matrices uses the actual exterior wedge. -/
public def wedgeKronecker {k l : ℕ}
    (a : Matrix ι κ (SmoothForm E M k)) (b : Matrix ν μ (SmoothForm E M l)) :
    Matrix (ι × ν) (κ × μ) (SmoothForm E M (k + l)) :=
  Matrix.kroneckerMap SmoothForm.wedge a b

@[simp] public theorem wedgeKronecker_apply {k l : ℕ}
    (a : Matrix ι κ (SmoothForm E M k)) (b : Matrix ν μ (SmoothForm E M l))
    (i : ι × ν) (j : κ × μ) :
    wedgeKronecker a b i j = (a i.1 j.1).wedge (b i.2 j.2) := by
  simp [wedgeKronecker, Matrix.kroneckerMap_apply]

/-- Homogeneous inclusion turns the geometric Kronecker product into the native one. -/
public theorem ofHomogeneous_kronecker {k l : ℕ}
    (a : Matrix ι κ (SmoothForm E M k)) (b : Matrix ν μ (SmoothForm E M l)) :
    ofHomogeneous (wedgeKronecker a b) = ofHomogeneous a ⊗ₖ ofHomogeneous b := by
  apply Matrix.ext
  intro i j
  simp only [ofHomogeneous_apply, wedgeKronecker_apply, Matrix.kroneckerMap_apply]
  exact (smoothExterior_of_mul (a i.1 j.1) (b i.2 j.2)).symm

omit [FiniteDimensional ℝ E] in
private theorem of_cast_degree {k l : ℕ} (h : k = l) (a : SmoothForm E M k) :
    DirectSum.of (SmoothForm E M) l (cast (congrArg (SmoothForm E M) h) a) =
      DirectSum.of (SmoothForm E M) k a := by
  cases h
  rfl

private theorem of_oneForms_anticommute (a b : SmoothForm E M 1) :
    DirectSum.of (SmoothForm E M) 1 a * DirectSum.of (SmoothForm E M) 1 b =
      -(DirectSum.of (SmoothForm E M) 1 b * DirectSum.of (SmoothForm E M) 1 a) := by
  rw [smoothExterior_of_mul, smoothExterior_of_mul, ← of_cast_degree (Nat.add_comm 1 1) (a.wedge b),
    SmoothForm.wedge_swap b a]
  rw [Nat.mul_one, pow_one, neg_one_smul ℝ (b.wedge a)]
  exact map_neg (DirectSum.of (SmoothForm E M) (1 + 1)) (b.wedge a)

/-- The Kronecker product of two matrices of idempotent zero-forms is idempotent. -/
public theorem wedgeKronecker_projector [Fintype ι] [DecidableEq ι] [Fintype ν] [DecidableEq ν]
    {p : Matrix ι ι (SmoothForm E M 0)} {q : Matrix ν ν (SmoothForm E M 0)}
    (hp : wedge p p = p) (hq : wedge q q = q) :
    wedge (wedgeKronecker p q) (wedgeKronecker p q) = wedgeKronecker p q := by
  apply ofHomogeneous_injective (k := 0)
  change ofHomogeneous (wedge (wedgeKronecker p q) (wedgeKronecker p q)) =
    ofHomogeneous (wedgeKronecker p q)
  rw [ofHomogeneous_wedge, ofHomogeneous_kronecker,
    kronecker_mul_of_commuting_middle _ _ _ _ (fun i j k l => by
      simpa only [ofHomogeneous_apply] using zeroForm_commute (q i j) (ofHomogeneous p k l)),
    ofHomogeneous_projector hp, ofHomogeneous_projector hq]

variable [IsManifold 𝓘(ℝ, E) ∞ M]

private theorem exteriorDerivative_kronecker_zero
    (p : Matrix ι κ (SmoothForm E M 0)) (q : Matrix ν μ (SmoothForm E M 0)) :
    exteriorDerivative (wedgeKronecker p q) =
      wedgeKronecker (exteriorDerivative p) q + wedgeKronecker p (exteriorDerivative q) := by
  apply Matrix.ext
  intro i j
  simp only [exteriorDerivative_apply, wedgeKronecker_apply, Matrix.add_apply]
  have h := SmoothForm.exteriorDerivative_wedge (p i.1 j.1) (q i.2 j.2)
  have e (a : SmoothForm E M 1) (ha : 1 = 1) :
      cast (congrArg (SmoothForm E M) ha) a = a := by cases ha; rfl
  simpa only [e, pow_zero, one_smul] using h

/-- The tensor-product curvature identity for genuine smooth projectors. -/
public theorem projector_curvature_kronecker [Fintype ι] [DecidableEq ι] [Fintype ν] [DecidableEq ν]
    {p : Matrix ι ι (SmoothForm E M 0)} {q : Matrix ν ν (SmoothForm E M 0)}
    (hp : wedge p p = p) (hq : wedge q q = q) :
    ofHomogeneous (wedgeKronecker p q) * (ofHomogeneous (exteriorDerivative (wedgeKronecker p q))) ^ 2 =
      ((ofHomogeneous p * (ofHomogeneous (exteriorDerivative p)) ^ 2) ⊗ₖ ofHomogeneous q) +
        (ofHomogeneous p ⊗ₖ (ofHomogeneous q * (ofHomogeneous (exteriorDerivative q)) ^ 2)) := by
  rw [exteriorDerivative_kronecker_zero, ofHomogeneous_add,
    ofHomogeneous_kronecker, ofHomogeneous_kronecker, ofHomogeneous_kronecker]
  exact kronecker_projector_curvature (ofHomogeneous p) (ofHomogeneous (exteriorDerivative p))
    (ofHomogeneous q) (ofHomogeneous (exteriorDerivative q))
    (ofHomogeneous_projector hp) (ofHomogeneous_projector hq)
    (ofHomogeneous_derivative_projector hp) (ofHomogeneous_derivative_projector hq)
    (fun i j z => by simpa only [ofHomogeneous_apply] using zeroForm_commute (p i j) z)
    (fun i j z => by simpa only [ofHomogeneous_apply] using zeroForm_commute (q i j) z)
    (fun i j k l => by
      simpa only [ofHomogeneous_apply, exteriorDerivative_apply] using
        of_oneForms_anticommute ((q i j).exteriorDerivative) ((p k l).exteriorDerivative))

omit [IsManifold 𝓘(ℝ, E) ∞ M] in
private theorem evenForm_commute {n : ℕ} (a : SmoothForm E M (2 * n)) (x : SmoothExteriorRing E M) :
    Commute (DirectSum.of (SmoothForm E M) (2 * n) a) x := by
  refine DirectSum.induction_on x ?_ ?_ ?_
  · exact Commute.zero_right _
  · intro k b
    show DirectSum.of (SmoothForm E M) (2 * n) a * DirectSum.of (SmoothForm E M) k b =
      DirectSum.of (SmoothForm E M) k b * DirectSum.of (SmoothForm E M) (2 * n) a
    rw [smoothExterior_of_mul, smoothExterior_of_mul,
      ← of_cast_degree (Nat.add_comm k (2 * n)) (b.wedge a), SmoothForm.wedge_swap a b]
    have hs : (-1 : ℝ) ^ (2 * n * k) = 1 := by
      rw [Nat.mul_assoc, pow_mul]
      norm_num
    rw [hs, one_smul]
  · intro x y hx hy
    exact hx.add_right hy


/-- The even trace of tensor projector curvature satisfies the binomial convolution,
on genuine exterior forms before passage to classes. -/
public theorem projector_trace_even_kronecker [Fintype ι] [DecidableEq ι] [Fintype ν] [DecidableEq ν]
    {p : Matrix ι ι (SmoothForm E M 0)} {q : Matrix ν ν (SmoothForm E M 0)}
    (hp : wedge p p = p) (hq : wedge q q = q) (n : ℕ) :
    Matrix.trace (ofHomogeneous (wedgeKronecker p q) *
      (ofHomogeneous (exteriorDerivative (wedgeKronecker p q))) ^ (2 * n)) =
    ∑ m ∈ Finset.antidiagonal n, n.choose m.1 •
      (Matrix.trace (ofHomogeneous p * (ofHomogeneous (exteriorDerivative p)) ^ (2 * m.1)) *
        Matrix.trace (ofHomogeneous q * (ofHomogeneous (exteriorDerivative q)) ^ (2 * m.2))) := by
  have hanti := ofHomogeneous_derivative_projector (wedgeKronecker_projector hp hq)
  simp only [exteriorDerivative_kronecker_zero, ofHomogeneous_add, ofHomogeneous_kronecker] at hanti
  rw [exteriorDerivative_kronecker_zero, ofHomogeneous_add,
    ofHomogeneous_kronecker, ofHomogeneous_kronecker, ofHomogeneous_kronecker]
  apply trace_even_tensor_projector (ofHomogeneous p) (ofHomogeneous (exteriorDerivative p))
    (ofHomogeneous q) (ofHomogeneous (exteriorDerivative q))
    (ofHomogeneous_projector hp) (ofHomogeneous_projector hq)
    (ofHomogeneous_derivative_projector hp) (ofHomogeneous_derivative_projector hq)
    (fun i j z => by simpa only [ofHomogeneous_apply] using zeroForm_commute (p i j) z)
    (fun i j z => by simpa only [ofHomogeneous_apply] using zeroForm_commute (q i j) z)
    (fun i j k l => by
      simpa only [ofHomogeneous_apply, exteriorDerivative_apply] using
        of_oneForms_anticommute ((q i j).exteriorDerivative) ((p k l).exteriorDerivative))
    _ hanti n
  intro i j k l
  let g : Matrix ν ν (SmoothForm E M 2) := wedge q (wedge (exteriorDerivative q) (exteriorDerivative q))
  have hg : ofHomogeneous g = ofHomogeneous q * (ofHomogeneous (exteriorDerivative q)) ^ 2 := by
    change ofHomogeneous (wedge q (wedge (exteriorDerivative q) (exteriorDerivative q))) = _
    rw [ofHomogeneous_wedge, ofHomogeneous_wedge, pow_two]
  rw [← hg, ofHomogeneous_apply]
  exact evenForm_commute (n := 1) (g i j) _

/-- The normalized tensor-character identity in the actual exterior ring. -/
public theorem of_projectorChernClosedForm_kronecker [Fintype ι] [DecidableEq ι] [Fintype ν] [DecidableEq ν]
    {p : Matrix ι ι (SmoothForm E M 0)} {q : Matrix ν ν (SmoothForm E M 0)}
    (hp : wedge p p = p) (hq : wedge q q = q) (n : ℕ) :
    DirectSum.of (SmoothForm E M) (2 * n)
      (projectorChernClosedForm (wedgeKronecker p q) (wedgeKronecker_projector hp hq) n).val =
    ∑ m ∈ Finset.antidiagonal n,
      DirectSum.of (SmoothForm E M) (2 * m.1) (projectorChernClosedForm p hp m.1).val *
      DirectSum.of (SmoothForm E M) (2 * m.2) (projectorChernClosedForm q hq m.2).val := by
  rw [of_projectorChernClosedForm, projector_trace_even_kronecker hp hq n, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m hm
  rw [of_projectorChernClosedForm, of_projectorChernClosedForm]
  let X := Matrix.trace (ofHomogeneous p * (ofHomogeneous (exteriorDerivative p)) ^ (2 * m.1))
  let Y := Matrix.trace (ofHomogeneous q * (ofHomogeneous (exteriorDerivative q)) ^ (2 * m.2))
  let C := smoothExteriorConstants (E := E) (M := M) (chernNormalization n)
  let C₁ := smoothExteriorConstants (E := E) (M := M) (chernNormalization m.1)
  let C₂ := smoothExteriorConstants (E := E) (M := M) (chernNormalization m.2)
  change C * (n.choose m.1 • (X * Y)) = (C₁ * X) * (C₂ * Y)
  have hsum := Finset.mem_antidiagonal.mp hm
  have hC : C * (n.choose m.1 : SmoothExteriorRing E M) = C₁ * C₂ := by
    simpa only [C, C₁, C₂, map_mul, map_natCast, hsum] using
      congrArg (smoothExteriorConstants (E := E) (M := M)) (chernNormalization_mul_choose m.1 m.2)
  have hc : Commute C₂ X := by
    simpa only [C₂, smoothExteriorConstants_apply] using
      zeroForm_commute (constantZeroForm (chernNormalization m.2)) X
  rw [nsmul_eq_mul, ← mul_assoc, hC]
  calc
    (C₁ * C₂) * (X * Y) = C₁ * (C₂ * X) * Y := by simp only [mul_assoc]
    _ = (C₁ * X) * (C₂ * Y) := by rw [hc.eq]; simp only [mul_assoc]

local instance tensorClosedFormsAddCommGroup (k : ℕ) :
    AddCommGroup ↥(closedForms (E := E) (M := M) k) :=
  Submodule.addCommGroup (R := ℝ) (M := SmoothForm E M k)
    (closedForms (E := E) (M := M) k)

/-- The two homogeneous Chern degrees add to twice their antidiagonal index. -/
public theorem chernTensorDegree {n : ℕ} (m : ↥(Finset.antidiagonal n)) :
    2 * m.val.1 + 2 * m.val.2 = 2 * n := by
  rw [← Nat.mul_add, Finset.mem_antidiagonal.mp m.property]

/-- Tensor-product multiplicativity for the normalized Chern–Weil classes of smooth
projectors, in genuine smooth de Rham cohomology and in every degree. -/
public theorem projectorChernClass_kronecker [Fintype ι] [DecidableEq ι] [Fintype ν] [DecidableEq ν]
    {p : Matrix ι ι (SmoothForm E M 0)} {q : Matrix ν ν (SmoothForm E M 0)}
    (hp : wedge p p = p) (hq : wedge q q = q) (n : ℕ) :
    projectorChernClass (wedgeKronecker p q) (wedgeKronecker_projector hp hq) n =
      ∑ m : ↥(Finset.antidiagonal n),
        cast (congrArg (SmoothDeRhamCohomology (E := E) (M := M)) (chernTensorDegree m))
          (deRhamCup (projectorChernClass p hp m.val.1) (projectorChernClass q hq m.val.2)) := by
  let W (m : ↥(Finset.antidiagonal n)) : ↥(closedForms (E := E) (M := M) (2 * n)) :=
    cast (congrArg (fun j => ↥(closedForms (E := E) (M := M) j)) (chernTensorDegree m))
      (closedWedge (projectorChernClosedForm p hp m.val.1) (projectorChernClosedForm q hq m.val.2))
  have hw (m : ↥(Finset.antidiagonal n)) :
      DirectSum.of (SmoothForm E M) (2 * n) (W m).val =
        DirectSum.of (SmoothForm E M) (2 * m.val.1) (projectorChernClosedForm p hp m.val.1).val *
        DirectSum.of (SmoothForm E M) (2 * m.val.2) (projectorChernClosedForm q hq m.val.2).val := by
    dsimp only [W]
    rw [cast_closedForm_val (chernTensorDegree m), of_cast_degree (chernTensorDegree m),
      closedWedge_val, ← smoothExterior_of_mul]
  have hc : projectorChernClosedForm (wedgeKronecker p q) (wedgeKronecker_projector hp hq) n =
      ∑ m : ↥(Finset.antidiagonal n), W m := by
    apply Subtype.ext
    change _ = (closedForms (E := E) (M := M) (2 * n)).subtype (∑ m, W m)
    rw [map_sum]
    apply DirectSum.of_injective (β := SmoothForm E M) (2 * n)
    rw [map_sum]
    simp only [Submodule.subtype_apply, hw]
    exact (of_projectorChernClosedForm_kronecker hp hq n).trans
      (Finset.sum_coe_sort (Finset.antidiagonal n) (fun m : ℕ × ℕ =>
        DirectSum.of (SmoothForm E M) (2 * m.1) (projectorChernClosedForm p hp m.1).val *
          DirectSum.of (SmoothForm E M) (2 * m.2) (projectorChernClosedForm q hq m.2).val)).symm
  simp only [projectorChernClass_eq]
  rw [hc]
  change (Submodule.mkQ (exactForms (E := E) (M := M) (2 * n))) (∑ m, W m) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro m _
  change deRhamClass (W m) = _
  dsimp only [W]
  rw [← cast_deRhamClass (chernTensorDegree m), ← deRhamCup_class]

end

end TruthMines.Core.AlgebraicGeometry.Hodge.SmoothFormMatrix
