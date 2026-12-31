module

public import TruthMines.Core.AlgebraicGeometry.Hodge.ChernWeil.ProjectorChern
public import TruthMines.Core.AlgebraicGeometry.Hodge.ChernWeil.PolynomialTransgression
public import TruthMines.Core.AlgebraicGeometry.Hodge.ChernWeil.ExteriorDifferential

/-!
# Homotopy invariance and block sums of projector Chern–Weil classes

A polynomial homotopy of smooth idempotents changes the normalized form
only by an exact form in the actual smooth de Rham complex. The proof
projects a primitive in the full native exterior ring onto the preceding
homogeneous degree; degree zero is treated by the zero image there.
-/

namespace TruthMines.Core.AlgebraicGeometry.Hodge

open scoped DirectSum ContDiff Manifold Polynomial
noncomputable section

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [FiniteDimensional ℝ E]
  [IsManifold 𝓘(ℝ, E) ∞ M]

private local instance exactClosedFormsAddCommGroup (k : ℕ) :
    AddCommGroup ↥(closedForms (E := E) (M := M) k) :=
  Submodule.addCommGroup (R := ℝ) (M := SmoothForm E M k)
    (closedForms (E := E) (M := M) k)

/-- Homogeneous forms with exterior-exact difference represent the same
geometric de Rham class. -/
public theorem deRhamClass_eq_of_exterior_exact {k : ℕ}
    (a b : ↥(closedForms (E := E) (M := M) k)) (x : SmoothExteriorRing E M)
    (h : DirectSum.of (SmoothForm E M) k a.val - DirectSum.of (SmoothForm E M) k b.val =
        smoothExteriorDifferential x) :
    deRhamClass a = deRhamClass b := by
  apply (deRhamClass_eq_iff _ _).mpr
  have hh := congrArg (DirectSum.component ℝ ℕ (SmoothForm E M) k) h
  rw [map_sub, smoothExteriorComponent_of, smoothExteriorComponent_of] at hh
  simp at hh
  cases k with
  | zero =>
      rw [smoothExteriorDifferential_component_zero] at hh
      have hs : a - b = 0 := Subtype.ext hh
      rw [hs]
      exact (exactForms 0).zero_mem
  | succ k =>
      rw [smoothExteriorDifferential_component_succ] at hh
      change a - b ∈ LinearMap.range (exteriorDerivativeToClosed k)
      refine LinearMap.mem_range.mpr ⟨DirectSum.component ℝ ℕ (SmoothForm E M) k x, ?_⟩
      exact Subtype.ext hh.symm

omit [IsManifold 𝓘(ℝ, E) ∞ M] in
private theorem smoothExteriorParity_of_zero (a : SmoothForm E M 0) :
    smoothExteriorParity (DirectSum.of (SmoothForm E M) 0 a) =
      DirectSum.of (SmoothForm E M) 0 a := by
  rw [smoothExteriorParity_of, pow_zero, one_smul]

private theorem smoothExteriorDifferential_constant (z : ℂ) :
    smoothExteriorDifferential (smoothExteriorConstants (E := E) (M := M) z) = 0 := by
  rw [smoothExteriorConstants_apply, smoothExteriorDifferential_of,
    constantZeroForm_exteriorDerivative, map_zero]

namespace SmoothFormMatrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
/-- The geometric exterior differential commutes with homogeneous matrix insertion. -/
public theorem map_smoothExteriorDifferentialLinear_ofHomogeneous
    {k : ℕ} (p : Matrix ι ι (SmoothForm E M k)) :
    (ofHomogeneous p).map (smoothExteriorDifferentialLinear (E := E) (M := M)) =
      ofHomogeneous (exteriorDerivative p) := by
  ext1 i j
  simp only [Matrix.map_apply, ofHomogeneous_apply, smoothExteriorDifferentialLinear_apply,
    smoothExteriorDifferential_of, exteriorDerivative_apply]

set_option maxHeartbeats 500000 in
private theorem projectorTrace_polynomialPath
    (p₀ p₁ : Matrix ι ι (SmoothForm E M 0))
    (P : Matrix ι ι (Polynomial (SmoothExteriorRing E M))) (hp : P * P = P)
    (hcoeff : ∀ i j k, ∃ a : SmoothForm E M 0,
      DirectSum.of (SmoothForm E M) 0 a = (P i j).coeff k)
    (h₀ : ∀ i j, (P i j).eval 0 = ofHomogeneous p₀ i j)
    (h₁ : ∀ i j, (P i j).eval 1 = ofHomogeneous p₁ i j) (n : ℕ) :
    ∃ b : SmoothExteriorRing E M,
      Matrix.trace (ofHomogeneous p₁ * (ofHomogeneous (exteriorDerivative p₁)) ^ (2 * n)) -
      Matrix.trace (ofHomogeneous p₀ * (ofHomogeneous (exteriorDerivative p₀)) ^ (2 * n)) =
        smoothExteriorDifferential b := by
  let D : SmoothExteriorRing E M →ₗ[ℝ] SmoothExteriorRing E M := smoothExteriorDifferentialLinear
  have hD (x : SmoothExteriorRing E M) : D x = smoothExteriorDifferential x :=
    smoothExteriorDifferentialLinear_apply x
  have hDm (x y : SmoothExteriorRing E M) :
      D (x * y) = D x * y + smoothExteriorParity x * D y := by
    simpa only [hD] using smoothExteriorDifferential_mul x y
  have hDsq (x : SmoothExteriorRing E M) : D (D x) = 0 := by
    simpa only [hD] using smoothExteriorDifferential_sq x
  have hDpar (x : SmoothExteriorRing E M) :
      D (smoothExteriorParity x) = -(smoothExteriorParity (D x)) := by
    simpa only [hD] using smoothExteriorDifferential_parity x
  have hσ (i j : ι) (k : ℕ) : smoothExteriorParity ((P i j).coeff k) = (P i j).coeff k := by
    obtain ⟨a, ha⟩ := hcoeff i j k
    exact (congrArg smoothExteriorParity ha.symm).trans ((smoothExteriorParity_of_zero a).trans ha)
  have hc (i j : ι) (k : ℕ) (x : SmoothExteriorRing E M) : Commute ((P i j).coeff k) x := by
    obtain ⟨a, ha⟩ := hcoeff i j k
    rw [← ha]
    exact zeroForm_commute a x
  have hef := PolynomialCylinder.trace_endpoints_exact
    (R := SmoothExteriorRing E M) (ι := ι) smoothExteriorParity D
    smoothExteriorParity_involutive hDm hDsq hDpar P hp hσ hc
    (ofHomogeneous p₀) (ofHomogeneous p₁) h₀ h₁ n
  obtain ⟨b, hb⟩ := hef
  have hmatrix (p : Matrix ι ι (SmoothForm E M 0)) :
      (ofHomogeneous p).map D = ofHomogeneous (exteriorDerivative p) :=
    map_smoothExteriorDifferentialLinear_ofHomogeneous p
  simp only [hmatrix, hD] at hb
  exact ⟨b, hb⟩

/-- The normalized Chern–Weil classes of smooth projectors are invariant
under a polynomial path of smooth idempotents. The path lives in the
actual exterior ring and every coefficient is a smooth zero-form. -/
public theorem projectorChernClass_polynomialPath
    (p₀ p₁ : Matrix ι ι (SmoothForm E M 0))
    (hp₀ : wedge p₀ p₀ = p₀) (hp₁ : wedge p₁ p₁ = p₁)
    (P : Matrix ι ι (Polynomial (SmoothExteriorRing E M))) (hp : P * P = P)
    (hcoeff : ∀ i j k, ∃ a : SmoothForm E M 0,
      DirectSum.of (SmoothForm E M) 0 a = (P i j).coeff k)
    (h₀ : ∀ i j, (P i j).eval 0 = ofHomogeneous p₀ i j)
    (h₁ : ∀ i j, (P i j).eval 1 = ofHomogeneous p₁ i j) (n : ℕ) :
    projectorChernClass p₁ hp₁ n = projectorChernClass p₀ hp₀ n := by
  obtain ⟨b, hb⟩ := projectorTrace_polynomialPath p₀ p₁ P hp hcoeff h₀ h₁ n
  rw [projectorChernClass_eq, projectorChernClass_eq]
  apply deRhamClass_eq_of_exterior_exact _ _ (smoothExteriorConstants (chernNormalization n) * b)
  rw [of_projectorChernClosedForm, of_projectorChernClosedForm, ← mul_sub, hb]
  rw [smoothExteriorDifferential_mul, smoothExteriorDifferential_constant, zero_mul, zero_add]
  rw [smoothExteriorConstants_apply, smoothExteriorParity_of_zero]

end SmoothFormMatrix
end
end TruthMines.Core.AlgebraicGeometry.Hodge

namespace TruthMines.Core.AlgebraicGeometry.Hodge.SmoothFormMatrix

open scoped DirectSum ContDiff Manifold
open Matrix
noncomputable section

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [FiniteDimensional ℝ E] {ι κ : Type*}

private theorem ofHomogeneous_blockDiagonal {k : ℕ} (p : Matrix ι ι (SmoothForm E M k))
    (q : Matrix κ κ (SmoothForm E M k)) :
    ofHomogeneous (fromBlocks p 0 0 q) = fromBlocks (ofHomogeneous p) 0 0 (ofHomogeneous q) := by
  ext1 i j
  cases i <;> cases j <;> simp [ofHomogeneous_apply, Matrix.fromBlocks]

/-- A homogeneous matrix with all entries zero inserts as the zero matrix
in the genuine exterior ring. -/
public theorem ofHomogeneous_zero {k : ℕ} :
    ofHomogeneous (0 : Matrix ι κ (SmoothForm E M k)) = 0 := by
  ext1 i j
  simp [ofHomogeneous_apply]

variable [IsManifold 𝓘(ℝ, E) ∞ M]
variable [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

omit [IsManifold 𝓘(ℝ, E) ∞ M] [DecidableEq ι] [DecidableEq κ] in
/-- The block sum of genuine smooth projectors is a smooth projector. -/
public theorem wedge_projector_blockDiagonal
    {p : Matrix ι ι (SmoothForm E M 0)} {q : Matrix κ κ (SmoothForm E M 0)}
    (hp : wedge p p = p) (hq : wedge q q = q) :
    wedge (fromBlocks p 0 0 q) (fromBlocks p 0 0 q) = fromBlocks p 0 0 q := by
  classical
  apply ofHomogeneous_injective
  change ofHomogeneous (wedge (fromBlocks p 0 0 q) (fromBlocks p 0 0 q)) =
    ofHomogeneous (fromBlocks p 0 0 q)
  rw [ofHomogeneous_wedge, ofHomogeneous_blockDiagonal, fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, ofHomogeneous_projector hp, ofHomogeneous_projector hq]

omit [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] [FiniteDimensional ℝ E] in
private theorem exteriorDerivative_blockDiagonal
    {k : ℕ} (p : Matrix ι ι (SmoothForm E M k)) (q : Matrix κ κ (SmoothForm E M k)) :
    exteriorDerivative (fromBlocks p 0 0 q) =
      fromBlocks (exteriorDerivative p) 0 0 (exteriorDerivative q) := by
  have h : (0 : SmoothForm E M k).exteriorDerivative = 0 :=
    (SmoothForm.exteriorDerivativeLinear k).map_zero
  ext1 i j
  cases i <;> cases j <;> simp [exteriorDerivative_apply, Matrix.fromBlocks, h]

omit [IsManifold 𝓘(ℝ, E) ∞ M] [DecidableEq ι] [DecidableEq κ] in
private theorem trace_block_sum
    (A : Matrix ι ι (SmoothExteriorRing E M)) (B : Matrix κ κ (SmoothExteriorRing E M)) :
    Matrix.trace (fromBlocks A 0 0 B) = Matrix.trace A + Matrix.trace B := by
  simp only [Matrix.trace, Matrix.diag, Fintype.sum_sum_type,
    Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₂]

private local instance sumClosedFormsAddCommGroup (k : ℕ) :
    AddCommGroup ↥(closedForms (E := E) (M := M) k) :=
  Submodule.addCommGroup (R := ℝ) (M := SmoothForm E M k)
    (closedForms (E := E) (M := M) k)

omit [FiniteDimensional ℝ E] in
private theorem deRhamClass_add {k : ℕ} (a b : ↥(closedForms (E := E) (M := M) k)) :
    deRhamClass (a + b) = deRhamClass a + deRhamClass b :=
  (Submodule.mkQ (exactForms k)).map_add a b

/-- The Chern character is additive on the block sum of smooth projectors. -/
public theorem projectorChernClass_blockDiagonal
    {p : Matrix ι ι (SmoothForm E M 0)} {q : Matrix κ κ (SmoothForm E M 0)}
    (hp : wedge p p = p) (hq : wedge q q = q) (n : ℕ) :
    projectorChernClass (fromBlocks p 0 0 q) (wedge_projector_blockDiagonal hp hq) n =
      projectorChernClass p hp n + projectorChernClass q hq n := by
  let cp := projectorChernClosedForm p hp n
  let cq := projectorChernClosedForm q hq n
  let c := projectorChernClosedForm (fromBlocks p 0 0 q) (wedge_projector_blockDiagonal hp hq) n
  have h : c = cp + cq := by
    apply Subtype.ext
    apply DirectSum.of_injective (β := SmoothForm E M) (2 * n)
    change DirectSum.of (SmoothForm E M) (2 * n) c.val =
      DirectSum.of (SmoothForm E M) (2 * n) (cp.val + cq.val)
    rw [map_add]
    dsimp only [c, cp, cq]
    rw [of_projectorChernClosedForm, of_projectorChernClosedForm, of_projectorChernClosedForm,
      exteriorDerivative_blockDiagonal, ofHomogeneous_blockDiagonal, ofHomogeneous_blockDiagonal,
      fromBlocks_diagonal_pow, fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, trace_block_sum, mul_add]
  rw [projectorChernClass_eq, projectorChernClass_eq, projectorChernClass_eq]
  change deRhamClass c = deRhamClass cp + deRhamClass cq
  rw [h, deRhamClass_add]

/-- The zero projector represents the zero Chern character in every degree. -/
public theorem projectorChernClass_zero (h : wedge (0 : Matrix ι ι (SmoothForm E M 0)) 0 = 0) (n : ℕ) :
    projectorChernClass 0 h n = 0 := by
  have hz : projectorChernClosedForm 0 h n = 0 := by
    apply Subtype.ext
    apply DirectSum.of_injective (β := SmoothForm E M) (2 * n)
    change DirectSum.of (SmoothForm E M) (2 * n) (projectorChernClosedForm 0 h n).val = _
    rw [of_projectorChernClosedForm, ofHomogeneous_zero, zero_mul, Matrix.trace_zero, mul_zero]
    exact (map_zero (DirectSum.of (SmoothForm E M) (2 * n))).symm
  rw [projectorChernClass_eq, hz]
  exact (Submodule.mkQ (exactForms (2 * n))).map_zero

end
end TruthMines.Core.AlgebraicGeometry.Hodge.SmoothFormMatrix

namespace TruthMines.Core.AlgebraicGeometry.Hodge.SmoothFormMatrix

open scoped DirectSum ContDiff Manifold Polynomial
open Matrix Polynomial
noncomputable section

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [FiniteDimensional ℝ E]

private def degreeZeroSubring : Subring (SmoothExteriorRing E M) where
  carrier := Set.range (DirectSum.of (SmoothForm E M) 0)
  zero_mem' := ⟨0, map_zero _⟩
  one_mem' := ⟨constantZeroForm 1, by rw [← smoothExteriorConstants_apply, map_one]⟩
  add_mem' := by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨a + b, map_add _ _ _⟩
  mul_mem' := by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨a.wedge b, (smoothExterior_of_mul a b).symm⟩
  neg_mem' := by
    rintro _ ⟨a, rfl⟩
    exact ⟨-a, (DirectSum.of (SmoothForm E M) 0).map_neg a⟩

private local instance degreeZeroCommRing : CommRing ↥(degreeZeroSubring (E := E) (M := M)) where
  __ := Subring.toRing (degreeZeroSubring (E := E) (M := M))
  mul_comm x y := by
    obtain ⟨a, ha⟩ := x.property
    apply Subtype.ext
    change x.val * y.val = y.val * x.val
    rw [← ha]
    exact (zeroForm_commute a y.val).eq

private def degreeZeroIncl : ↥(degreeZeroSubring (E := E) (M := M)) →+* SmoothExteriorRing E M :=
  (degreeZeroSubring (E := E) (M := M)).subtype

local notation "zIncl" => degreeZeroIncl (E := E) (M := M)

private def toDegreeZero (a : SmoothForm E M 0) : ↥(degreeZeroSubring (E := E) (M := M)) :=
  ⟨DirectSum.of (SmoothForm E M) 0 a, ⟨a, rfl⟩⟩

private theorem map_toDegreeZero_subtype {ι κ : Type*} (A : Matrix ι κ (SmoothForm E M 0)) :
    (A.map (toDegreeZero (E := E) (M := M))).map zIncl = ofHomogeneous A := by
  ext1 i j
  exact (ofHomogeneous_apply A i j).symm

private theorem toDegreeZero_wedge {ι κ ν : Type*} [Fintype κ]
    (A : Matrix ι κ (SmoothForm E M 0)) (B : Matrix κ ν (SmoothForm E M 0)) :
    A.map (toDegreeZero (E := E) (M := M)) * B.map (toDegreeZero (E := E) (M := M)) = (wedge A B).map (toDegreeZero (E := E) (M := M)) := by
  have h : (A.map (toDegreeZero (E := E) (M := M)) * B.map (toDegreeZero (E := E) (M := M))).map zIncl =
      ((wedge A B).map (toDegreeZero (E := E) (M := M))).map zIncl := by
    rw [Matrix.map_mul, map_toDegreeZero_subtype, map_toDegreeZero_subtype, map_toDegreeZero_subtype,
      ofHomogeneous_wedge]
  ext1 i j
  exact Subtype.ext (congrArg (fun x => x i j) h)

private theorem toDegreeZero_of_wedge_eq {i j k : Type*} [Fintype j]
    {s : Matrix i j (SmoothForm E M 0)} {t : Matrix j k (SmoothForm E M 0)}
    {r : Matrix i k (SmoothForm E M 0)} (h : wedge s t = r) :
    s.map (toDegreeZero (E := E) (M := M)) * t.map (toDegreeZero (E := E) (M := M)) = r.map (toDegreeZero (E := E) (M := M)) := by
  rw [toDegreeZero_wedge, h]

variable [IsManifold 𝓘(ℝ, E) ∞ M]
variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

omit [IsManifold 𝓘(ℝ, E) ∞ M] in
private theorem wedge_zero_projector {α : Type*} [Fintype α] :
    wedge (0 : Matrix α α (SmoothForm E M 0)) (0 : Matrix α α (SmoothForm E M 0)) = 0 := by
  ext1 i j
  simp only [wedge_apply, Matrix.zero_apply]
  have h : (0 : SmoothForm E M 0).wedge 0 = 0 := (SmoothForm.wedgeFixedRight (0 : SmoothForm E M 0) (k := 0)).map_zero
  simp only [h, Finset.sum_const_zero]

set_option maxHeartbeats 650000 in
/-- Smooth projectors related by smooth mutually inverse maps of their image
bundles have the identical genuine de Rham Chern character. This formulation
records the maps as rectangular smooth matrices supported by the projectors. -/
public theorem projectorChernClass_of_isomorphic_images
    {p : Matrix ι ι (SmoothForm E M 0)} {q : Matrix κ κ (SmoothForm E M 0)}
    (hp : wedge p p = p) (hq : wedge q q = q)
    (u : Matrix κ ι (SmoothForm E M 0)) (v : Matrix ι κ (SmoothForm E M 0))
    (hup : wedge u p = u) (hqu : wedge q u = u) (hpv : wedge p v = v) (hvq : wedge v q = v)
    (huv : wedge u v = q) (hvu : wedge v u = p) (n : ℕ) :
    projectorChernClass p hp n = projectorChernClass q hq n := by
  let A := ↥(degreeZeroSubring (E := E) (M := M))
  let f : A →+* SmoothExteriorRing E M := zIncl
  let G := Polynomial.mapRingHom f
  obtain ⟨Q, hQ, he₀, he₁⟩ :=
    polynomial_stabilized_projector_path (p.map (toDegreeZero (E := E) (M := M))) (q.map (toDegreeZero (E := E) (M := M)))
      (u.map (toDegreeZero (E := E) (M := M))) (v.map (toDegreeZero (E := E) (M := M))) (toDegreeZero_of_wedge_eq hp) (toDegreeZero_of_wedge_eq hq)
      (toDegreeZero_of_wedge_eq hup) (toDegreeZero_of_wedge_eq hqu) (toDegreeZero_of_wedge_eq hpv) (toDegreeZero_of_wedge_eq hvq) (toDegreeZero_of_wedge_eq huv) (toDegreeZero_of_wedge_eq hvu)
  let P : Matrix (ι ⊕ κ) (ι ⊕ κ) (Polynomial (SmoothExteriorRing E M)) := Q.map G
  have hP : P * P = P := by
    change Q.map G * Q.map G = Q.map G
    rw [← Matrix.map_mul (f := G), hQ]
  have hc (i j : ι ⊕ κ) (k : ℕ) : ∃ a : SmoothForm E M 0,
      DirectSum.of (SmoothForm E M) 0 a = (P i j).coeff k := by
    change ∃ a : SmoothForm E M 0, DirectSum.of (SmoothForm E M) 0 a = ((Q i j).map f).coeff k
    rw [coeff_map]
    exact ((Q i j).coeff k).property
  let p₀ : Matrix (ι ⊕ κ) (ι ⊕ κ) (SmoothForm E M 0) := fromBlocks p 0 0 0
  let p₁ : Matrix (ι ⊕ κ) (ι ⊕ κ) (SmoothForm E M 0) := fromBlocks 0 0 0 q
  have he₀' (i j : ι ⊕ κ) : (P i j).eval 0 = ofHomogeneous p₀ i j := by
    change ((Q i j).map f).eval 0 = _
    rw [eval_zero_map]
    have he := congrArg (fun m => m i j) he₀
    change (Q i j).eval 0 = _ at he
    rw [he]
    cases i <;> cases j <;> simp [p₀, Matrix.fromBlocks, ofHomogeneous_apply, f, degreeZeroIncl, toDegreeZero]
    rfl
  have he₁' (i j : ι ⊕ κ) : (P i j).eval 1 = ofHomogeneous p₁ i j := by
    change ((Q i j).map f).eval 1 = _
    rw [eval_one_map]
    have he := congrArg (fun m => m i j) he₁
    change (Q i j).eval 1 = _ at he
    rw [he]
    cases i <;> cases j <;> simp [p₁, Matrix.fromBlocks, ofHomogeneous_apply, f, degreeZeroIncl, toDegreeZero]
    rfl
  have hzero₀ : wedge (0 : Matrix ι ι (SmoothForm E M 0)) (0 : Matrix ι ι (SmoothForm E M 0)) = 0 := wedge_zero_projector
  have hzero₁ : wedge (0 : Matrix κ κ (SmoothForm E M 0)) (0 : Matrix κ κ (SmoothForm E M 0)) = 0 := wedge_zero_projector
  have hp₀ : wedge p₀ p₀ = p₀ := wedge_projector_blockDiagonal hp hzero₁
  have hp₁ : wedge p₁ p₁ = p₁ := wedge_projector_blockDiagonal hzero₀ hq
  have ht := projectorChernClass_polynomialPath p₀ p₁ hp₀ hp₁ P hP hc he₀' he₁' n
  have hk₀ : projectorChernClass p₀ hp₀ n = projectorChernClass p hp n := by
    rw [projectorChernClass_blockDiagonal hp hzero₁ n, projectorChernClass_zero, add_zero]
  have hk₁ : projectorChernClass p₁ hp₁ n = projectorChernClass q hq n := by
    rw [projectorChernClass_blockDiagonal hzero₀ hq n, projectorChernClass_zero, zero_add]
  exact hk₀.symm.trans (ht.symm.trans hk₁)

end
end TruthMines.Core.AlgebraicGeometry.Hodge.SmoothFormMatrix

namespace TruthMines.Core.AlgebraicGeometry.Hodge.SmoothFormMatrix

open scoped DirectSum ContDiff Manifold

noncomputable section

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [FiniteDimensional ℝ E]

private theorem wedgeZero_assoc {l m n o : Type*} [Fintype m] [Fintype n]
    (a : Matrix l m (SmoothForm E M 0)) (b : Matrix m n (SmoothForm E M 0))
    (c : Matrix n o (SmoothForm E M 0)) :
    wedge (wedge a b) c = wedge a (wedge b c) := by
  apply ofHomogeneous_injective
  change ofHomogeneous (wedge (wedge a b) c) = ofHomogeneous (wedge a (wedge b c))
  simp only [ofHomogeneous_wedge, Matrix.mul_assoc]

variable [IsManifold 𝓘(ℝ, E) ∞ M]
variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- Algebraically equivalent smooth idempotents have identical Chern-character
components. Two rectangular factorizations of the projectors suffice; the
factors can be normalized to have support in the projector images. -/
public theorem projectorChernClass_of_rectangular_factorization
    {p : Matrix ι ι (SmoothForm E M 0)} {q : Matrix κ κ (SmoothForm E M 0)}
    (hp : wedge p p = p) (hq : wedge q q = q)
    (u : Matrix κ ι (SmoothForm E M 0)) (v : Matrix ι κ (SmoothForm E M 0))
    (huv : wedge u v = q) (hvu : wedge v u = p) (n : ℕ) :
    projectorChernClass p hp n = projectorChernClass q hq n := by
  let U := wedge u p
  let V := wedge v q
  have hu : wedge q u = wedge u p := by
    rw [← huv, ← hvu, wedgeZero_assoc]
  have hv : wedge p v = wedge v q := by
    rw [← hvu, ← huv, wedgeZero_assoc]
  have huP : wedge U p = U := by
    dsimp only [U]
    rw [wedgeZero_assoc, hp]
  have hqU : wedge q U = U := by
    dsimp only [U]
    rw [← wedgeZero_assoc, hu, wedgeZero_assoc, hp]
  have hpV : wedge p V = V := by
    dsimp only [V]
    rw [← wedgeZero_assoc, hv, wedgeZero_assoc, hq]
  have hvQ : wedge V q = V := by
    dsimp only [V]
    rw [wedgeZero_assoc, hq]
  have hUV : wedge U V = q := by
    calc
      _ = wedge u (wedge (wedge p v) q) := by
        dsimp only [U, V]
        rw [wedgeZero_assoc, wedgeZero_assoc p v q]
      _ = wedge u (wedge v q) := by rw [hv, wedgeZero_assoc, hq]
      _ = q := by rw [← wedgeZero_assoc, huv, hq]
  have hVU : wedge V U = p := by
    calc
      _ = wedge v (wedge (wedge q u) p) := by
        dsimp only [V, U]
        rw [wedgeZero_assoc, wedgeZero_assoc q u p]
      _ = wedge v (wedge u p) := by rw [hu, wedgeZero_assoc, hp]
      _ = p := by rw [← wedgeZero_assoc, hvu, hp]
  exact projectorChernClass_of_isomorphic_images hp hq U V huP hqU hpV hvQ hUV hVU n

end
end TruthMines.Core.AlgebraicGeometry.Hodge.SmoothFormMatrix
