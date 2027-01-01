module

public import TruthMines.Core.AlgebraicGeometry.Hodge.ChernWeil.ExteriorRing
public import TruthMines.Core.AlgebraicGeometry.Hodge.ChernWeil.MatrixForms
public import TruthMines.Core.AlgebraicGeometry.Hodge.ChernWeil.ProjectorTrace
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Chern–Weil representatives of smooth projectors

The actual matrix of the exterior derivative of an idempotent is
off-diagonal. Its odd trace vanishes, which proves closure of the even
projector-curvature traces in all degrees, including degree zero.

The normalized idempotent formula is that of Karoubi, *Lectures on
K-Theory*, lecture 1, p. 4. This module works with each smooth
projector separately; independence of the chosen bundle splitting
and tensor-product multiplicativity are separate results.
-/

namespace TruthMines.Core.AlgebraicGeometry.Hodge.SmoothFormMatrix

open scoped DirectSum ContDiff Manifold

noncomputable section

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [FiniteDimensional ℝ E]
  {ι κ ν : Type*}

omit [IsManifold 𝓘(ℝ, E) ∞ M] [FiniteDimensional ℝ E] in
private theorem of_cast_degree {k l : ℕ} (h : k = l) (a : SmoothForm E M k) :
    DirectSum.of (SmoothForm E M) l (cast (congrArg (SmoothForm E M) h) a) =
      DirectSum.of (SmoothForm E M) k a := by
  cases h
  rfl

omit [IsManifold 𝓘(ℝ, E) ∞ M] in
/-- Genuine zero-forms are central in the exterior ring. -/
public theorem zeroForm_commute (a : SmoothForm E M 0) (x : SmoothExteriorRing E M) :
    Commute (DirectSum.of (SmoothForm E M) 0 a) x := by
  refine DirectSum.induction_on x ?_ ?_ ?_
  · exact Commute.zero_right _
  · intro k b
    show DirectSum.of (SmoothForm E M) 0 a * DirectSum.of (SmoothForm E M) k b =
      DirectSum.of (SmoothForm E M) k b * DirectSum.of (SmoothForm E M) 0 a
    rw [smoothExterior_of_mul, smoothExterior_of_mul,
      ← of_cast_degree (Nat.add_comm k 0) (b.wedge a)]
    have h := SmoothForm.wedge_swap a b
    simp only [Nat.zero_mul, pow_zero, one_smul] at h
    rw [h]
  · intro x y hx hy
    exact hx.add_right hy

/-- The native matrix over the exterior ring determined by a homogeneous form matrix. -/
public def ofHomogeneous {k : ℕ} (a : Matrix ι κ (SmoothForm E M k)) :
    Matrix ι κ (SmoothExteriorRing E M) :=
  a.map (DirectSum.of (SmoothForm E M) k)

omit [IsManifold 𝓘(ℝ, E) ∞ M] [FiniteDimensional ℝ E] in
/-- Extracting an entry of the homogeneous matrix inserts the same form in the exterior ring. -/
@[simp] public theorem ofHomogeneous_apply {k : ℕ} (a : Matrix ι κ (SmoothForm E M k))
    (i : ι) (j : κ) :
    ofHomogeneous a i j = DirectSum.of (SmoothForm E M) k (a i j) := by
  simp [ofHomogeneous]

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] in
/-- A homogeneous matrix form is recovered from its grading component. -/
public theorem ofHomogeneous_injective {k : ℕ} :
    Function.Injective (fun x : Matrix ι κ (SmoothForm E M k) => ofHomogeneous x) := by
  intro a b h
  apply Matrix.ext
  intro i j
  apply DirectSum.of_injective (β := SmoothForm E M) k
  simpa only [ofHomogeneous_apply] using congrArg (fun x => x i j) h

omit [IsManifold 𝓘(ℝ, E) ∞ M] in
/-- Homogeneous inclusion of form matrices preserves addition. -/
public theorem ofHomogeneous_add {k : ℕ} (a b : Matrix ι κ (SmoothForm E M k)) :
    ofHomogeneous (a + b) = ofHomogeneous a + ofHomogeneous b := by
  apply Matrix.ext
  intro i j
  exact map_add (DirectSum.of (SmoothForm E M) k) (a i j) (b i j)

omit [IsManifold 𝓘(ℝ, E) ∞ M] in
/-- Homogeneous matrix products are the genuine geometric matrix wedge. -/
public theorem ofHomogeneous_wedge {k l : ℕ} [Fintype κ]
    (a : Matrix ι κ (SmoothForm E M k)) (b : Matrix κ ν (SmoothForm E M l)) :
    ofHomogeneous (wedge a b) = ofHomogeneous a * ofHomogeneous b := by
  apply Matrix.ext
  intro i j
  simp only [ofHomogeneous, Matrix.map_apply, wedge_apply, Matrix.mul_apply, map_sum]
  apply Finset.sum_congr rfl
  intro h _
  exact (smoothExterior_of_mul (a i h) (b h j)).symm

omit [IsManifold 𝓘(ℝ, E) ∞ M] in
private theorem zeroForm_matrix_trace_cyclic [Fintype ι] [DecidableEq ι]
    (p : Matrix ι ι (SmoothForm E M 0)) (x : Matrix ι ι (SmoothExteriorRing E M)) :
    Matrix.trace (ofHomogeneous p * x) = Matrix.trace (x * ofHomogeneous p) := by
  change (∑ i : ι, (ofHomogeneous p * x) i i) = ∑ i : ι, (x * ofHomogeneous p) i i
  simp only [Matrix.mul_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  exact (zeroForm_commute (p i j) (x j i)).eq

/-- Differentiating the idempotent equation gives the off-diagonal identity. -/
public theorem exteriorDerivative_projector [Fintype ι]
    {p : Matrix ι ι (SmoothForm E M 0)} (hp : wedge p p = p) :
    wedge (exteriorDerivative p) p + wedge p (exteriorDerivative p) = exteriorDerivative p := by
  have h := (exteriorDerivative_wedge p p).symm
  rw [hp, pow_zero, one_smul] at h
  have e (q : Matrix ι ι (SmoothForm E M 1)) (eq : 1 = 1) :
      q.map (cast (congrArg (SmoothForm E M) eq)) = q := by
    cases eq
    rfl
  simpa only [e] using h

omit [IsManifold 𝓘(ℝ, E) ∞ M] in
/-- A geometric idempotent remains idempotent in the exterior ring. -/
public theorem ofHomogeneous_projector [Fintype ι] [DecidableEq ι]
    {p : Matrix ι ι (SmoothForm E M 0)} (hp : wedge p p = p) :
    ofHomogeneous p * ofHomogeneous p = ofHomogeneous p := by
  exact (ofHomogeneous_wedge p p).symm.trans (congrArg (fun z => ofHomogeneous z) hp)

set_option maxHeartbeats 600000 in
/-- The projector derivative is off-diagonal in the actual matrix exterior ring. -/
public theorem ofHomogeneous_derivative_projector [Fintype ι] [DecidableEq ι]
    {p : Matrix ι ι (SmoothForm E M 0)} (hp : wedge p p = p) :
    let q := ofHomogeneous p
    let t := ofHomogeneous (exteriorDerivative p)
    q * t + t * q = t := by
  intro q t
  let u : Matrix ι ι (SmoothForm E M 1) := wedge (exteriorDerivative p) p
  let v : Matrix ι ι (SmoothForm E M 1) := wedge p (exteriorDerivative p)
  have h0 : u + v = exteriorDerivative p := exteriorDerivative_projector hp
  have hu : ofHomogeneous u = t * q := ofHomogeneous_wedge (exteriorDerivative p) p
  have hv : ofHomogeneous v = q * t := ofHomogeneous_wedge p (exteriorDerivative p)
  have h' : ofHomogeneous u + ofHomogeneous v = t :=
    (ofHomogeneous_add u v).symm.trans
      (congrArg (fun z : Matrix ι ι (SmoothForm E M 1) => ofHomogeneous z) h0)
  rw [hu, hv] at h'
  exact (add_comm (q * t) (t * q)).trans h'

/-- The trace of every odd exterior power of the derivative of an actual smooth projector vanishes. -/
public theorem projector_exteriorDerivative_odd_trace [Fintype ι] [DecidableEq ι]
    {p : Matrix ι ι (SmoothForm E M 0)} (hp : wedge p p = p) (n : ℕ) :
    let t : Matrix ι ι (SmoothExteriorRing E M) := ofHomogeneous (exteriorDerivative p)
    Matrix.trace (t ^ (2 * n + 1)) = (0 : SmoothExteriorRing E M) := by
  intro t
  let q : Matrix ι ι (SmoothExteriorRing E M) := ofHomogeneous p
  have hq : q * q = q := ofHomogeneous_projector hp
  have ht : q * t + t * q = t := ofHomogeneous_derivative_projector hp
  have hc (x : Matrix ι ι (SmoothExteriorRing E M)) :
      Matrix.trace (q * x) = Matrix.trace (x * q) := zeroForm_matrix_trace_cyclic p x
  exact trace_odd_power_of_projector (R := SmoothExteriorRing E M) (ι := ι) (p := q) (s := t)
    hq ht hc n

omit [IsManifold 𝓘(ℝ, E) ∞ M] [FiniteDimensional ℝ E] in
private theorem ofHomogeneous_cast {k l : ℕ} (h : k = l) (a : Matrix ι κ (SmoothForm E M k)) :
    ofHomogeneous (a.map (cast (congrArg (SmoothForm E M) h))) = ofHomogeneous a := by
  cases h
  rfl

omit [IsManifold 𝓘(ℝ, E) ∞ M] [FiniteDimensional ℝ E] in
private theorem ofHomogeneous_trace {k : ℕ} [Fintype ι] (a : Matrix ι ι (SmoothForm E M k)) :
    Matrix.trace (ofHomogeneous a) = DirectSum.of (SmoothForm E M) k (Matrix.trace a) := by
  change (∑ i : ι, DirectSum.of (SmoothForm E M) k (a i i)) =
    DirectSum.of (SmoothForm E M) k (∑ i : ι, a i i)
  exact (map_sum (DirectSum.of (SmoothForm E M) k) (fun i => a i i) Finset.univ).symm

omit [IsManifold 𝓘(ℝ, E) ∞ M] in
private theorem wedge_zero_right {k l : ℕ} [Fintype κ] (a : Matrix ι κ (SmoothForm E M k)) :
    wedge a (0 : Matrix κ ν (SmoothForm E M l)) = 0 := by
  apply Matrix.ext
  intro i j
  simp only [wedge_apply, Matrix.zero_apply]
  change (∑ h : κ, (SmoothForm.wedgeFixedLeft (l := l) (a i h)) 0) = 0
  simp

omit [IsManifold 𝓘(ℝ, E) ∞ M] in
private theorem wedge_zero_left {k l : ℕ} [Fintype κ] (b : Matrix κ ν (SmoothForm E M l)) :
    wedge (0 : Matrix ι κ (SmoothForm E M k)) b = 0 := by
  apply Matrix.ext
  intro i j
  simp only [wedge_apply, Matrix.zero_apply]
  change (∑ h : κ, (SmoothForm.wedgeFixedRight (k := k) (b h j)) 0) = 0
  simp

omit [IsManifold 𝓘(ℝ, E) ∞ M] [FiniteDimensional ℝ E] in
private theorem castMatrix_zero {k l : ℕ} (h : k = l) :
    (0 : Matrix ι κ (SmoothForm E M k)).map (cast (congrArg (SmoothForm E M) h)) = 0 := by
  cases h
  rfl

omit [FiniteDimensional ℝ E] in
private theorem d_matrix_d {k : ℕ} (a : Matrix ι κ (SmoothForm E M k)) :
    exteriorDerivative (exteriorDerivative a) = 0 := by
  apply Matrix.ext
  intro i j
  simp only [exteriorDerivative_apply, Matrix.zero_apply]
  exact SmoothForm.ext (a i j).exteriorDerivative_exteriorDerivative

private def matrixUnitForm (ι : Type*) [DecidableEq ι] :
    Matrix ι ι (SmoothForm E M 0) :=
  Matrix.of (fun i j => if i = j then constantZeroForm 1 else 0)

omit [FiniteDimensional ℝ E] in
private theorem unitForm_closed [DecidableEq ι] :
    exteriorDerivative (matrixUnitForm (E := E) (M := M) ι) = 0 := by
  apply Matrix.ext
  intro i j
  simp only [exteriorDerivative_apply, Matrix.zero_apply, matrixUnitForm, Matrix.of_apply]
  split
  · exact constantZeroForm_exteriorDerivative 1
  · exact (SmoothForm.exteriorDerivativeLinear (E := E) (M := M) 0).map_zero

omit [IsManifold 𝓘(ℝ, E) ∞ M] in
private theorem ofHomogeneous_unitForm [DecidableEq ι] :
    ofHomogeneous (matrixUnitForm (E := E) (M := M) ι) = 1 := by
  apply Matrix.ext
  intro i j
  change DirectSum.of (SmoothForm E M) 0 (if i = j then constantZeroForm 1 else 0) = _
  rw [Matrix.one_apply]
  split
  · exact (DirectSum.one_def (SmoothForm E M)).symm
  · exact (DirectSum.of (SmoothForm E M) 0).map_zero

private theorem closed_power_rep [Fintype ι] [DecidableEq ι]
    (a : Matrix ι ι (SmoothForm E M 1)) (ha : exteriorDerivative a = 0) (n : ℕ) :
    ∃ b : Matrix ι ι (SmoothForm E M n), exteriorDerivative b = 0 ∧
      ofHomogeneous b = (ofHomogeneous a) ^ n := by
  induction n with
  | zero =>
      exact ⟨matrixUnitForm ι, unitForm_closed, ofHomogeneous_unitForm.trans (pow_zero _).symm⟩
  | succ n ih =>
      obtain ⟨b, hb, hpow⟩ := ih
      refine ⟨wedge b a, ?_, ?_⟩
      · rw [exteriorDerivative_wedge, hb, ha, wedge_zero_left, wedge_zero_right,
          castMatrix_zero (Nat.add_right_comm n 1 1), smul_zero, add_zero]
      · rw [ofHomogeneous_wedge, hpow, pow_succ]

/-- For every smooth idempotent, each even projector-curvature trace is represented
by a genuine closed differential form, including the degree-zero trace. -/
public theorem projector_curvature_trace_closed [Fintype ι] [DecidableEq ι]
    {p : Matrix ι ι (SmoothForm E M 0)} (hp : wedge p p = p) (n : ℕ) :
    ∃ a : SmoothForm E M (0 + 2 * n), a.exteriorDerivative = 0 ∧
      DirectSum.of (SmoothForm E M) (0 + 2 * n) a =
        Matrix.trace (ofHomogeneous p * (ofHomogeneous (exteriorDerivative p)) ^ (2 * n)) := by
  obtain ⟨b, hb, hpow⟩ := closed_power_rep (exteriorDerivative p) (d_matrix_d p) (2 * n)
  refine ⟨Matrix.trace (wedge p b), ?_, ?_⟩
  · apply DirectSum.of_injective (β := SmoothForm E M) (0 + 2 * n + 1)
    rw [map_zero, ← trace_exteriorDerivative, exteriorDerivative_wedge, hb, wedge_zero_right,
      castMatrix_zero (Nat.add_assoc 0 (2 * n) 1).symm, smul_zero, add_zero,
      ← ofHomogeneous_trace, ofHomogeneous_cast (Nat.add_right_comm 0 1 (2 * n)),
      ofHomogeneous_wedge, hpow, ← pow_succ']
    exact projector_exteriorDerivative_odd_trace hp n
  · rw [← ofHomogeneous_trace, ofHomogeneous_wedge, hpow]

/-- The degree-`2n` component of the projector-curvature trace. -/
public def projectorCurvatureForm [Fintype ι] [DecidableEq ι]
    (p : Matrix ι ι (SmoothForm E M 0)) (n : ℕ) : SmoothForm E M (2 * n) :=
  (Matrix.trace (ofHomogeneous p * (ofHomogeneous (exteriorDerivative p)) ^ (2 * n))) (2 * n)

omit [FiniteDimensional ℝ E] in
private theorem cast_closed_form {k l : ℕ} (h : k = l) (a : SmoothForm E M k)
    (ha : a.exteriorDerivative = 0) :
    (cast (congrArg (SmoothForm E M) h) a).exteriorDerivative = 0 := by
  cases h
  exact ha

private theorem projectorCurvatureForm_data [Fintype ι] [DecidableEq ι]
    {p : Matrix ι ι (SmoothForm E M 0)} (hp : wedge p p = p) (n : ℕ) :
    (projectorCurvatureForm p n).exteriorDerivative = 0 ∧
      DirectSum.of (SmoothForm E M) (2 * n) (projectorCurvatureForm p n) =
        Matrix.trace (ofHomogeneous p * (ofHomogeneous (exteriorDerivative p)) ^ (2 * n)) := by
  obtain ⟨a, ha, he⟩ := projector_curvature_trace_closed hp n
  let h := Nat.zero_add (2 * n)
  let b : SmoothForm E M (2 * n) := cast (congrArg (SmoothForm E M) h) a
  have hb : DirectSum.of (SmoothForm E M) (2 * n) b = _ :=
    (of_cast_degree h a).trans he
  have hcoef := congrArg (fun a : SmoothExteriorRing E M => a (2 * n)) hb
  have hre : projectorCurvatureForm p n = b := by
    simpa [projectorCurvatureForm] using hcoef.symm
  rw [hre]
  exact ⟨cast_closed_form h a ha, hb⟩

/-- The canonical projector-curvature form is closed in every degree. -/
public theorem projectorCurvatureForm_closed [Fintype ι] [DecidableEq ι]
    {p : Matrix ι ι (SmoothForm E M 0)} (hp : wedge p p = p) (n : ℕ) :
    (projectorCurvatureForm p n).exteriorDerivative = 0 :=
  (projectorCurvatureForm_data hp n).1

/-- The coefficient form gives the entire homogeneous projector-curvature trace. -/
public theorem of_projectorCurvatureForm [Fintype ι] [DecidableEq ι]
    {p : Matrix ι ι (SmoothForm E M 0)} (hp : wedge p p = p) (n : ℕ) :
    DirectSum.of (SmoothForm E M) (2 * n) (projectorCurvatureForm p n) =
      Matrix.trace (ofHomogeneous p * (ofHomogeneous (exteriorDerivative p)) ^ (2 * n)) :=
  (projectorCurvatureForm_data hp n).2

/-- Karoubi's normalization for the homogeneous component of degree twice `n`. -/
public def chernNormalization (n : ℕ) : ℂ :=
  ((n.factorial : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) ^ n)⁻¹

/-- The explicit value of Karoubi's normalization. -/
public theorem chernNormalization_eq (n : ℕ) :
    chernNormalization n = ((n.factorial : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) ^ n)⁻¹ := by
  unfold chernNormalization
  rfl

private theorem normalization_mul_choose (c : ℂ) (hc : c ≠ 0) (i j : ℕ) :
    (((i + j).factorial : ℂ) * c ^ (i + j))⁻¹ * ((i + j).choose i : ℂ) =
      ((i.factorial : ℂ) * c ^ i)⁻¹ * ((j.factorial : ℂ) * c ^ j)⁻¹ := by
  have h : (↑((i + j).choose i) : ℂ) * (i.factorial : ℂ) * (j.factorial : ℂ) =
      ((i + j).factorial : ℂ) := by
    exact_mod_cast
      (show (i + j).choose i * i.factorial * j.factorial = (i + j).factorial from by
        simpa only [Nat.add_sub_cancel_left] using
          Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right i j))
  rw [pow_add]
  have hf (k : ℕ) : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  field_simp [hc, hf i, hf j, hf (i + j)]
  linear_combination h

/-- The factorial normalization absorbs precisely the tensor binomial coefficient. -/
public theorem chernNormalization_mul_choose (i j : ℕ) :
    chernNormalization (i + j) * ((i + j).choose i : ℂ) =
      chernNormalization i * chernNormalization j := by
  have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  exact normalization_mul_choose (2 * (Real.pi : ℂ) * Complex.I)
    (mul_ne_zero (mul_ne_zero (by norm_num) hp) Complex.I_ne_zero) i j

/-- The closed normalized form of degree twice `n` belonging to a smooth projector. -/
public def projectorChernClosedForm [Fintype ι] [DecidableEq ι]
    (p : Matrix ι ι (SmoothForm E M 0)) (hp : wedge p p = p) (n : ℕ) :
    ↥(closedForms (E := E) (M := M) (2 * n)) :=
  cast (congrArg (fun k => ↥(closedForms (E := E) (M := M) k)) (Nat.zero_add (2 * n)))
    (closedWedge (closedConstantZeroForm (chernNormalization n))
      ⟨projectorCurvatureForm p n, LinearMap.mem_ker.mpr (projectorCurvatureForm_closed hp n)⟩)

/-- In the exterior ring, normalization is multiplication by the complex constant. -/
public theorem of_projectorChernClosedForm [Fintype ι] [DecidableEq ι]
    (p : Matrix ι ι (SmoothForm E M 0)) (hp : wedge p p = p) (n : ℕ) :
    DirectSum.of (SmoothForm E M) (2 * n) (projectorChernClosedForm p hp n).val =
      smoothExteriorConstants (chernNormalization n) *
        Matrix.trace (ofHomogeneous p * (ofHomogeneous (exteriorDerivative p)) ^ (2 * n)) := by
  unfold projectorChernClosedForm
  rw [cast_closedForm_val (Nat.zero_add (2 * n)), of_cast_degree (Nat.zero_add (2 * n)),
    closedWedge_val, closedConstantZeroForm_val, ← smoothExterior_of_mul,
    ← smoothExteriorConstants_apply, of_projectorCurvatureForm hp n]

/-- In degree zero the normalized curvature trace is the trace of
the original projector. -/
public theorem projectorChernClosedForm_zero [Fintype ι] [DecidableEq ι]
    (p : Matrix ι ι (SmoothForm E M 0)) (hp : wedge p p = p) :
    (projectorChernClosedForm p hp 0).val = Matrix.trace p := by
  apply DirectSum.of_injective (β := SmoothForm E M) 0
  have h := of_projectorChernClosedForm p hp 0
  have hnorm : chernNormalization 0 = 1 := by norm_num [chernNormalization]
  simpa only [hnorm, Nat.mul_zero, pow_zero, mul_one, map_one, one_mul,
    Matrix.trace, Matrix.diag, ofHomogeneous_apply, ← map_sum] using h

/-- The normalized Chern–Weil class of a smooth projector in genuine de Rham cohomology. -/
public def projectorChernClass [Fintype ι] [DecidableEq ι]
    (p : Matrix ι ι (SmoothForm E M 0)) (hp : wedge p p = p) (n : ℕ) :
    SmoothDeRhamCohomology (E := E) (M := M) (2 * n) :=
  deRhamClass (projectorChernClosedForm p hp n)


/-- The Chern class is represented by the normalized closed projector form. -/
@[simp] public theorem projectorChernClass_eq [Fintype ι] [DecidableEq ι]
    (p : Matrix ι ι (SmoothForm E M 0)) (hp : wedge p p = p) (n : ℕ) :
    projectorChernClass p hp n = deRhamClass (projectorChernClosedForm p hp n) := by
  simp [projectorChernClass]

end

end TruthMines.Core.AlgebraicGeometry.Hodge.SmoothFormMatrix
