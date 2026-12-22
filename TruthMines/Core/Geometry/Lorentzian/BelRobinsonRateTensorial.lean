module

public import TruthMines.Core.Geometry.Lorentzian.BelRobinsonDivergence
public import TruthMines.Core.Geometry.Lorentzian.BelRobinsonMultilinear
public import Mathlib.Geometry.Manifold.VectorBundle.Tensoriality
/-! # Tensoriality of the corrected derivative of the physical superenergy -/
@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Bundle FiberBundle
open scoped Manifold ContDiff
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.CurvatureOperator
namespace TruthMines.Core.Geometry.Lorentzian.BelRobinson
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "I₀" => 𝓘(ℝ,E)
local notation "Fld" => PseudoRiemannianMetric.TangentField I₀ M

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
/-- Subtracting the derivative of its vector argument makes a scalar
covector derivative depend only on the germ's point value. Extra pointwise
linear corrections (from the other slots of a larger tensor) preserve it. -/
private theorem covector_corrected (D : CovariantDerivative I₀ E (TangentSpace I₀ : M → Type _))
    {p : M} (t : TangentSpace I₀ p) (A : (q : M) → TangentSpace I₀ q →ₗ[ℝ] ℝ)
    (L : TangentSpace I₀ p →ₗ[ℝ] ℝ)
    (hA : ∀ X : Fld, MDiffAt (T% X) p → MDifferentiableAt I₀ 𝓘(ℝ,ℝ) (fun q => A q (X q)) p) :
    TensorialAt I₀ E (fun X : Fld =>
      mvfderiv I₀ (fun q => A q (X q)) p t - A p (D X p t) - L (X p)) p := by
  constructor
  · intro f X hf hX
    have w : (fun q => A q ((f • X) q)) = f * (fun q => A q (X q)) := by
      funext q
      change A q (f q • X q) = f q * A q (X q)
      rw [map_smul,smul_eq_mul]
    rw [w,mvfderiv_mul hf (hA X hX),D.isCovariantDerivativeOnUniv.leibniz hX hf]
    change _ - A p _ - L (f p • X p) = f p * _
    simp only [add_apply,smul_apply,ContinuousLinearMap.smulRight_apply,map_add,map_smul,smul_eq_mul]
    ring
  · intro X Y hX hY
    have w : (fun q => A q ((X+Y) q)) = (fun q => A q (X q)) + (fun q => A q (Y q)) := by
      funext q
      exact map_add (A q) _ _
    rw [w,mvfderiv_add (hA X hX) (hA Y hY),D.isCovariantDerivativeOnUniv.add hX hY]
    simp only [add_apply,Pi.add_apply,map_add]
    ring
/-- The covariant rate is tensorial in its first field for differentiable test germs. -/
theorem physicalRate_tensorial_first (g : LorentzianMetric I₀ M)
    (D : CovariantDerivative I₀ E (TangentSpace I₀ : M → Type _))
    (hs : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn E ∞ D.toFun U) (ht : D.torsion = 0)
    {p : M} (t : TangentSpace I₀ p)
    (hB : ∀ A B C K : Fld, MDiffAt (T% A) p → MDiffAt (T% B) p → MDiffAt (T% C) p → MDiffAt (T% K) p →
      MDifferentiableAt I₀ 𝓘(ℝ,ℝ) (fun q => belRobinson g (loweredRiemann g.toPseudoRiemannianMetric D hs ht q) (A q) (B q) (C q) (K q)) p)
    (Y Z V : Fld) (dY : MDiffAt (T% Y) p) (dZ : MDiffAt (T% Z) p) (dV : MDiffAt (T% V) p) :
    TensorialAt I₀ E (fun S : Fld => physicalCovariantRate g D hs ht S Y Z V p t) p := by
  let B (q : M) := asFour g (loweredRiemann g.toPseudoRiemannianMetric D hs ht q)
  let A (q : M) := (B q).toLinearMap ![0,Y q,Z q,V q] (0 : Fin 4)
  let L := (B p).toLinearMap ![0,D Y p t,Z p,V p] (0 : Fin 4) +
    (B p).toLinearMap ![0,Y p,D Z p t,V p] (0 : Fin 4) +
    (B p).toLinearMap ![0,Y p,Z p,D V p t] (0 : Fin 4)
  have da (S : Fld) (ds : MDiffAt (T% S) p) : MDifferentiableAt I₀ 𝓘(ℝ,ℝ) (fun q => A q (S q)) p := by
    simpa only [A,CovariantFour.eval_slot0,B,asFour_eval] using hB S Y Z V ds dY dZ dV
  have h := covector_corrected D t A L da
  have e : (fun S : Fld => physicalCovariantRate g D hs ht S Y Z V p t) =
      (fun S : Fld => mvfderiv I₀ (fun q => A q (S q)) p t - A p (D S p t) - L (S p)) := by
    funext S
    simp only [physicalCovariantRate,A,L,B,CovariantFour.eval_slot0,asFour_eval,LinearMap.add_apply]
    ring
  rw [e]
  exact h

/-- The covariant rate is tensorial in its second field for differentiable test germs. -/
theorem physicalRate_tensorial_second (g : LorentzianMetric I₀ M)
    (D : CovariantDerivative I₀ E (TangentSpace I₀ : M → Type _))
    (hs : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn E ∞ D.toFun U) (ht : D.torsion = 0)
    {p : M} (t : TangentSpace I₀ p)
    (hB : ∀ A B C K : Fld, MDiffAt (T% A) p → MDiffAt (T% B) p → MDiffAt (T% C) p → MDiffAt (T% K) p →
      MDifferentiableAt I₀ 𝓘(ℝ,ℝ) (fun q => belRobinson g (loweredRiemann g.toPseudoRiemannianMetric D hs ht q) (A q) (B q) (C q) (K q)) p)
    (X Z V : Fld) (dX : MDiffAt (T% X) p) (dZ : MDiffAt (T% Z) p) (dV : MDiffAt (T% V) p) :
    TensorialAt I₀ E (fun S : Fld => physicalCovariantRate g D hs ht X S Z V p t) p := by
  let B (q : M) := asFour g (loweredRiemann g.toPseudoRiemannianMetric D hs ht q)
  let A (q : M) := (B q).toLinearMap ![X q,0,Z q,V q] (1 : Fin 4)
  let L := (B p).toLinearMap ![D X p t,0,Z p,V p] (1 : Fin 4) +
    (B p).toLinearMap ![X p,0,D Z p t,V p] (1 : Fin 4) +
    (B p).toLinearMap ![X p,0,Z p,D V p t] (1 : Fin 4)
  have da (S : Fld) (ds : MDiffAt (T% S) p) : MDifferentiableAt I₀ 𝓘(ℝ,ℝ) (fun q => A q (S q)) p := by
    simpa only [A,CovariantFour.eval_slot1,B,asFour_eval] using hB X S Z V dX ds dZ dV
  have h := covector_corrected D t A L da
  have e : (fun S : Fld => physicalCovariantRate g D hs ht X S Z V p t) =
      (fun S : Fld => mvfderiv I₀ (fun q => A q (S q)) p t - A p (D S p t) - L (S p)) := by
    funext S
    simp only [physicalCovariantRate,A,L,B,CovariantFour.eval_slot1,asFour_eval,LinearMap.add_apply]
    ring
  rw [e]
  exact h

/-- The covariant rate is tensorial in its third field for differentiable test germs. -/
theorem physicalRate_tensorial_third (g : LorentzianMetric I₀ M)
    (D : CovariantDerivative I₀ E (TangentSpace I₀ : M → Type _))
    (hs : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn E ∞ D.toFun U) (ht : D.torsion = 0)
    {p : M} (t : TangentSpace I₀ p)
    (hB : ∀ A B C K : Fld, MDiffAt (T% A) p → MDiffAt (T% B) p → MDiffAt (T% C) p → MDiffAt (T% K) p →
      MDifferentiableAt I₀ 𝓘(ℝ,ℝ) (fun q => belRobinson g (loweredRiemann g.toPseudoRiemannianMetric D hs ht q) (A q) (B q) (C q) (K q)) p)
    (X Y V : Fld) (dX : MDiffAt (T% X) p) (dY : MDiffAt (T% Y) p) (dV : MDiffAt (T% V) p) :
    TensorialAt I₀ E (fun S : Fld => physicalCovariantRate g D hs ht X Y S V p t) p := by
  let B (q : M) := asFour g (loweredRiemann g.toPseudoRiemannianMetric D hs ht q)
  let A (q : M) := (B q).toLinearMap ![X q,Y q,0,V q] (2 : Fin 4)
  let L := (B p).toLinearMap ![D X p t,Y p,0,V p] (2 : Fin 4) +
    (B p).toLinearMap ![X p,D Y p t,0,V p] (2 : Fin 4) +
    (B p).toLinearMap ![X p,Y p,0,D V p t] (2 : Fin 4)
  have da (S : Fld) (ds : MDiffAt (T% S) p) : MDifferentiableAt I₀ 𝓘(ℝ,ℝ) (fun q => A q (S q)) p := by
    simpa only [A,CovariantFour.eval_slot2,B,asFour_eval] using hB X Y S V dX dY ds dV
  have h := covector_corrected D t A L da
  have e : (fun S : Fld => physicalCovariantRate g D hs ht X Y S V p t) =
      (fun S : Fld => mvfderiv I₀ (fun q => A q (S q)) p t - A p (D S p t) - L (S p)) := by
    funext S
    simp only [physicalCovariantRate,A,L,B,CovariantFour.eval_slot2,asFour_eval,LinearMap.add_apply]
    ring
  rw [e]
  exact h

/-- The covariant rate is tensorial in its fourth field for differentiable test germs. -/
theorem physicalRate_tensorial_fourth (g : LorentzianMetric I₀ M)
    (D : CovariantDerivative I₀ E (TangentSpace I₀ : M → Type _))
    (hs : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn E ∞ D.toFun U) (ht : D.torsion = 0)
    {p : M} (t : TangentSpace I₀ p)
    (hB : ∀ A B C K : Fld, MDiffAt (T% A) p → MDiffAt (T% B) p → MDiffAt (T% C) p → MDiffAt (T% K) p →
      MDifferentiableAt I₀ 𝓘(ℝ,ℝ) (fun q => belRobinson g (loweredRiemann g.toPseudoRiemannianMetric D hs ht q) (A q) (B q) (C q) (K q)) p)
    (X Y Z : Fld) (dX : MDiffAt (T% X) p) (dY : MDiffAt (T% Y) p) (dZ : MDiffAt (T% Z) p) :
    TensorialAt I₀ E (fun S : Fld => physicalCovariantRate g D hs ht X Y Z S p t) p := by
  let B (q : M) := asFour g (loweredRiemann g.toPseudoRiemannianMetric D hs ht q)
  let A (q : M) := (B q).toLinearMap ![X q,Y q,Z q,0] (3 : Fin 4)
  let L := (B p).toLinearMap ![D X p t,Y p,Z p,0] (3 : Fin 4) +
    (B p).toLinearMap ![X p,D Y p t,Z p,0] (3 : Fin 4) +
    (B p).toLinearMap ![X p,Y p,D Z p t,0] (3 : Fin 4)
  have da (S : Fld) (ds : MDiffAt (T% S) p) : MDifferentiableAt I₀ 𝓘(ℝ,ℝ) (fun q => A q (S q)) p := by
    simpa only [A,CovariantFour.eval_slot3,B,asFour_eval] using hB X Y Z S dX dY dZ ds
  have h := covector_corrected D t A L da
  have e : (fun S : Fld => physicalCovariantRate g D hs ht X Y Z S p t) =
      (fun S : Fld => mvfderiv I₀ (fun q => A q (S q)) p t - A p (D S p t) - L (S p)) := by
    funext S
    simp only [physicalCovariantRate,A,L,B,CovariantFour.eval_slot3,asFour_eval,LinearMap.add_apply]
    ring
  rw [e]
  exact h

end TruthMines.Core.Geometry.Lorentzian.BelRobinson
