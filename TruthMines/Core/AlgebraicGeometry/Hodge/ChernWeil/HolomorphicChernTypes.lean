module

public import TruthMines.Core.AlgebraicGeometry.Hodge.ChernWeil.ChernConnectionGeometry
public import TruthMines.Core.AlgebraicGeometry.Hodge.ChernWeil.HolomorphicBundleCharts
public import Mathlib.Algebra.Algebra.RestrictScalars
import TruthMines.Core.AlgebraicGeometry.Hodge.HodgeCovectorWedge

/-!
# Hodge type of the geometric Chern character

The target uses the genuine de Rham character of a finite-rank native
holomorphic bundle over a compact complex manifold. See Demailly,
*Complex Analytic and Differential Geometry*, Chapter V, Theorem 12.4,
and Melrose, *Chern Character*, Proposition 45.
-/

@[expose] public section

namespace TruthMines.Core.AlgebraicGeometry.Hodge

open Bundle SmoothFormMatrix TorusHodge TorusHodge.Spectral TorusHodgeRiemann
open scoped ContDiff Manifold

noncomputable section

section WedgePowers

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
  [IsScalarTower ℝ ℂ E] [TopologicalSpace M] [ChartedSpace E M]

/-- Pointwise invariance of the actual form under simultaneous circle rotations. -/
private def CircleFixed {k : ℕ} (a : SmoothForm E M k) : Prop :=
  ∀ (x : M) (v : Fin k → E) (t : ℝ), a.field x (rotateSlots (E := E) v t) = a.field x v

private theorem circleFixed_iff_balanced (n : ℕ) (a : SmoothForm E M (2 * n)) :
    CircleFixed a ↔ a.HasHodgeType n := by
  rw [SmoothForm.hasHodgeType_iff_rotationCharacter]
  simp only [CircleFixed, weight, Nat.cast_mul, Nat.cast_ofNat, sub_self, mul_zero,
    smul_zero, Complex.exp_zero, one_mul]

omit [IsScalarTower ℝ ℂ E] in
private theorem circleFixed_degreeZero (p : SmoothForm E M 0) : CircleFixed p := by
  intro x v t
  rw [Subsingleton.elim (rotateSlots (E := E) v t) v]

omit [IsScalarTower ℝ ℂ E] in
private theorem circleFixed_cast {k l : ℕ} (h : k = l) (a : SmoothForm E M k)
    (ha : CircleFixed a) : CircleFixed (cast (congrArg (SmoothForm E M) h) a) := by
  cases h
  exact ha

omit [IsScalarTower ℝ ℂ E] in
private theorem circleFixed_sum {k : ℕ} {ι : Type*} (s : Finset ι) (a : ι → SmoothForm E M k)
    (ha : ∀ i ∈ s, CircleFixed (a i)) : CircleFixed (∑ i ∈ s, a i) := by
  intro x v t
  change evalForm x (rotateSlots v t) (∑ i ∈ s, a i) = evalForm x v (∑ i ∈ s, a i)
  rw [map_sum, map_sum]
  exact Finset.sum_congr rfl (fun i hi => ha i hi x v t)

variable [FiniteDimensional ℝ E]

omit [IsScalarTower ℝ ℂ E] in
private theorem circleFixed_wedge {k l : ℕ} {a : SmoothForm E M k} {b : SmoothForm E M l}
    (ha : CircleFixed a) (hb : CircleFixed b) : CircleFixed (a.wedge b) := by
  intro x v t
  let A : Alt k E := a.field x
  let B : Alt l E := b.field x
  change wedgeCovector A B (rotateSlots v t) = wedgeCovector A B v
  simpa only [one_mul] using wedgeCovector_rotation A B t 1 1
    (fun w => (ha x w t).trans (one_mul _).symm)
    (fun w => (hb x w t).trans (one_mul _).symm) v


omit [IsScalarTower ℝ ℂ E] in
private theorem circleFixed_matrixWedge {ι κ ν : Type*} [Fintype κ] {k l : ℕ}
    {a : Matrix ι κ (SmoothForm E M k)} {b : Matrix κ ν (SmoothForm E M l)}
    (ha : ∀ i j, CircleFixed (a i j)) (hb : ∀ i j, CircleFixed (b i j))
    (i : ι) (j : ν) : CircleFixed (wedge a b i j) := by
  rw [wedge_apply]
  exact circleFixed_sum _ _ fun h _ => circleFixed_wedge (ha i h) (hb h j)

variable [IsManifold 𝓘(ℝ,E) ∞ M]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The actual homogeneous projected trace, with the genuine wedge. -/
private def projectedCurvaturePowers (P : Matrix ι ι (SmoothForm E M 0))
    (F : Matrix ι ι (SmoothForm E M 2)) : (n : ℕ) → Matrix ι ι (SmoothForm E M (2 * n))
  | 0 => P
  | n+1 => wedge (projectedCurvaturePowers P F n) F

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] [IsManifold 𝓘(ℝ,E) ∞ M] in
private theorem of_projectedCurvaturePowers (P : Matrix ι ι (SmoothForm E M 0))
    (F : Matrix ι ι (SmoothForm E M 2)) (n : ℕ) :
    ofHomogeneous (projectedCurvaturePowers P F n) = ofHomogeneous P * (ofHomogeneous F)^n := by
  induction n with
  | zero => rw [projectedCurvaturePowers, pow_zero, mul_one]
  | succ n ih =>
      rw [projectedCurvaturePowers, ofHomogeneous_wedge, ih, pow_succ, mul_assoc]

omit [IsManifold 𝓘(ℝ,E) ∞ M] [DecidableEq ι] [IsScalarTower ℝ ℂ E] in
/-- A trace of projected powers with balanced curvature is balanced in its own degree. -/
private theorem circleFixed_traceProjectedPower (P : Matrix ι ι (SmoothForm E M 0))
    (F : Matrix ι ι (SmoothForm E M 2)) (hF : ∀ i j, CircleFixed (F i j)) (n : ℕ) :
    CircleFixed (Matrix.trace (projectedCurvaturePowers P F n)) := by
  have h (k : ℕ) : ∀ i j, CircleFixed (projectedCurvaturePowers P F k i j) := by
    induction k with
    | zero => exact fun i j => circleFixed_degreeZero (P i j)
    | succ k hk => exact circleFixed_matrixWedge hk hF
  change CircleFixed (∑ i, projectedCurvaturePowers P F n i i)
  exact circleFixed_sum _ _ fun i _ => h n i i


end WedgePowers

namespace WeightedBundleCharts

variable {E M ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
  [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [IsManifold 𝓘(ℂ,E) ∞ M]
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {V : M → Type*} [TopologicalSpace (TotalSpace (κ → ℂ) V)] [∀ x, TopologicalSpace (V x)]
  [∀ x, AddCommMonoid (V x)] [∀ x, Module ℝ (V x)] [∀ x, Module ℂ (V x)]
  [FiberBundle (κ → ℂ) V] [VectorBundle ℝ (κ → ℂ) V] [VectorBundle ℂ (κ → ℂ) V]
  [ContMDiffVectorBundle ∞ (κ → ℂ) V 𝓘(ℝ,E)] [ContMDiffVectorBundle ∞ (κ → ℂ) V 𝓘(ℂ,E)]

local notation "Charts" => WeightedBundleCharts (E := E) (κ := κ) V ι

/-- On the actual finite splitting of a native holomorphic bundle, the
induced Chern curvature yields balanced representatives of every component
of its existing geometric Chern character. -/
theorem holomorphicChernCurvature_representative (c : Charts) (n : ℕ) :
    ∃ α : ↥(closedForms (E := E) (M := M) (2 * n)),
      α.val.HasHodgeType n ∧
        deRhamClass α = projectorChernClass c.projector c.isProjector n := by
  let P := ofHomogeneous c.projector
  let F := ofHomogeneous (smoothMatrixCurvature c.ambientChernConnection)
  have hPath := geometricProjectedConnectionComparison
    c.projector c.globalChernAmbientDifference c.isProjector
    c.globalChernAmbientDifference_supported.1 c.globalChernAmbientDifference_supported.2
  rw [← show c.ambientChernConnection = ambientGrassmannConnection c.projector +
    c.globalChernAmbientDifference from rfl] at hPath
  have hPF : Commute P F := hPath.1
  have hP : P * P = P := ofHomogeneous_projector c.isProjector
  have hpow (n : ℕ) : P * P ^ n = P := by
    induction n with
    | zero => simp
    | succ n hn => rw [pow_succ, ← mul_assoc, hn, hP]
  let a := Matrix.trace (projectedCurvaturePowers c.projector c.projectedChernCurvature n)
  have ha : DirectSum.of (SmoothForm E M) (2 * n) a = Matrix.trace (P * F ^ n) := by
    let A := projectedCurvaturePowers c.projector c.projectedChernCurvature n
    change DirectSum.of (SmoothForm E M) (2 * n) (Matrix.trace A) = _
    rw [AddMonoidHom.map_trace]
    have hA : A.map (DirectSum.of (SmoothForm E M) (2 * n)) = ofHomogeneous A := by
      ext1 i j
      rw [Matrix.map_apply, ofHomogeneous_apply]
    rw [hA]
    have h := of_projectedCurvaturePowers c.projector c.projectedChernCurvature n
    change ofHomogeneous A = P * (ofHomogeneous c.projectedChernCurvature)^n at h
    rw [h, projectedChernCurvature, ofHomogeneous_wedge]
    change Matrix.trace (P * (F * P)^n) = _
    rw [← hPF.eq, hPF.mul_pow, ← mul_assoc, hpow]
  let p := projectorCurvatureForm c.projector n
  have hp : p.exteriorDerivative = 0 := projectorCurvatureForm_closed c.isProjector n
  obtain ⟨b, hb⟩ := hPath.2 n
  have hexact : DirectSum.of (SmoothForm E M) (2 * n) a -
      DirectSum.of (SmoothForm E M) (2 * n) p = smoothExteriorDifferential b := by
    rw [ha]
    exact hb
  have hclosed : a.exteriorDerivative = 0 := by
    let δ := smoothExteriorDifferential (E := E) (M := M)
    have h := congrArg δ hexact
    dsimp only [δ] at h
    rw [map_sub, smoothExteriorDifferential_of, smoothExteriorDifferential_of, hp, map_zero,
      sub_zero, smoothExteriorDifferential_sq] at h
    exact DirectSum.of_injective (β := SmoothForm E M) (2 * n + 1) (h.trans (map_zero _).symm)
  let ac : ↥(closedForms (E := E) (M := M) (2 * n)) := ⟨a, LinearMap.mem_ker.mpr hclosed⟩
  have ah : CircleFixed ac.val :=
    circleFixed_traceProjectedPower c.projector c.projectedChernCurvature
      (fun i j => (circleFixed_iff_balanced 1 _).2 (c.projectedChernCurvature_type11 i j)) n
  let z := closedConstantZeroForm (E := E) (M := M) (chernNormalization n)
  let h := Nat.zero_add (2 * n)
  let α := cast (congrArg (fun j => ↥(closedForms (E := E) (M := M) j)) h) (closedWedge z ac)
  refine ⟨α, (circleFixed_iff_balanced n α.val).1 ?_, ?_⟩
  · change CircleFixed ((cast _ (closedWedge z ac) : ↥(closedForms (E := E) (M := M) (2 * n))).val)
    rw [cast_closedForm_val h, closedWedge_val]
    exact circleFixed_cast h _ (circleFixed_wedge (circleFixed_degreeZero z.val) ah)
  · let C := smoothExteriorConstants (E := E) (M := M) (chernNormalization n)
    have ofCast {j k : ℕ} (e : j = k) (u : SmoothForm E M j) :
        DirectSum.of (SmoothForm E M) k (cast (congrArg (SmoothForm E M) e) u) =
          DirectSum.of (SmoothForm E M) j u := by
      cases e
      rfl
    have hn : DirectSum.of (SmoothForm E M) (2 * n) α.val =
        C * DirectSum.of (SmoothForm E M) (2 * n) a := by
      change DirectSum.of (SmoothForm E M) (2 * n) ((cast _ (closedWedge z ac) :
        ↥(closedForms (E := E) (M := M) (2 * n))).val) = _
      rw [cast_closedForm_val h, ofCast h, closedWedge_val]
      change DirectSum.of (SmoothForm E M) (0 + 2 * n) (z.val.wedge a) = _
      rw [← smoothExterior_of_mul]
      change _ = smoothExteriorConstants (chernNormalization n) * _
      rw [show z.val = constantZeroForm (chernNormalization n) from closedConstantZeroForm_val _,
        smoothExteriorConstants_apply]
    have hn₀ := of_projectorChernClosedForm c.projector c.isProjector n
    rw [← of_projectorCurvatureForm c.isProjector n] at hn₀
    have hd : smoothExteriorDifferential C = 0 := by
      dsimp only [C]
      rw [smoothExteriorConstants_apply, smoothExteriorDifferential_of,
        constantZeroForm_exteriorDerivative, map_zero]
    have hs : smoothExteriorParity C = C := by
      dsimp only [C]
      rw [smoothExteriorConstants_apply, smoothExteriorParity_of, pow_zero, one_smul]
    rw [projectorChernClass_eq]
    apply deRhamClass_eq_of_exterior_exact _ _ (C * b)
    rw [hn, hn₀, ← mul_sub, hexact, smoothExteriorDifferential_mul, hd, hs, zero_mul, zero_add]

end WeightedBundleCharts

variable (E M κ : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
  [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]
  [T2Space M] [CompactSpace M]
  [Fintype κ] [DecidableEq κ] (V : M → Type*)
  [TopologicalSpace (TotalSpace (κ → ℂ) V)] [∀ x, TopologicalSpace (V x)]
  [∀ x, AddCommMonoid (V x)] [∀ x, Module ℂ (V x)]
  [FiberBundle (κ → ℂ) V] [VectorBundle ℂ (κ → ℂ) V]
  [ContMDiffVectorBundle ∞ (κ → ℂ) V 𝓘(ℂ,E)]

/-- Every existing degree-`2n` Chern character component
of the same native holomorphic bundle has a closed type-`(n,n)` representative. -/
def nativeHolomorphicChernTypesStatement : Prop := by
  letI (x : M) : AddCommGroup (V x) := Module.addCommMonoidToAddCommGroup ℂ
  letI (x : M) : Module ℝ (V x) := Module.restrictScalars ℝ ℂ (V x)
  letI (x : M) : IsScalarTower ℝ ℂ (V x) := IsScalarTower.restrictScalars ℝ ℂ (V x)
  letI : IsManifold 𝓘(ℝ,E) ∞ M := isManifold_real_of_complex
  letI : VectorBundle ℝ (κ → ℂ) V := nativeVectorBundleRealification (V := V)
  letI : ContMDiffVectorBundle ∞ (κ → ℂ) V 𝓘(ℝ,E) := nativeSmoothBundleRealification
  exact ∀ n : ℕ, ∃ α : ↥(closedForms (E := E) (M := M) (2 * n)),
    α.val.HasHodgeType n ∧
      deRhamClass α = bundleChernCharacterComponent (E := E) (κ := κ) (V := V) n

/-- The existing geometric Chern character of a native holomorphic bundle
is represented in every degree by a closed balanced form. -/
theorem nativeHolomorphicChernTypes :
    nativeHolomorphicChernTypesStatement E M κ V := by
  unfold nativeHolomorphicChernTypesStatement
  let _ (x : M) : AddCommGroup (V x) := Module.addCommMonoidToAddCommGroup ℂ
  let _ (x : M) : Module ℝ (V x) := Module.restrictScalars ℝ ℂ (V x)
  let _ (x : M) : IsScalarTower ℝ ℂ (V x) := IsScalarTower.restrictScalars ℝ ℂ (V x)
  let _ : IsManifold 𝓘(ℝ,E) ∞ M := isManifold_real_of_complex
  let _ : VectorBundle ℝ (κ → ℂ) V := nativeVectorBundleRealification (V := V)
  let _ : ContMDiffVectorBundle ∞ (κ → ℂ) V 𝓘(ℝ,E) := nativeSmoothBundleRealification
  classical
  obtain ⟨s, ⟨c⟩⟩ := exists_weightedBundleCharts (E := E) (κ := κ) (V := V)
  intro n
  obtain ⟨α, hα, hc⟩ := c.holomorphicChernCurvature_representative n
  exact ⟨α, hα, hc.trans ((c.chernComponent_eq_projector n).symm.trans
    (bundleChernCharacterComponent_eq c n).symm)⟩

end
end TruthMines.Core.AlgebraicGeometry.Hodge
