module

public import TruthMines.Core.Geometry.Hodge.ChernWeil.ProjectorHomotopy
public import TruthMines.Core.Geometry.Hodge.ChernWeil.PolynomialTransgression
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NoncommRing

/-!
# Geometric comparison of two connections on a smooth projector

The ordinary curved exterior algebra of a smooth manifold computes the
two endpoint curvature traces. The projected connection path uses formal
integration in the same polynomial cylinder as projector homotopy.
-/

@[expose] public section

namespace TruthMines.Core.Geometry.Hodge

open scoped ContDiff Manifold
open SmoothFormMatrix

noncomputable section

section ExteriorSigns

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [FiniteDimensional ℝ E]

local notation "Ω" => SmoothExteriorRing E M
local notation "σ" => smoothExteriorParity (E := E) (M := M)
local notation "ins" => DirectSum.of (SmoothForm E M)

omit [FiniteDimensional ℝ E] in
private theorem ins_cast {k l : ℕ} (h : k = l) (a : SmoothForm E M k) :
    ins l (cast (congrArg (SmoothForm E M) h) a) = ins k a := by
  cases h
  rfl

omit [FiniteDimensional ℝ E] in
private theorem ins_smul {k : ℕ} (c : ℝ) (a : SmoothForm E M k) :
    ins k (c • a) = c • ins k a :=
  (DirectSum.lof ℝ ℕ (SmoothForm E M) k).map_smul c a

private theorem homogeneousExterior_swap {k l : ℕ} (a : SmoothForm E M k) (b : SmoothForm E M l) :
    ins l b * ins k a = ((-1 : ℝ) ^ (k*l)) • (ins k a * ins l b) := by
  rw [smoothExterior_of_mul, smoothExterior_of_mul, ← ins_cast (Nat.add_comm l k) (b.wedge a),
    a.wedge_swap b, ins_smul]

private theorem cancelTwo {a b : Ω} (h : a + a = b + b) : a = b := by
  have hs : (2 : ℝ) • a = (2 : ℝ) • b := by simpa only [two_smul] using h
  have hinv := congrArg (fun x : Ω => (2 : ℝ)⁻¹ • x) hs
  simpa only [smul_smul, inv_mul_cancel₀ (two_ne_zero : (2 : ℝ) ≠ 0), one_smul] using hinv

private theorem parityOddIns {k : ℕ} (hk : Odd k) (u : SmoothForm E M k) :
    σ (ins k u) = -(ins k u) := by
  rw [smoothExteriorParity_of, hk.neg_one_pow]
  have hneg : (-1 : ℝ) • u = -u := neg_one_smul ℝ u
  rw [hneg]
  exact (ins k).map_neg u

/-- The actual even subring of smooth forms commutes with the full
exterior ring. This formulation avoids picking a separate graded model. -/
private theorem parityEven_commutes (a b : Ω) (ha : σ a = a) : Commute a b := by
  have h : ∀ x y : Ω, (x + σ x) * y = y * (x + σ x) := by
    intro x y
    refine DirectSum.induction_on x ?_ ?_ ?_
    · simp
    · intro k u
      refine DirectSum.induction_on y ?_ ?_ ?_
      · simp
      · intro l v
        rcases Nat.even_or_odd k with hk | hk
        · have hkl : Even (k*l) := hk.mul_right l
          rw [smoothExteriorParity_of, hk.neg_one_pow, one_smul, add_mul, mul_add,
            homogeneousExterior_swap u v, hkl.neg_one_pow, one_smul]
        · rw [parityOddIns hk u, add_neg_cancel, zero_mul, mul_zero]
      · intro y z hy hz
        exact (mul_add _ _ _).trans
          ((congrArg₂ (· + ·) hy hz).trans (add_mul _ _ _).symm)
    · intro u v hu hv
      have hr : u + v + σ (u + v) = (u + σ u) + (v + σ v) := by rw [map_add]; abel
      rw [hr]
      exact (add_mul _ _ _).trans
        ((congrArg₂ (· + ·) hu hv).trans (mul_add _ _ _).symm)
  have hh := h a b
  rw [ha, add_mul, mul_add] at hh
  exact cancelTwo hh

/-- An odd form can be passed across an arbitrary form by applying its
parity involution. This is the sign needed for the dt coefficient. -/
private theorem parityOdd_twistedCommutes (a b : Ω) (ha : σ a = -a) : a * b = σ b * a := by
  have h : ∀ x y : Ω, (x - σ x) * y = σ y * (x - σ x) := by
    intro x y
    refine DirectSum.induction_on x ?_ ?_ ?_
    · simp
    · intro k u
      refine DirectSum.induction_on y ?_ ?_ ?_
      · simp
      · intro l v
        rcases Nat.even_or_odd k with hk | hk
        · rw [smoothExteriorParity_of, hk.neg_one_pow, one_smul, sub_self, zero_mul, mul_zero]
        · have hkl : (-1 : ℝ) ^ (k*l) = (-1 : ℝ) ^ l := by
            obtain ⟨m,hm⟩ := hk
            rw [hm, Nat.add_mul, pow_add]
            have hv : Even ((2*m)*l) := (even_two.mul_right m).mul_right l
            rw [hv.neg_one_pow, one_mul, Nat.one_mul]
          have hswap : σ (ins l v) * ins k u = ins k u * ins l v := by
            rw [smoothExteriorParity_of, smoothExterior_of_mul]
            have hw : (((-1 : ℝ) ^ l) • v).wedge u = ((-1 : ℝ) ^ l) • (v.wedge u) :=
              (SmoothForm.wedgeFixedRight u).map_smul _ v
            rw [hw, ins_smul, ← smoothExterior_of_mul, homogeneousExterior_swap u v,
              hkl, smul_smul, ← pow_add]
            have he : Even (l + l) := ⟨l, rfl⟩
            rw [he.neg_one_pow, one_smul]
          rw [parityOddIns hk u, sub_neg_eq_add, add_mul, mul_add, hswap]
      · intro u v hu hv
        rw [map_add]
        exact (mul_add _ _ _).trans
          ((congrArg₂ (· + ·) hu hv).trans (add_mul _ _ _).symm)
    · intro u v hu hv
      have hr : u + v - σ (u + v) = (u - σ u) + (v - σ v) := by rw [map_add]; abel
      rw [hr]
      exact (add_mul _ _ _).trans
        ((congrArg₂ (· + ·) hu hv).trans (mul_add _ _ _).symm)
  have hh := h a b
  rw [ha, sub_neg_eq_add, add_mul, mul_add] at hh
  exact cancelTwo hh

end ExteriorSigns

section ProjectorAlgebra

variable {R : Type*} [Ring R]

/-- The ambient Grassmann coefficient is the commutator of the projector
and its derivative. It preserves the projector. -/
private theorem ambientGrassmann_parallel (P S : R) (hP : P * P = P) (hS : S * P + P * S = S) :
    S = P * (P * S - S * P) - (P * S - S * P) * P := by
  have hPSP : (P * S) * P = 0 := by
    have h := congrArg (fun a => P * a) hS
    change P * (S * P + P * S) = P * S at h
    rw [mul_add, ← mul_assoc P S P, ← mul_assoc P P S, hP] at h
    exact add_right_cancel (h.trans (zero_add _).symm)
  symm
  calc
    _ = S * (P * P) + (P * P) * S - (P * S) * P - (P * S) * P := by noncomm_ring
    _ = S := by rw [hP, hPSP, sub_zero, sub_zero, hS]

/-- Adding an endomorphism of the image, extended by zero, still preserves
the projector. -/
private theorem ambientConnection_parallel_path (P S D : R)
    (hP : P * P = P) (hS : S * P + P * S = S)
    (hL : P * D = D) (hR : D * P = D) :
    S = P * ((P * S - S * P) + D) - ((P * S - S * P) + D) * P := by
  rw [mul_add, add_mul, hL, hR, add_sub_add_right_eq_sub]
  exact ambientGrassmann_parallel P S hP hS

private theorem ambientGrassmann_square (P S : R)
    (hP : P * P = P) (hS : S * P + P * S = S) :
    (P * S - S * P) ^ 2 = -(S * S) := by
  let T := P + P - 1
  have hG : P * S - S * P = T * S := by
    change P * S - S * P = (P + P - 1) * S
    rw [show S * P = S - P * S from eq_sub_iff_add_eq.mpr hS]
    noncomm_ring
  have hTT : T * T = 1 := by
    change (P + P - 1) * (P + P - 1) = 1
    calc
      _ = 4 * (P * P) - 4 * P + 1 := by noncomm_ring
      _ = 1 := by rw [hP]; noncomm_ring
  have hST : S * T = -(T * S) := by
    apply eq_neg_iff_add_eq_zero.mpr
    change S * (P + P - 1) + (P + P - 1) * S = 0
    calc
      _ = 2 * (S * P + P * S - S) := by noncomm_ring
      _ = 0 := by rw [hS, sub_self, mul_zero]
  rw [hG, pow_two]
  calc
    _ = T * (S * T) * S := by noncomm_ring
    _ = -((T * T) * (S * S)) := by rw [hST]; noncomm_ring
    _ = _ := by rw [hTT, one_mul]

/-- Curvature of the ambient Grassmann connection equals the square of
the derivative of the actual projector. -/
private theorem ambientGrassmann_curvature (σ : R →+* R) (d : R →+ R)
    (hd : ∀ a b, d (a * b) = d a * b + σ a * d b)
    (hdd : ∀ a, d (d a) = 0)
    (hanti : ∀ a, d (σ a) = -(σ (d a)))
    (P : R) (hP : P * P = P) (hp : σ P = P) :
    let S := d P
    let A := P * S - S * P
    d A + A ^ 2 = S * S := by
  let S := d P
  let A := P * S - S * P
  have hS : S * P + P * S = S := by
    have h := hd P P
    rw [hP,hp] at h
    exact h.symm
  have hpar : σ S = -S := by
    have h := hanti P
    rw [hp] at h
    exact neg_eq_iff_eq_neg.mp h.symm
  have hdA : d A = S * S + S * S := by
    change d (P * S - S * P) = _
    rw [map_sub, hd, hd, show d S = 0 from hdd P, hpar,
      mul_zero, zero_mul, add_zero, zero_add, neg_mul, sub_neg_eq_add]
  change d A + A ^ 2 = _
  rw [hdA, ambientGrassmann_square P S hP hS]
  abel

/-- If a connection preserves a projector, its curvature also commutes
with it. This is the curvature step needed to pass to the image. -/
private theorem parallelProjector_commutes_curvature (σ : R →+* R) (d : R →+ R)
    (hd : ∀ a b, d (a * b) = d a * b + σ a * d b)
    (hdd : ∀ a, d (d a) = 0)
    (A P : R) (hA : σ A = -A) (hP : σ P = P)
    (hpar : d P = P * A - A * P) :
    Commute P (d A + A * A) := by
  have hh := congrArg d hpar
  rw [hdd, map_sub, hd, hd, hP, hA] at hh
  have hg : (d P * A + P * d A) - (d A * P + -A * d P) =
      P * (d A + A * A) - (d A + A * A) * P := by
    rw [hpar]
    noncomm_ring
  exact sub_eq_zero.mp (hg.symm.trans hh.symm)

end ProjectorAlgebra

section GeometricMatrices

variable {E M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M] [FiniteDimensional ℝ E] [Fintype ι]

/-- The ambient Grassmann connection coefficient `[P,dP]` of a
geometric matrix projector. -/
def ambientGrassmannConnection (P : Matrix ι ι (SmoothForm E M 0)) :
    Matrix ι ι (SmoothForm E M 1) :=
  wedge P (exteriorDerivative P) - wedge (exteriorDerivative P) P

/-- The matrix of actual two-forms `dA + A ∧ A`. -/
def smoothMatrixCurvature (A : Matrix ι ι (SmoothForm E M 1)) :
    Matrix ι ι (SmoothForm E M 2) :=
  exteriorDerivative A + wedge A A

end GeometricMatrices

section SmoothPath

variable {E M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [FiniteDimensional ℝ E]
    [IsManifold 𝓘(ℝ, E) ∞ M] [Fintype ι] [DecidableEq ι]

local notation "Ω" => SmoothExteriorRing E M
local notation "δ" => smoothExteriorDifferentialLinear (E := E) (M := M)
local notation "σ" => smoothExteriorParity (E := E) (M := M)
local notation "Sq" t => Matrix ι ι t

omit [IsManifold 𝓘(ℝ,E) ∞ M] [Fintype ι] [DecidableEq ι] in
private theorem ofHomogeneous_sub {k : ℕ} (A B : Sq (SmoothForm E M k)) :
    ofHomogeneous (A-B) = ofHomogeneous A - ofHomogeneous B := by
  ext1 i j
  simp only [ofHomogeneous_apply, Matrix.sub_apply]
  exact (DirectSum.of (SmoothForm E M) k).map_sub (A i j) (B i j)

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
private theorem parity_zeroFormMatrix (P : Sq (SmoothForm E M 0)) :
    (σ).mapMatrix (ofHomogeneous P) = ofHomogeneous P := by
  ext1 i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, ofHomogeneous_apply,
    smoothExteriorParity_of, pow_zero, one_smul]

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
private theorem parity_oneFormMatrix (A : Sq (SmoothForm E M 1)) :
    (σ).mapMatrix (ofHomogeneous A) = -ofHomogeneous A := by
  ext1 i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.neg_apply, ofHomogeneous_apply,
    smoothExteriorParity_of, pow_one]
  have hn : (-1 : ℝ) • A i j = -(A i j) := neg_one_smul ℝ (A i j)
  rw [hn]
  exact (DirectSum.of (SmoothForm E M) 1).map_neg (A i j)

private theorem exteriorMatrixDiff_mul (X Y : Sq Ω) :
    (δ).toAddMonoidHom.mapMatrix (X * Y) =
      (δ).toAddMonoidHom.mapMatrix X * Y + (σ).mapMatrix X * (δ).toAddMonoidHom.mapMatrix Y := by
  ext1 i j
  simp only [AddMonoidHom.mapMatrix_apply, RingHom.mapMatrix_apply, Matrix.map_apply,
    Matrix.mul_apply, Matrix.add_apply, map_sum, LinearMap.toAddMonoidHom_coe,
    smoothExteriorDifferentialLinear_apply, smoothExteriorDifferential_mul, Finset.sum_add_distrib]

omit [Fintype ι] [DecidableEq ι] in
private theorem exteriorMatrixDiff_sq (X : Sq Ω) :
    (δ).toAddMonoidHom.mapMatrix ((δ).toAddMonoidHom.mapMatrix X) = 0 := by
  ext1 i j
  simpa only [AddMonoidHom.mapMatrix_apply, Matrix.map_apply, Matrix.zero_apply,
    LinearMap.toAddMonoidHom_coe, smoothExteriorDifferentialLinear_apply] using
      (smoothExteriorDifferential_sq (X i j))

private theorem exteriorMatrixDiff_parity (X : Sq Ω) :
    (δ).toAddMonoidHom.mapMatrix ((σ).mapMatrix X) =
      -((σ).mapMatrix ((δ).toAddMonoidHom.mapMatrix X)) := by
  ext1 i j
  simpa only [AddMonoidHom.mapMatrix_apply, RingHom.mapMatrix_apply, Matrix.map_apply,
    Matrix.neg_apply, LinearMap.toAddMonoidHom_coe, smoothExteriorDifferentialLinear_apply] using
      (smoothExteriorDifferential_parity (X i j))

omit [DecidableEq ι] in
private theorem exteriorCurvature (A : Sq (SmoothForm E M 1)) :
    ofHomogeneous (smoothMatrixCurvature A) =
      (δ).toAddMonoidHom.mapMatrix (ofHomogeneous A) + ofHomogeneous A * ofHomogeneous A := by
  unfold smoothMatrixCurvature
  rw [ofHomogeneous_add, ofHomogeneous_wedge]
  exact congrArg (· + ofHomogeneous A * ofHomogeneous A)
    (map_smoothExteriorDifferentialLinear_ofHomogeneous A).symm

/-- The curvature of a supported perturbation commutes with the original
smooth projector. In every degree its projected trace represents the
same class as the existing projector-curvature form. -/
theorem geometricProjectedConnectionComparison
    (P : Sq (SmoothForm E M 0)) (D : Sq (SmoothForm E M 1))
    (hP : wedge P P = P) (hL : wedge P D = D) (hR : wedge D P = D) :
    let A := ambientGrassmannConnection P + D
    let F := ofHomogeneous (smoothMatrixCurvature A)
    Commute (ofHomogeneous P) F ∧
      ∀ n : ℕ, ∃ b : Ω,
        Matrix.trace (ofHomogeneous P * F^n) -
          DirectSum.of (SmoothForm E M) (2*n) (projectorCurvatureForm P n) =
            smoothExteriorDifferential b := by
  dsimp only
  let Q := ofHomogeneous P
  let S := ofHomogeneous (exteriorDerivative P)
  let T := ofHomogeneous D
  let G₀ := ofHomogeneous (ambientGrassmannConnection P)
  let G₁ := ofHomogeneous (ambientGrassmannConnection P + D)
  let d : (Sq Ω) →+ (Sq Ω) := (δ).toAddMonoidHom.mapMatrix
  let s : (Sq Ω) →+* (Sq Ω) := (σ).mapMatrix
  have hp : Q * Q = Q := ofHomogeneous_projector hP
  have hd : d Q = S := map_smoothExteriorDifferentialLinear_ofHomogeneous P
  have hs : S * Q + Q * S = S := by
    rw [add_comm]
    exact ofHomogeneous_derivative_projector hP
  have hG₀ : G₀ = Q * S - S * Q := by
    dsimp only [G₀, ambientGrassmannConnection, Q, S]
    rw [ofHomogeneous_sub, ofHomogeneous_wedge, ofHomogeneous_wedge]
  have hG₁ : G₁ = G₀ + T := ofHomogeneous_add _ _
  have hQ : s Q = Q := parity_zeroFormMatrix P
  have h₀ : s G₀ = -G₀ := parity_oneFormMatrix _
  have h₁ : s G₁ = -G₁ := parity_oneFormMatrix _
  have hDTL : Q * T = T := (ofHomogeneous_wedge P D).symm.trans (congrArg ofHomogeneous hL)
  have hDTR : T * Q = T := (ofHomogeneous_wedge D P).symm.trans (congrArg ofHomogeneous hR)
  have hp₀ : d Q = Q * G₀ - G₀ * Q := by
    rw [hd, hG₀]
    exact ambientGrassmann_parallel Q S hp hs
  have hp₁ : d Q = Q * G₁ - G₁ * Q := by
    rw [hd, hG₁, hG₀]
    exact ambientConnection_parallel_path Q S T hp hs hDTL hDTR
  have hF₀ : d G₀ + G₀ * G₀ = S * S := by
    rw [hG₀, ← pow_two, ← hd]
    exact ambientGrassmann_curvature s d exteriorMatrixDiff_mul exteriorMatrixDiff_sq
      exteriorMatrixDiff_parity Q hp hQ
  have hF₁ : ofHomogeneous (smoothMatrixCurvature (ambientGrassmannConnection P + D)) =
      d G₁ + G₁ * G₁ := exteriorCurvature _
  constructor
  · rw [hF₁]
    exact parallelProjector_commutes_curvature s d exteriorMatrixDiff_mul exteriorMatrixDiff_sq
      G₁ Q h₁ hQ hp₁
  · intro n
    obtain ⟨b, hb⟩ := PolynomialCylinder.projectedConnection_trace_endpoints_exact
      σ δ smoothExteriorParity_involutive
      (fun a b => by simpa only [smoothExteriorDifferentialLinear_apply] using smoothExteriorDifferential_mul a b)
      (fun a => by simpa only [smoothExteriorDifferentialLinear_apply] using smoothExteriorDifferential_sq a)
      (fun a => by simpa only [smoothExteriorDifferentialLinear_apply] using smoothExteriorDifferential_parity a)
      parityEven_commutes parityOdd_twistedCommutes Q G₀ G₁ hQ h₀ h₁ hp₀ hp₁ n
    refine ⟨b, ?_⟩
    change Matrix.trace (Q * (d G₁ + G₁ * G₁)^n) -
      Matrix.trace (Q * (d G₀ + G₀ * G₀)^n) = δ b at hb
    rw [hF₀, ← pow_two S, ← pow_mul] at hb
    rw [hF₁, of_projectorCurvatureForm hP]
    simpa only [smoothExteriorDifferentialLinear_apply] using hb

end SmoothPath
end
end TruthMines.Core.Geometry.Hodge
