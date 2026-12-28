/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.CappedTorusEnergy5
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.TorusCurvatureMean5
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativePhysicalDensity5
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

@[expose] public noncomputable section

open Filter Finset Function Matrix MeasureTheory Set
open scoped ContDiff InnerProductSpace Kronecker Real Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
open IKFive UnadaptedReslicing

/-- All four indices of the actual ambient curvature bundle. -/
abbrev OrbitTensorIndex5 := Fin 5 × Fin 5 × Fin 5 × Fin 5

/-- The Euclidean squared component norm of the mixed ambient tensor. -/
def orbitTensorSq5 (F : Tensor13Field5) (x : Vec5) : ℝ :=
  ∑ i : OrbitTensorIndex5, (F x i.1 i.2.1 i.2.2.1 i.2.2.2)^2

/-- The squared norm of the actual componentwise torus mean. -/
def orbitMeanSq5 (F : Tensor13Field5) (x : Vec5) : ℝ :=
  ∑ i : OrbitTensorIndex5,
    (boxAverage (fun a b => torusPull13_5 a b F x i.1 i.2.1 i.2.2.1 i.2.2.2))^2

private lemma vecMul_sq_sum {I : Type*} [Fintype I] [DecidableEq I]
    (R : Matrix I I ℝ) (h : R * R.transpose = 1) (v : I → ℝ) :
    ∑ i, (v ᵥ* R) i ^ 2 = ∑ i, v i ^ 2 := by
  simp only [pow_two]
  change (v ᵥ* R) ⬝ᵥ (v ᵥ* R) = v ⬝ᵥ v
  calc
    _ = (v ᵥ* R) ⬝ᵥ (R.transpose *ᵥ v) := by rw [Matrix.mulVec_transpose]
    _ = _ := by rw [Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, h, Matrix.vecMul_one]

private lemma kron_orthogonal {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] (A : Matrix I I ℝ) (B : Matrix J J ℝ)
    (hA : A * A.transpose = 1) (hB : B * B.transpose = 1) :
    (A ⊗ₖ B) * (A ⊗ₖ B).transpose = 1 := by
  rw [show (A ⊗ₖ B).transpose = A.transpose ⊗ₖ B.transpose from
    (Matrix.kroneckerMap_transpose (· * ·) A B).symm,
    ←Matrix.mul_kronecker_mul, hA, hB, Matrix.one_kronecker_one]

/-- Orthogonality on the genuine rank-(1,3) tensor: no component is singled out
or dropped. The four Jacobian factors are the fourth Kronecker power. -/
theorem orbitTensorSq_torusPull13_5 (F : Tensor13Field5) (a b : ℝ) (x : Vec5) :
    orbitTensorSq5 (torusPull13_5 a b F) x =
      orbitTensorSq5 F (rotT2_5 a b x) := by
  let R := rotT2Matrix5 a b
  have hR : R * R.transpose = 1 := by
    dsimp [R]
    rw [rotT2Matrix5_transpose_neg5, ←rotT2Matrix5_add, add_neg_cancel,
      add_neg_cancel, rotT2Matrix5_zero]
  let P : Matrix OrbitTensorIndex5 OrbitTensorIndex5 ℝ :=
    R ⊗ₖ (R ⊗ₖ (R ⊗ₖ R))
  have hP : P * P.transpose = 1 :=
    kron_orthogonal R _ hR (kron_orthogonal R _ hR (kron_orthogonal R R hR hR))
  let v : OrbitTensorIndex5 → ℝ :=
    fun i => F (rotT2_5 a b x) i.1 i.2.1 i.2.2.1 i.2.2.2
  have he (i : OrbitTensorIndex5) :
      (v ᵥ* P) i = torusPull13_5 a b F x i.1 i.2.1 i.2.2.1 i.2.2.2 := by
    rcases i with ⟨i,j,k,l⟩
    simp only [Matrix.vecMul, dotProduct, Fintype.sum_prod_type, P,
      Matrix.kronecker_apply, v, torusPull13_5, R]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
      Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
    ring
  simpa only [orbitTensorSq5, he, v] using vecMul_sq_sum P hP v

private lemma continuous_uncurry_sq5 {v : ℝ → ℝ → ℝ}
    (hv : Continuous (Function.uncurry v)) :
    Continuous (Function.uncurry (fun a b => (v a b)^2)) := by
  have he : Function.uncurry (fun a b => (v a b)^2) = (Function.uncurry v)^2 := by
    funext p
    rcases p with ⟨a,b⟩
    rfl
  rw [he]
  exact hv.pow 2

private lemma boxAverage_finsetSum {I : Type*} (s : Finset I) (f : I → ℝ → ℝ → ℝ)
    (hf : ∀ i ∈ s, Continuous (Function.uncurry (f i))) :
    boxAverage (fun a b => ∑ i ∈ s, f i a b) =
      ∑ i ∈ s, boxAverage (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [boxAverage_const]
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    have hs : Continuous (Function.uncurry (fun a b => ∑ j ∈ s, f j a b)) :=
      continuous_finsetSum _ fun j hj => hf j (Finset.mem_insert_of_mem hj)
    have he := boxAverage_linear5 (hf i (Finset.mem_insert_self i s)) hs 1 1
    simp only [one_mul] at he
    rw [he, ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))]

private lemma zero_coeff_eq (v : ℝ → ℝ → ℝ) :
    ‖torus2FourierCoeff v 0 0‖^2 = (boxAverage v)^2 := by
  unfold torus2FourierCoeff
  rw [fourierCoeffOn_eq_integral]
  simp only [sub_zero, neg_zero, fourier_zero, one_smul, Complex.real_smul]
  have hrow0 : (fun x : ℝ => fourierRowY v 0 x) =
      fun x : ℝ => ((1 / (2 * Real.pi) : ℝ) : ℂ) *
        ((∫ y in (0 : ℝ)..(2 * Real.pi), v x y : ℝ) : ℂ) := by
    ext x
    rw [fourierRowY_eq_integral]
    simp only [neg_zero, fourier_zero, one_mul]
    rw [← intervalIntegral.integral_ofReal]
  have houter :
      (∫ x in (0 : ℝ)..(2 * Real.pi), ((∫ y in (0 : ℝ)..(2 * Real.pi), v x y : ℝ) : ℂ)) =
        ((∫ x in (0 : ℝ)..(2 * Real.pi), ∫ y in (0 : ℝ)..(2 * Real.pi), v x y : ℝ) : ℂ) :=
    intervalIntegral.integral_ofReal
  rw [hrow0, intervalIntegral.integral_const_mul, houter]
  have he : ((1 / (2 * Real.pi) : ℝ) : ℂ) *
      (((1 / (2 * Real.pi) : ℝ) : ℂ) *
        ((∫ x in (0 : ℝ)..(2 * Real.pi), ∫ y in (0 : ℝ)..(2 * Real.pi), v x y : ℝ) : ℂ)) =
      ((boxAverage v : ℝ) : ℂ) := by
    norm_cast
    unfold boxAverage
    ring
  rw [he, Complex.norm_real, Real.norm_eq_abs, sq_abs]

private lemma cyl_to_box (v : ℝ → ℝ → ℝ) :
    cylL2Sq v = boxAverage (fun a b => (v a b)^2) := by
  unfold cylL2Sq boxAverage
  rw [one_div]

/-- The actual torus orbit estimate in the full mixed tensor bundle. Its
zero mode is the componentwise mean of the literal tensor pullback. -/
theorem nativeBundleOrbitPointwise5
    {S : CompactT2HorizonShell3} {F : Tensor13Field5}
    (hF : ∀ i j k l, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => F z i j k l) S.collarDomain5)
    {x : Vec5} (hx : x ∈ S.collarDomain5)
    {Ω₁ Ω₂ ε c τ ρ : ℝ}
    (hcap : ∀ m₁ m₂ : ℤ, (m₁ ≠ 0 ∨ m₂ ≠ 0) →
      τ^2 ≤ ε * ((((m₁ : ℝ)*Ω₁+(m₂ : ℝ)*Ω₂)/ρ)^2+
        c*((m₁ : ℝ)^2+(m₂ : ℝ)^2))) :
    τ^2 * boxAverage (fun a b => orbitTensorSq5 F (rotT2_5 a b x)) ≤
      ε * ((1/ρ^2) * boxAverage (fun a b =>
        orbitTensorSq5 (lieDeriv13_5 (torusLinGen5 Ω₁ Ω₂) F) (rotT2_5 a b x)) +
        c * (boxAverage (fun a b =>
          orbitTensorSq5 (lieDeriv13_5 (torusLinGen5 1 0) F) (rotT2_5 a b x)) +
          boxAverage (fun a b =>
          orbitTensorSq5 (lieDeriv13_5 (torusLinGen5 0 1) F) (rotT2_5 a b x)))) +
      τ^2 * orbitMeanSq5 F x := by
  let v (G : Tensor13Field5) (i : OrbitTensorIndex5) (a b : ℝ) :=
    torusPull13_5 a b G x i.1 i.2.1 i.2.2.1 i.2.2.2
  let L (a b : ℝ) := lieDeriv13_5 (torusLinGen5 a b) F
  have hc (G : Tensor13Field5)
      (hG : ∀ i j k l, ContinuousOn (fun z => G z i j k l) S.collarDomain5)
      (i : OrbitTensorIndex5) : Continuous (Function.uncurry (v G i)) :=
    continuous_torusPull13_5 hG hx _ _ _ _
  have hL (a b : ℝ) (i : OrbitTensorIndex5) : Continuous (Function.uncurry (v (L a b) i)) :=
    hc _ (fun p q r s => (lieDeriv13_smooth5 S.isOpen_collarDomain5 hF
      (contDiff_torusLinGen5 a b).contDiffOn p q r s).continuousOn) i
  have hcont (i : OrbitTensorIndex5) : Continuous (Function.uncurry (v F i)) :=
    hc F (fun p q r s => (hF p q r s).continuousOn) i
  have hp (i : OrbitTensorIndex5) :
      τ^2 * cylL2Sq (v F i) ≤
        ε * ((1/ρ^2)*cylL2Sq (v (L Ω₁ Ω₂) i) +
          c*(cylL2Sq (v (L 1 0) i)+cylL2Sq (v (L 0 1) i))) +
        τ^2 * (boxAverage (v F i))^2 := by
    have he := capped_torus_energy_with_zero_mode hcap (hcont i) (hL 1 0 i) (hL 0 1 i)
      (fun a b => torusPull13_partial_left hF a b hx _ _ _ _)
      (fun a b => torusPull13_partial_right hF a b hx _ _ _ _)
      (fun b => by simpa only [zero_add, v] using
        torusPull13_5_periodic_left F 0 b x i.1 i.2.1 i.2.2.1 i.2.2.2)
      (fun a => by simpa only [zero_add, v] using
        torusPull13_5_periodic_right F a 0 x i.1 i.2.1 i.2.2.1 i.2.2.2)
    rw [zero_coeff_eq] at he
    have hlin : (fun a b => Ω₁*v (L 1 0) i a b+Ω₂*v (L 0 1) i a b) =
        v (L Ω₁ Ω₂) i := by
      funext a b
      exact (torusPull13_lie_linear5 F Ω₁ Ω₂ a b x _ _ _ _).symm
    rwa [hlin] at he
  have hall := Finset.sum_le_sum (s := (univ : Finset OrbitTensorIndex5)) (fun i _ => hp i)
  simp only [Finset.sum_add_distrib, ←Finset.mul_sum] at hall
  have hsum (G : Tensor13Field5)
      (hG : ∀ i : OrbitTensorIndex5, Continuous (Function.uncurry (v G i))) :
      ∑ i, cylL2Sq (v G i) = boxAverage (fun a b => orbitTensorSq5 G (rotT2_5 a b x)) := by
    simp_rw [cyl_to_box]
    rw [←boxAverage_finsetSum univ (fun i a b => (v G i a b)^2)
      (fun i _ => continuous_uncurry_sq5 (hG i))]
    congr 1
    funext a b
    exact orbitTensorSq_torusPull13_5 G a b x
  rw [hsum F hcont, hsum (L Ω₁ Ω₂) (hL Ω₁ Ω₂), hsum (L 1 0) (hL 1 0),
    hsum (L 0 1) (hL 0 1)] at hall
  exact hall

private lemma boxAverage_sq_ge_mean_sq {v : ℝ → ℝ → ℝ}
    (hv : Continuous (Function.uncurry v)) :
    (boxAverage v)^2 ≤ boxAverage (fun a b => (v a b)^2) := by
  let m := boxAverage v
  have hnonneg : 0 ≤ boxAverage (fun a b => (v a b - m)^2) := by
    unfold boxAverage
    exact mul_nonneg (by positivity)
      (intervalIntegral.integral_nonneg Real.two_pi_pos.le fun _ _ =>
        intervalIntegral.integral_nonneg Real.two_pi_pos.le fun _ _ => sq_nonneg _)
  have he : (fun a b => (v a b - m)^2) =
      fun a b => 1*(v a b)^2+1*((-2*m)*v a b+m^2*(1:ℝ)) := by
    funext a b
    ring
  have hv2 := continuous_uncurry_sq5 hv
  have hv3 : Continuous (Function.uncurry (fun a b => (-2*m)*v a b+m^2*(1:ℝ))) := by
    change Continuous (fun p : ℝ × ℝ => (-2*m)*v p.1 p.2+m^2*(1:ℝ))
    exact (continuous_const.mul hv).add continuous_const
  rw [he, boxAverage_linear5 hv2 hv3,
    boxAverage_linear5 hv continuous_const, boxAverage_const] at hnonneg
  simp only [one_mul, mul_one] at hnonneg
  change m^2 ≤ boxAverage (fun a b => (v a b)^2)
  change 0 ≤ boxAverage (fun a b => (v a b)^2) + ((-2*m)*m+m^2) at hnonneg
  nlinarith only [hnonneg]

/-- Jensen's inequality for the entire actual tensor pullback, without
choosing a preferred component or discarding its invariant sector. -/
theorem orbitMeanSq_le_average5
    {S : CompactT2HorizonShell3} {F : Tensor13Field5}
    (hF : ∀ i j k l, ContinuousOn (fun z => F z i j k l) S.collarDomain5)
    {x : Vec5} (hx : x ∈ S.collarDomain5) :
    orbitMeanSq5 F x ≤ boxAverage (fun a b => orbitTensorSq5 F (rotT2_5 a b x)) := by
  let v (i : OrbitTensorIndex5) (a b : ℝ) :=
    torusPull13_5 a b F x i.1 i.2.1 i.2.2.1 i.2.2.2
  have hc (i : OrbitTensorIndex5) : Continuous (Function.uncurry (v i)) :=
    continuous_torusPull13_5 hF hx _ _ _ _
  have h := Finset.sum_le_sum (s := (univ : Finset OrbitTensorIndex5))
    (fun i _ => boxAverage_sq_ge_mean_sq (hc i))
  rw [←boxAverage_finsetSum univ (fun i a b => (v i a b)^2)
    (fun i _ => continuous_uncurry_sq5 (hc i))] at h
  have he : (fun a b => ∑ i, (v i a b)^2) =
      (fun a b => orbitTensorSq5 F (rotT2_5 a b x)) := by
    funext a b
    exact orbitTensorSq_torusPull13_5 F a b x
  rw [he] at h
  exact h

/-- The invariant part of a sum is entirely its second summand whenever
the genuine torus mean of the first summand vanishes. -/
theorem orbitMeanSq_add_of_zero5
    {S : CompactT2HorizonShell3} {Q H : Tensor13Field5}
    (hQ : ∀ i j k l, ContinuousOn (fun z => Q z i j k l) S.collarDomain5)
    (hH : ∀ i j k l, ContinuousOn (fun z => H z i j k l) S.collarDomain5)
    {x : Vec5} (hx : x ∈ S.collarDomain5)
    (hz : ∀ i j k l, boxAverage (fun a b => torusPull13_5 a b Q x i j k l) = 0) :
    orbitMeanSq5 (fun z i j k l => Q z i j k l+H z i j k l) x =
      orbitMeanSq5 H x := by
  unfold orbitMeanSq5
  apply Finset.sum_congr rfl
  intro i _
  have he : (fun a b => torusPull13_5 a b
      (fun z i j k l => Q z i j k l+H z i j k l) x
        i.1 i.2.1 i.2.2.1 i.2.2.2) =
      fun a b => 1*torusPull13_5 a b Q x i.1 i.2.1 i.2.2.1 i.2.2.2+
        1*torusPull13_5 a b H x i.1 i.2.1 i.2.2.1 i.2.2.2 := by
    funext a b
    simp only [torusPull13_5, add_mul, Finset.sum_add_distrib, one_mul]
  have hq : Continuous (Function.uncurry
      (fun a b => torusPull13_5 a b Q x i.1 i.2.1 i.2.2.1 i.2.2.2)) :=
    continuous_torusPull13_5 hQ hx _ _ _ _
  have hh : Continuous (Function.uncurry
      (fun a b => torusPull13_5 a b H x i.1 i.2.1 i.2.2.1 i.2.2.2)) :=
    continuous_torusPull13_5 hH hx _ _ _ _
  rw [he, boxAverage_linear5 hq hh, hz, mul_zero, zero_add, one_mul]

/-- Euclidean Frobenius energy of an actual rank-(1,1) endomorphism field. -/
def orbitEndomorphSq5 (M : Vec5 → Fin 5 → Fin 5 → ℝ) (x : Vec5) : ℝ :=
  ∑ i : Fin 5, ∑ j : Fin 5, (M x i j)^2

/-- A uniform component bound for the actual curvature controls the complete
four-slot Ionescu–Klainerman endomorphism action by the deformation energy. -/
theorem orbitTensorSq_endomorphAct13_le5
    (M : Vec5 → Fin 5 → Fin 5 → ℝ) (R : Tensor13Field5) (x : Vec5)
    {C : ℝ} (hC : 0 ≤ C) (hR : ∀ i j k l, |R x i j k l| ≤ C) :
    orbitTensorSq5 (endomorphAct13_5 M R) x ≤
      50000*C^2*orbitEndomorphSq5 M x := by
  let e := orbitEndomorphSq5 M x
  have he : 0 ≤ e := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hrow (i : Fin 5) : ∑ j : Fin 5, (M x i j)^2 ≤ e :=
    Finset.single_le_sum (f := fun i : Fin 5 => ∑ j : Fin 5, (M x i j)^2)
      (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  have hcol (j : Fin 5) : ∑ i : Fin 5, (M x i j)^2 ≤ e :=
    Finset.sum_le_sum fun i _ =>
      Finset.single_le_sum (f := fun j : Fin 5 => (M x i j)^2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
  have hb (u v : Fin 5 → ℝ) (hu : ∑ i, (u i)^2 ≤ e)
      (hv : ∀ i, |v i| ≤ C) :
      (∑ i, u i*v i)^2 ≤ 5*C^2*e := by
    have hv' : ∑ i, (v i)^2 ≤ 5*C^2 := by
      calc
        _ ≤ ∑ _ : Fin 5, C^2 := Finset.sum_le_sum fun i _ => by
          have h := (sq_le_sq₀ (abs_nonneg (v i)) hC).2 (hv i)
          simpa only [sq_abs] using h
        _ = _ := by simp
    have hh := sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin 5)) u v
    have hm := mul_le_mul hu hv' (Finset.sum_nonneg fun _ _ => sq_nonneg _) he
    exact hh.trans (hm.trans_eq (mul_comm e _))
  have hc (i : OrbitTensorIndex5) :
      (endomorphAct13_5 M R x i.1 i.2.1 i.2.2.1 i.2.2.2)^2 ≤ 80*C^2*e := by
    rcases i with ⟨i,j,k,l⟩
    let a := ∑ p : Fin 5, M x i p * R x p j k l
    let b := ∑ p : Fin 5, M x p j * R x i p k l
    let c := ∑ p : Fin 5, M x p k * R x i j p l
    let d := ∑ p : Fin 5, M x p l * R x i j k p
    have ha : a^2 ≤ 5*C^2*e := hb (fun p => M x i p) (fun p => R x p j k l) (hrow i) fun p => hR p j k l
    have hb' : b^2 ≤ 5*C^2*e := hb (fun p => M x p j) (fun p => R x i p k l) (hcol j) fun p => hR i p k l
    have hc' : c^2 ≤ 5*C^2*e := hb (fun p => M x p k) (fun p => R x i j p l) (hcol k) fun p => hR i j p l
    have hd : d^2 ≤ 5*C^2*e := hb (fun p => M x p l) (fun p => R x i j k p) (hcol l) fun p => hR i j k p
    change (a-b-c-d)^2 ≤ _
    have ht : (a-b-c-d)^2 ≤ 4*(a^2+b^2+c^2+d^2) := by
      nlinarith [sq_nonneg (a+b),sq_nonneg (a+c),sq_nonneg (a+d),
        sq_nonneg (b-c),sq_nonneg (b-d),sq_nonneg (c-d)]
    exact ht.trans (by linarith only [ha,hb',hc',hd])
  unfold orbitTensorSq5
  calc
    _ ≤ ∑ _ : OrbitTensorIndex5, 80*C^2*e := Finset.sum_le_sum fun i _ => hc i
    _ = _ := by simp [OrbitTensorIndex5,e,Fintype.card_prod]; ring

end TruthMines.Results.FiveDimDegenerateHawkingRigidity
