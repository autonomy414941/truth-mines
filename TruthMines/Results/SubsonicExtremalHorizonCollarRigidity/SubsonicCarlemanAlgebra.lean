/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicLogShiftWeight
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Tactic.NoncommRing

/-!
# Commutator and completion of squares for the cylindrical wave estimate

These are the algebraic identities of the logarithmically shifted
exponential Carleman computation. In the differential application the
multiplication operators `a, a₁, a₂, a₃` are radial and their commutators
with the skew divergence-corrected derivative are successive radial
derivatives. No domain or boundedness property of an unbounded
operator on a Hilbert space is needed for the ring identity.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open scoped Real InnerProductSpace

namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity

theorem subsonicWave_commutator {A : Type*} [Ring A]
    (D H a a₁ a₂ a₃ : A)
    (hD : D * a = a * D + a₁)
    (hD₁ : D * a₁ = a₁ * D + a₂)
    (hD₂ : D * a₂ = a₂ * D + a₃)
    (hH : H * a = a * H)
    (hH₁ : H * a₁ = a₁ * H)
    (ha : a₁ * a = a * a₁) :
    let S := D^2 + H + a^2
    let T := -2 * a * D - a₁
    S*T-T*S = -4*D*a₁*D-a₃+4*a^2*a₁+2*a*(D*H-H*D) := by
  dsimp only
  have h₁ : D^2 * (a*D) - (a*D)*D^2 = D*a₁*D + a₁*D^2 := by
    calc
      _ = D*(D*a)*D-a*D^2*D := by noncomm_ring
      _ = D*(a*D+a₁)*D-a*D^2*D := by rw [hD]
      _ = (D*a)*D^2+D*a₁*D-a*D^2*D := by noncomm_ring
      _ = _ := by rw [hD]; noncomm_ring
  have h₂ : D^2*a₁-a₁*D^2 = D*a₂+a₂*D := by
    calc
      _ = D*(D*a₁)-a₁*D^2 := by noncomm_ring
      _ = D*(a₁*D+a₂)-a₁*D^2 := by rw [hD₁]
      _ = (D*a₁)*D+D*a₂-a₁*D^2 := by noncomm_ring
      _ = _ := by rw [hD₁]; noncomm_ring
  have h₃ : a^2*(a*D)-(a*D)*a^2 = -2*a^2*a₁ := by
    have hd : D*a^2 = a^2*D+2*a*a₁ := by
      calc
        _ = (D*a)*a := by noncomm_ring
        _ = (a*D+a₁)*a := by rw [hD]
        _ = a*(D*a)+a₁*a := by noncomm_ring
        _ = _ := by rw [hD,ha]; noncomm_ring
    calc
      _ = a^2*(a*D)-a*(D*a^2) := by noncomm_ring
      _ = _ := by rw [hd]; noncomm_ring
  have h₄ : a^2*a₁ = a₁*a^2 := by
    calc
      _ = a*(a*a₁) := by noncomm_ring
      _ = a*(a₁*a) := by rw [ha]
      _ = (a*a₁)*a := by noncomm_ring
      _ = _ := by rw [←ha]; noncomm_ring
  have h₅ : H*(a*D)-(a*D)*H = a*(H*D-D*H) := by
    calc
      _ = (H*a)*D-(a*D)*H := by noncomm_ring
      _ = _ := by rw [hH]; noncomm_ring
  have h₆ : -2*(D*a₁*D+a₁*D^2)-(D*a₂+a₂*D) =
      -4*D*a₁*D-a₃ := by
    calc
      _ = -2*((D*a₁)*D+a₁*D^2)-(D*a₂+a₂*D) := by noncomm_ring
      _ = -2*((a₁*D+a₂)*D+a₁*D^2)-((a₂*D+a₃)+a₂*D) := by rw [hD₁,hD₂]
      _ = -4*(a₁*D+a₂)*D-a₃ := by noncomm_ring
      _ = -4*(D*a₁)*D-a₃ := by rw [hD₁]
      _ = _ := by noncomm_ring
  calc
    _ = -2*(D^2*(a*D)-(a*D)*D^2)-(D^2*a₁-a₁*D^2)
        -2*(H*(a*D)-(a*D)*H)-(H*a₁-a₁*H)
        -2*(a^2*(a*D)-(a*D)*a^2)-(a^2*a₁-a₁*a^2) := by noncomm_ring
    _ = _ := by rw [h₁,h₂,h₃,h₄,h₅,hH₁]; calc
        _ = (-2*(D*a₁*D+a₁*D^2)-(D*a₂+a₂*D))+4*a^2*a₁+2*a*(D*H-H*D) := by noncomm_ring
        _ = _ := by rw [h₆]

/-- Exact leading algebra after the radial square and the multiplier
pairing. The angular derivative energy, including the coefficient Γ,
is an independent nonnegative scalar (G). -/
theorem subsonicWave_leading_square {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a a₁ G : ℝ) (K V u : E) :
    4*a*(‖K-V‖^2-⟪K-V,K⟫_ℝ)+4*a^2*a₁*‖u‖^2 -
      2*a*(‖K-V‖^2-G+a^2*‖u‖^2) =
    2*a*(‖V‖^2+G-‖K‖^2+a^2*‖u‖^2)+4*a^2*(a₁-a)*‖u‖^2 := by
  rw [norm_sub_sq_real, inner_sub_left, real_inner_self_eq_norm_sq]
  rw [real_inner_comm V K]
  ring

/-- The logarithmic weight deficit is absorbed without requiring
a positive lower bound for a′. -/
lemma subsonicWave_deficit_bound (a a₁ β x U : ℝ)
    (ha : 0 ≤ a) (hU : 0 ≤ U) (hdef : a-a₁ ≤ β*x) :
    4*a^2*(a-a₁)*U ≤ a^3*U+4*β^2*a*x^2*U := by
  have h := mul_le_mul_of_nonneg_right hdef (show 0 ≤ 4*a^2*U by positivity)
  have hsq := mul_nonneg (mul_nonneg ha hU) (sq_nonneg (a-2*β*x))
  nlinarith only [h,hsq]

/-- Real-space square expansion for symmetric and skew operators on
an invariant algebraic test domain, using only pairings. -/
lemma subsonicWave_norm_decomposition {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (S T : E → E) (u : E)
    (hS : ∀ x y, ⟪S x,y⟫_ℝ = ⟪x,S y⟫_ℝ)
    (hT : ∀ x y, ⟪T x,y⟫_ℝ = -⟪x,T y⟫_ℝ) :
    ‖S u + T u‖^2 = ‖S u‖^2+‖T u‖^2+⟪S (T u)-T (S u),u⟫_ℝ := by
  rw [norm_add_sq_real,inner_sub_left,hS (T u) u,hT (S u) u,real_inner_comm (T u) (S u)]
  ring

/-- The exact two-energy absorption needed after the genuine wave
and transport estimates are established. The floor controls the
same weighted zeroth-order energies, not any unweighted replacement. -/
theorem subsonicWave_transport_absorb (C : ℝ) (hC : 1≤C) :
    ∃ L≥1, ∃ B≥0, ∀ E W P Q Rw Rt : ℝ,
      0≤E → 0≤W → 0≤P → 0≤Q → 0≤Rw → 0≤Rt →
      E≤C*P → W≤Q →
      P≤C*((E+W)/L+Rw) → Q≤C*((E+W)/L^2+Rt) →
      E+W≤B*(Rw+Rt) := by
  let L := 4*C^2+4*C+1
  let B := 2*C^2+2*C
  have hL : 1≤L := by unfold L; nlinarith
  have hL0 : 0<L := lt_of_lt_of_le zero_lt_one hL
  have hL1 : 4*C^2≤L := by unfold L; linarith
  have hL2 : 4*C≤L^2 := by
    have h : L ≤ L^2 := by nlinarith [mul_nonneg hL0.le (sub_nonneg.mpr hL)]
    unfold L at h ⊢
    nlinarith
  refine ⟨L,hL,B,by unfold B; positivity,?_⟩
  intro E W P Q Rw Rt hE hW hP hQ hRw hRt hEP hWQ hPS hQS
  let M:=E+W
  have hM : 0≤M := add_nonneg hE hW
  have h1 : C^2*(M/L) ≤ M/4 := by
    apply (le_div_iff₀ (by norm_num : 0<(4:ℝ))).mpr
    have h := mul_le_mul_of_nonneg_right hL1 (div_nonneg hM hL0.le)
    rw [mul_div_cancel₀ _ hL0.ne'] at h
    nlinarith only [h]
  have h2 : C*(M/L^2) ≤ M/4 := by
    apply (le_div_iff₀ (by norm_num : 0<(4:ℝ))).mpr
    have h := mul_le_mul_of_nonneg_right hL2 (div_nonneg hM (sq_nonneg L))
    rw [mul_div_cancel₀ _ (pow_ne_zero _ hL0.ne')] at h
    nlinarith only [h]
  have h3 := mul_le_mul_of_nonneg_left hPS (show 0≤C by linarith)
  have h4 : E≤M/4+C^2*Rw := by
    nlinarith only [hEP,h3,h1]
  have h5 : W≤M/4+C*Rt := by
    nlinarith only [hWQ,hQS,h2]
  unfold M at h4 h5
  unfold B
  nlinarith only [h4,h5,mul_nonneg (sq_nonneg C) hRt,
    mul_nonneg (show 0≤C by linarith) hRw]

/-- Scalar elimination in the integrated leading wave estimate.
The twist bound, the zero-mean Poincaré absorption of the
logarithmic deficit, and the variable-coefficient errors appear
as the separate terms supplied by the differential proof. -/
theorem subsonicWave_coercivity {δ : ℝ} (hδ : 0<δ) :
    ∃ η>0, ∃ c>0, ∀ D V G U K deficit error P : ℝ,
      0≤D→0≤V→0≤G→0≤U→
      K≤(1-δ/2)*G+η*(V+U)→
      deficit≤U+V/2→
      error≤η*(D+V+G+U)→
      2*D+2*(V+G-K+U)-deficit-error≤P→
      c*(D+V+G+U)≤P := by
  let η:=min (δ/8) (1/8)
  let c:=min (δ/2) (1/2)
  have hη : 0<η:=lt_min (by positivity) (by norm_num)
  have hc : 0<c:=lt_min (by positivity) (by norm_num)
  have hηδ : η≤δ/8 := min_le_left _ _
  have hη₁ : η≤1/8 := min_le_right _ _
  have hcδ : c≤δ/2 := min_le_left _ _
  have hc₁ : c≤1/2 := min_le_right _ _
  refine ⟨η,hη,c,hc,?_⟩
  intro D V G U K F E P hD hV hG hU hK hF hE hP
  have hD' : c*D≤(2-η)*D := mul_le_mul_of_nonneg_right (by linarith) hD
  have hV' : c*V≤(3/2-3*η)*V := mul_le_mul_of_nonneg_right (by linarith) hV
  have hG' : c*G≤(δ-η)*G := mul_le_mul_of_nonneg_right (by linarith) hG
  have hU' : c*U≤(1-3*η)*U := mul_le_mul_of_nonneg_right (by linarith) hU
  nlinarith only [hD',hV',hG',hU',hK,hF,hE,hP]


end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity

