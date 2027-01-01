/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativePreparedIKCapFields5
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativeBundleRellichIntegrated5

@[expose] public noncomputable section

open Filter Finset Function MeasureTheory Set
open scoped ContDiff BigOperators Real Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
open UnadaptedReslicing IKFive TruthMines.Core.Geometry.Lorentzian.CoordinateTensor

variable {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}

def nativeCapJetSq5 (S : CompactT2HorizonShell3) (g : Sym2Field5) (Ω₁ Ω₂ : ℝ)
    (u : Vec4→NativeTensorFibre5 3) (X : Vec4) : ℝ :=
  ∑ i : Fin 5, ‖nativeOrbitReferenceJet5 S g Ω₁ Ω₂ u X i‖^2

def nativeCapMassSq5 {n : ℕ} (S : CompactT2HorizonShell3) (g : Sym2Field5)
    (δ η τ : ℝ) (u : Vec4→NativeTensorFibre5 n) (X : Vec4) : ℝ :=
  (nativeCappedRate4 S g δ η τ X)^2 * ‖u X‖^2

lemma nativeCapJetSq_nonneg5 (u : Vec4→NativeTensorFibre5 3) (X : Vec4) :
    0≤nativeCapJetSq5 S g Ω₁ Ω₂ u X :=
  Finset.sum_nonneg fun _i _=>sq_nonneg _

lemma nativeCapMassSq_nonneg5 {n : ℕ} (δ η τ : ℝ) (u : Vec4→NativeTensorFibre5 n) (X : Vec4) :
    0≤nativeCapMassSq5 S g δ η τ u X := by unfold nativeCapMassSq5; positivity

/-- The arithmetic mode penalty is quantitatively bounded by the actual
five reference first jets and the mass energy. Constants depend on geometry,
not on the desired absorption coefficient. -/
theorem nativeCapLieEnergy_uniform5
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂) :
    ∃ C>0, ∀ (F : Tensor13Field5),
      (∀ i j k l,ContDiffOn ℝ (1 : ℕ∞) (fun z=>F z i j k l) S.collarDomain5) →
      ∀ X∈nativeSignedShell4 S,∀ lam≥1,
      let u := fun Y=>packNativeTensor5 (ikTensorField13_5 F (embed4_5 0 Y))
      (1/(calR4 S g X)^2) *
        orbitTensorSq5 (lieDeriv13_5 (torusLinGen5 Ω₁ Ω₂) F) (embed4_5 0 X) +
        orbitTensorSq5 (lieDeriv13_5 (torusLinGen5 1 0) F) (embed4_5 0 X) +
        orbitTensorSq5 (lieDeriv13_5 (torusLinGen5 0 1) F) (embed4_5 0 X) ≤
        C*(nativeCapJetSq5 S g Ω₁ Ω₂ u X + lam^2*‖u X‖^2) := by
  obtain ⟨C₁,hC₁,h₁⟩:=nativeOrbitLie_reference_uniform5 D 1 0
  obtain ⟨C₂,hC₂,h₂⟩:=nativeOrbitLie_reference_uniform5 D 0 1
  let C := 1+25*C₁^2+25*C₂^2
  have hC : 0<C := by unfold C; positivity
  refine ⟨C,hC,?_⟩
  intro F hF X hx lam hlam u
  let z := fun i=>nativeOrbitReferenceJet5 S g Ω₁ Ω₂ u X i
  let E := nativeCapJetSq5 S g Ω₁ Ω₂ u X + lam^2*‖u X‖^2
  have hE : 0≤E := by unfold E; exact add_nonneg (nativeCapJetSq_nonneg5 u X) (by positivity)
  have hlam' : 0≤lam := by linarith
  have hlam2 : 1≤lam^2 := by nlinarith
  have hu2 : ‖u X‖^2≤E := by
    calc
      _≤lam^2*‖u X‖^2 := by nlinarith [mul_le_mul_of_nonneg_right hlam2 (sq_nonneg ‖u X‖)]
      _≤E := le_add_of_nonneg_left (nativeCapJetSq_nonneg5 u X)
  have hzi (i : Fin 5) : ‖z i‖^2≤E :=
    (Finset.single_le_sum (fun j _=>sq_nonneg ‖z j‖) (Finset.mem_univ i)).trans
      (le_add_of_nonneg_right (mul_nonneg (sq_nonneg lam) (sq_nonneg ‖u X‖)))
  have hS := Real.sq_sqrt hE
  have hu : ‖u X‖≤Real.sqrt E := (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp (by rw [hS];exact hu2)
  have hz (i : Fin 5) : ‖z i‖≤Real.sqrt E :=
    (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp (by rw [hS];exact hzi i)
  have hsum : (∑ j : Fin 4,‖z j.succ‖)+‖u X‖ ≤ 5*Real.sqrt E := by
    rw [Fin.sum_univ_four]
    linarith only [hz (Fin.succ (0:Fin 4)),hz (Fin.succ (1:Fin 4)),hz (Fin.succ (2:Fin 4)),
      hz (Fin.succ (3:Fin 4)),hu]
  let L (a b : ℝ) := packNativeTensor5 (ikTensorField13_5 (lieDeriv13_5 (torusLinGen5 a b) F) (embed4_5 0 X))
  have hL₁ : ‖L 1 0‖≤C₁*(5*Real.sqrt E) :=
    (h₁ F hF X hx.1).trans (mul_le_mul_of_nonneg_left hsum hC₁)
  have hL₂ : ‖L 0 1‖≤C₂*(5*Real.sqrt E) :=
    (h₂ F hF X hx.1).trans (mul_le_mul_of_nonneg_left hsum hC₂)
  have hL₁' := pow_le_pow_left₀ (norm_nonneg _) hL₁ 2
  have hL₂' := pow_le_pow_left₀ (norm_nonneg _) hL₂ 2
  rw [mul_pow,mul_pow,hS] at hL₁' hL₂'
  have hL₀ : L Ω₁ Ω₂=-(calR4 S g X) • z 0 := nativeOrbitLie_stationary_eq5 hF hx
  have hρ : calR4 S g X≠0 := div_ne_zero hx.2 (collingFactor4_pos S g X).ne'
  simp only [orbitTensorSq_pack_norm5]
  change 1/(calR4 S g X)^2*‖L Ω₁ Ω₂‖^2+‖L 1 0‖^2+‖L 0 1‖^2≤C*E
  rw [hL₀,norm_smul,Real.norm_eq_abs,abs_neg,mul_pow,sq_abs]
  have he : 1/(calR4 S g X)^2*((calR4 S g X)^2*‖z 0‖^2)=‖z 0‖^2 := by field_simp
  rw [he]
  unfold C
  nlinarith only [hL₁',hL₂',hzi 0]

/-- Compactly localized scalar integrands, even with singular coefficients
away from their support, have genuine integrable representatives. -/
lemma nativeCap_compact_integrable5 {K : Set Vec4} {f : Vec4→ℝ}
    (hK : IsCompact K) (hf : ContinuousOn f K) (hz : ∀ X∉K,f X=0) :
    Integrable f := by
  have he : K.indicator f=f := by
    funext X
    by_cases hX : X∈K
    · simp [hX]
    · simp [hX,hz X hX]
  rw [←he,integrable_indicator_iff hK.measurableSet]
  exact hf.integrableOn_compact hK

lemma nativeCapJet_integrable5 (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂)
    {K : Set Vec4} (hK : IsCompact K) (hKS : K⊆nativeSignedShell4 S)
    {u : Vec4→NativeTensorFibre5 3}
    (hu : ContDiffOn ℝ 1 u (nativeSignedShell4 S))
    (hzero : ∀ X∉K,u X=0) :
    Integrable (fun X=>nativeCapJetSq5 S g Ω₁ Ω₂ u X * nativeLogDensity4 S X) := by
  have hsup : tsupport u⊆K :=
    closure_minimal (fun X hX=>by by_contra hn;exact hX (hzero X hn)) hK.isClosed
  apply nativeCap_compact_integrable5 hK
  · apply ContinuousOn.mul _ ((nativeLogDensity_smooth4 S).continuousOn.mono hKS)
    unfold nativeCapJetSq5
    apply continuousOn_finsetSum
    intro i _
    have hj := nativeBundleDirectional_continuousOn4 (nativeSignedShell_open4 S)
      (nativeReferenceBase_smooth4 D i).continuousOn (nativeReferenceSpin_smooth4 (n:=3) D i).continuousOn hu
    exact (hj.norm.pow 2).mono hKS
  · intro X hX
    have hz (i : Fin 5) : nativeOrbitReferenceJet5 S g Ω₁ Ω₂ u X i=0 :=
      nativeBundleDirectional_zero_off4 _ _ (fun hh=>hX (hsup hh))
    simp [nativeCapJetSq5,hz]

lemma nativeCapMass_integrable5 {n : ℕ} (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂)
    (δ η τ : ℝ) {K : Set Vec4} (hK : IsCompact K) (hKS : K⊆nativeSignedShell4 S)
    {u : Vec4→NativeTensorFibre5 n} (hu : ContinuousOn u K)
    (hzero : ∀ X∉K,u X=0) :
    Integrable (fun X=>nativeCapMassSq5 S g δ η τ u X * nativeLogDensity4 S X) := by
  apply nativeCap_compact_integrable5 hK
  · exact ((((nativeCappedRate_contDiff_one4 D δ η τ).continuousOn.mono hKS).pow 2).mul
      (hu.norm.pow 2)).mul ((nativeLogDensity_smooth4 S).continuousOn.mono hKS)
  · intro X hX
    simp [nativeCapMassSq5,hzero X hX]

end TruthMines.Results.FiveDimDegenerateHawkingRigidity
