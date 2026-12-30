/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.FiniteIsotropicGeometry
public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.StaggeredReflectionSigns
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Tactic.Ring

/-!
# Isotropic staggered plaquette law

An adjacent exchange of coordinate axes is implemented in the periodic
staggered matrix by the site parity product at the two exchanged
coordinates. The exact even-side wraparound parity rule gives the
required link signs. Products of these adjacent exchanges implement
the complete four-axis permutation group. The frozen temporal
antiperiodic seam is removed only in the harmonic-invariant weighted
integral, not by asserting pointwise invariance of the AP weight.
-/

@[expose] public noncomputable section
namespace TruthMines.Results.ChiralCriticalQED4DGlobalScreening

open MeasureTheory Finset Matrix
open scoped BigOperators Matrix
open TruthMines.Core.MeasureTheory.GaugeTheory

variable {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]

omit [∀ μ, NeZero (L μ)] in
private theorem singletonParity_cases (i : Fin 4) (x : Site4D L) :
    siteParity {i} x = 1 ∨ siteParity {i} x = -1 := by
  have h := siteParity_sq {i} x
  rcases mul_eq_zero.mp (show (siteParity {i} x - 1)*(siteParity {i} x + 1)=0 by
    nlinarith only [h]) with h₁ | h₂
  · exact Or.inl (sub_eq_zero.mp h₁)
  · exact Or.inr (eq_neg_of_add_eq_zero_left h₂)

/-- Phase `(-1)^(x_a x_b)`, expressed through the existing exact
singleton site parities, including their even-side wrap rule. -/
private def adjacentStaggeredPhase (a b : Fin 4) (x : Site4D L) : ℂ :=
  ((if siteParity {a} x = 1 then 1 else siteParity {b} x) : ℝ)

private def adjacentEtaRatio (a b : Fin 4) (x : Site4D L) (μ : Fin 4) : ℝ :=
  if μ=a then siteParity {b} x else if μ=b then siteParity {a} x else 1

omit [∀ μ, NeZero (L μ)] in
private theorem adjacentStaggeredPhase_unit (a b : Fin 4) (x : Site4D L) :
    star (adjacentStaggeredPhase a b x)*adjacentStaggeredPhase a b x=1 := by
  rcases singletonParity_cases a x with ha | ha <;>
    rcases singletonParity_cases b x with hb | hb <;>
    norm_num [adjacentStaggeredPhase,ha,hb]

private theorem adjacentStaggeredPhase_shift (hEven : ∀ i,2 ∣ L i)
    (a b : Fin 4) (hab : a≠b) (x : Site4D L) (μ : Fin 4) :
    star (adjacentStaggeredPhase a b x)*adjacentStaggeredPhase a b (shiftSite x μ) =
      (adjacentEtaRatio a b x μ : ℂ) := by
  unfold adjacentStaggeredPhase adjacentEtaRatio
  rw [siteParity_shift hEven,siteParity_shift hEven]
  simp only [Finset.mem_singleton]
  by_cases ha : μ=a
  · subst μ
    rcases singletonParity_cases a x with h₁ | h₁ <;>
      rcases singletonParity_cases b x with h₂ | h₂ <;>
      norm_num [hab,h₁,h₂]
  · by_cases hb : μ=b
    · subst μ
      rcases singletonParity_cases a x with h₁ | h₁ <;>
        rcases singletonParity_cases b x with h₂ | h₂ <;>
        norm_num [hab,ha,h₁,h₂]
    · rcases singletonParity_cases a x with h₁ | h₁ <;>
        rcases singletonParity_cases b x with h₂ | h₂ <;>
        norm_num [ha,hb,h₁,h₂]

private theorem negOnePower_sq (m : ℕ) :
    ((-1 : ℝ)^m)*((-1 : ℝ)^m)=1 := by
  rw [← pow_add,← two_mul,pow_mul]
  norm_num

omit [∀ μ, NeZero (L μ)] in
/-- Exchange consecutive positions in the ordered staggered exponent.
The extra singleton parity is exactly the phase ratio on a link. -/
private theorem staggeredEta_adjacent (hIso : ∀ i j,L i=L j)
    (a b : Fin 4) (hab : a.val+1=b.val) (x : Site4D L) (μ : Fin 4) :
    staggeredEta (isotropicSiteEquiv (Equiv.swap a b) hIso x) (Equiv.swap a b μ) =
      staggeredEta x μ * adjacentEtaRatio a b x μ := by
  fin_cases a <;> fin_cases b <;> norm_num at hab
  all_goals fin_cases μ
  all_goals simp [staggeredEta,adjacentEtaRatio,siteParity,Finset.sum_filter,
    Fin.sum_univ_four,isotropicSiteEquiv_val,Equiv.symm_swap,Equiv.swap_apply_def,
    pow_add,negOnePower_sq,mul_assoc,mul_left_comm,mul_comm]
  all_goals first | ring | rw [mul_left_comm,negOnePower_sq,mul_one]
  rw [show (-1 : ℝ)^((x 1).val*2)=1 by rw [Nat.mul_comm,pow_mul]; norm_num,mul_one]

private theorem adjacentPhase_permLinks (hEven : ∀ i,2 ∣ L i)
    (hIso : ∀ i j,L i=L j) (a b : Fin 4) (hab : a≠b)
    (U : Link4D L→ℂ) (x : Site4D L) (μ : Fin 4) :
    sitePhaseLinks (adjacentStaggeredPhase a b)
        (fun p ↦ U (isotropicLinkEquiv (Equiv.swap a b) hIso p)) (x,μ) =
      (adjacentEtaRatio a b x μ : ℂ)*U (isotropicSiteEquiv (Equiv.swap a b) hIso x,Equiv.swap a b μ) := by
  simp only [sitePhaseLinks,isotropicLinkEquiv_apply]
  calc
    _ = (star (adjacentStaggeredPhase a b x)*
        adjacentStaggeredPhase a b (shiftSite x μ)) *
        U (isotropicSiteEquiv (Equiv.swap a b) hIso x,Equiv.swap a b μ) := by ring
    _ = _ := by rw [adjacentStaggeredPhase_shift hEven a b hab]

private theorem staggeredLinkMatrix_det_adjacent (hEven : ∀ i,2 ∣ L i)
    (hIso : ∀ i j,L i=L j) (a b : Fin 4) (hab : a.val+1=b.val)
    (m : ℝ) (U : Link4D L→ℂ) :
    (staggeredLinkMatrix m (fun p ↦ U (isotropicLinkEquiv (Equiv.swap a b) hIso p))).det =
      (staggeredLinkMatrix m U).det := by
  let σ := Equiv.swap a b
  let e := isotropicSiteEquiv σ hIso
  let U' : Link4D L→ℂ := fun p ↦ U (isotropicLinkEquiv σ hIso p)
  have hn : a≠b := by intro h; subst b; omega
  have hshift (x y : Site4D L) (μ : Fin 4) :
      e y=shiftSite (e x) (σ μ) ↔ y=shiftSite x μ := by
    change isotropicSiteEquiv σ hIso y=shiftSite (isotropicSiteEquiv σ hIso x) (σ μ) ↔ _
    rw [← isotropicSiteEquiv_shiftSite]
    exact e.injective.eq_iff
  have hη (x : Site4D L) (μ : Fin 4) :
      (staggeredEta (e x) (σ μ) : ℂ) =
        (staggeredEta x μ : ℂ)*(adjacentEtaRatio a b x μ : ℂ) := by
    exact_mod_cast staggeredEta_adjacent hIso a b hab x μ
  have hreindex : staggeredLinkMatrix m (sitePhaseLinks (adjacentStaggeredPhase a b) U') =
      (staggeredLinkMatrix m U).submatrix e e := by
    ext x y
    change staggeredLinkMatrix m (sitePhaseLinks (adjacentStaggeredPhase a b) U') x y =
      staggeredLinkMatrix m U (e x) (e y)
    unfold staggeredLinkMatrix
    simp only [show e x=e y ↔ x=y from e.injective.eq_iff]
    congr 2
    rw [← Equiv.sum_comp σ (fun μ : Fin 4 ↦ (staggeredEta (e x) μ : ℂ)*
      ((if e y=shiftSite (e x) μ then U (e x,μ) else 0) -
       (if e x=shiftSite (e y) μ then star (U (e y,μ)) else 0)))]
    apply Finset.sum_congr rfl
    intro μ _
    simp only [hshift]
    have hp (z : Site4D L) :
        sitePhaseLinks (adjacentStaggeredPhase a b) U' (z,μ) =
          (adjacentEtaRatio a b z μ : ℂ)*U (e z,σ μ) :=
      adjacentPhase_permLinks hEven hIso a b hn U z μ
    rw [hp x,hp y,star_mul,show star (adjacentEtaRatio a b y μ : ℂ) =
      (adjacentEtaRatio a b y μ : ℂ) from Complex.conj_ofReal _]
    have hf : (staggeredEta x μ : ℂ) *
        (if y=shiftSite x μ then (adjacentEtaRatio a b x μ : ℂ)*U (e x,σ μ) else 0) =
        (staggeredEta (e x) (σ μ) : ℂ) *
        (if y=shiftSite x μ then U (e x,σ μ) else 0) := by
      by_cases h : y=shiftSite x μ
      · rw [ite_eq_left h,ite_eq_left h,hη x μ]; ring
      · simp only [ite_eq_right h,mul_zero]
    have hb : (staggeredEta x μ : ℂ) *
        (if x=shiftSite y μ then star (U (e y,σ μ))*(adjacentEtaRatio a b y μ : ℂ) else 0) =
        (staggeredEta (e x) (σ μ) : ℂ) *
        (if x=shiftSite y μ then star (U (e y,σ μ)) else 0) := by
      by_cases h : x=shiftSite y μ
      · have h₁ : staggeredEta x μ=staggeredEta y μ := by rw [h,staggeredEta_shift]
        have h₂ : staggeredEta (e x) (σ μ)=staggeredEta (e y) (σ μ) := by
          rw [(hshift y x μ).mpr h,staggeredEta_shift]
        rw [ite_eq_left h,ite_eq_left h,h₁,h₂,hη y μ]
        ring
      · simp only [ite_eq_right h,mul_zero]
    rw [mul_sub,mul_sub,hf,hb]
  have hd := congrArg Matrix.det hreindex
  rw [staggeredLinkMatrix_det_phase m _ (adjacentStaggeredPhase_unit a b),
    Matrix.det_submatrix_equiv_self] at hd
  exact hd

private theorem isotropicSiteEquiv_mul_local (σ τ : Equiv.Perm (Fin 4))
    (hIso : ∀ i j,L i=L j) (x : Site4D L) :
    isotropicSiteEquiv (σ*τ) hIso x =
      isotropicSiteEquiv σ hIso (isotropicSiteEquiv τ hIso x) := by
  funext i
  apply ZMod.val_injective
  rw [isotropicSiteEquiv_val,isotropicSiteEquiv_val,isotropicSiteEquiv_val]
  rfl

private theorem isotropicLinkEquiv_mul_local (σ τ : Equiv.Perm (Fin 4))
    (hIso : ∀ i j,L i=L j) (p : Link4D L) :
    isotropicLinkEquiv (σ*τ) hIso p =
      isotropicLinkEquiv σ hIso (isotropicLinkEquiv τ hIso p) := by
  rcases p with ⟨x,μ⟩
  simp only [isotropicLinkEquiv_apply,isotropicSiteEquiv_mul_local]
  rfl

omit [∀ μ, NeZero (L μ)] in
private theorem isotropicLinkEquiv_one_local (hIso : ∀ i j,L i=L j) (p : Link4D L) :
    isotropicLinkEquiv 1 hIso p=p := by
  rcases p with ⟨x,μ⟩
  rw [isotropicLinkEquiv_apply]
  congr 1

/-- Generate the four-coordinate permutation group from its three
consecutive exchanges, abstractly in the predicate being transported. -/
private theorem permOfAdjacent (P : Equiv.Perm (Fin 4)→Prop)
    (h1 : P 1) (hmul : ∀ σ τ, P σ → P τ → P (σ*τ))
    (h01 : P (Equiv.swap 0 1)) (h12 : P (Equiv.swap 1 2))
    (h23 : P (Equiv.swap 2 3)) (σ : Equiv.Perm (Fin 4)) : P σ := by
  have h02 : P (Equiv.swap 0 2) := by
    rw [show Equiv.swap (0:Fin 4) 2 =
      Equiv.swap 0 1*Equiv.swap 1 2*Equiv.swap 0 1 by decide]
    exact hmul _ _ (hmul _ _ h01 h12) h01
  have h13 : P (Equiv.swap 1 3) := by
    rw [show Equiv.swap (1:Fin 4) 3 =
      Equiv.swap 1 2*Equiv.swap 2 3*Equiv.swap 1 2 by decide]
    exact hmul _ _ (hmul _ _ h12 h23) h12
  have h03 : P (Equiv.swap 0 3) := by
    rw [show Equiv.swap (0:Fin 4) 3 =
      Equiv.swap 0 2*Equiv.swap 2 3*Equiv.swap 0 2 by decide]
    exact hmul _ _ (hmul _ _ h02 h23) h02
  have hrefl : Equiv.refl (Fin 4) = (1 : Equiv.Perm (Fin 4)) := by ext z; simp
  have hswap (i j : Fin 4) : P (Equiv.swap i j) := by
    fin_cases i <;> fin_cases j
    · change P (Equiv.swap 0 0); simpa only [Equiv.swap_self,hrefl] using h1
    · exact h01
    · exact h02
    · exact h03
    · change P (Equiv.swap 1 0); rw [Equiv.swap_comm]; exact h01
    · change P (Equiv.swap 1 1); simpa only [Equiv.swap_self,hrefl] using h1
    · exact h12
    · exact h13
    · change P (Equiv.swap 2 0); rw [Equiv.swap_comm]; exact h02
    · change P (Equiv.swap 2 1); rw [Equiv.swap_comm]; exact h12
    · change P (Equiv.swap 2 2); simpa only [Equiv.swap_self,hrefl] using h1
    · exact h23
    · change P (Equiv.swap 3 0); rw [Equiv.swap_comm]; exact h03
    · change P (Equiv.swap 3 1); rw [Equiv.swap_comm]; exact h13
    · change P (Equiv.swap 3 2); rw [Equiv.swap_comm]; exact h23
    · change P (Equiv.swap 3 3); simpa only [Equiv.swap_self,hrefl] using h1
  exact Equiv.Perm.swap_induction_on σ h1
    (fun τ i j _ hτ ↦ hmul _ _ (hswap i j) hτ)

/-- The periodic staggered determinant is invariant under the actual
isotropic link permutation. All transpositions are generated by the
three adjacent exchanges, with the genuine even-torus phase above. -/
theorem staggeredLinkMatrix_det_perm (hEven : ∀ i,2 ∣ L i)
    (hIso : ∀ i j,L i=L j) (σ : Equiv.Perm (Fin 4))
    (m : ℝ) (U : Link4D L→ℂ) :
    (staggeredLinkMatrix m (fun p ↦ U (isotropicLinkEquiv σ hIso p))).det =
      (staggeredLinkMatrix m U).det := by
  let Good (τ : Equiv.Perm (Fin 4)) : Prop := ∀ m : ℝ, ∀ U : Link4D L→ℂ,
    (staggeredLinkMatrix m (fun p ↦ U (isotropicLinkEquiv τ hIso p))).det =
      (staggeredLinkMatrix m U).det
  have hone : Good 1 := by intro m U; simp only [isotropicLinkEquiv_one_local]
  have hmul (σ τ : Equiv.Perm (Fin 4)) (hσ : Good σ) (hτ : Good τ) : Good (σ*τ) := by
    intro m U
    simp only [isotropicLinkEquiv_mul_local]
    exact (hτ m (fun p ↦ U (isotropicLinkEquiv σ hIso p))).trans (hσ m U)
  have h01 : Good (Equiv.swap (0:Fin 4) 1) :=
    fun m U ↦ staggeredLinkMatrix_det_adjacent hEven hIso 0 1 (by decide) m U
  have h12 : Good (Equiv.swap (1:Fin 4) 2) :=
    fun m U ↦ staggeredLinkMatrix_det_adjacent hEven hIso 1 2 (by decide) m U
  have h23 : Good (Equiv.swap (2:Fin 4) 3) :=
    fun m U ↦ staggeredLinkMatrix_det_adjacent hEven hIso 2 3 (by decide) m U
  exact (permOfAdjacent Good hone hmul h01 h12 h23 σ) m U

/-- Periodic representative used in the harmonic-invariant integral;
the frozen temporal antiperiodic weight is unchanged. -/
def staggeredPeriodicFermionWeight (nf : ℕ) (m e₀ : ℝ) (A : NoncompactGaugeConfig L) : ℝ :=
  ((staggeredLinkMatrix m (periodicLinks e₀ A)).det ^ nf).re

theorem staggeredPeriodicFermionWeight_perm (hEven : ∀ i,2 ∣ L i)
    (σ : Equiv.Perm (Fin 4)) (hIso : ∀ i j,L i=L j)
    (nf : ℕ) (m e₀ : ℝ) (A : NoncompactGaugeConfig L) :
    staggeredPeriodicFermionWeight nf m e₀ (permRealLinks σ hIso A)=
      staggeredPeriodicFermionWeight nf m e₀ A := by
  unfold staggeredPeriodicFermionWeight
  rw [periodicLinks_permRealLinks,staggeredLinkMatrix_det_perm hEven hIso]

theorem staggeredPeriodicFermionWeight_period (hSize : ∀ i,1<L i)
    (nf : ℕ) (m e₀ : ℝ) (he : 0<e₀) (α : Fin 4) (A : NoncompactGaugeConfig L) :
    staggeredPeriodicFermionWeight nf m e₀ (A+harmonicAngleShift α e₀ (2*Real.pi))=
      staggeredPeriodicFermionWeight nf m e₀ A := by
  unfold staggeredPeriodicFermionWeight
  rw [← periodicLinks_fullPeriod α (hSize α) e₀ he.ne',staggeredLinkMatrix_det_phase _ _ (axisSitePhase_unit α _)]

theorem staggeredFermionWeight_halfPeriod (h0 : 1<L 0) (nf : ℕ) (m e₀ : ℝ)
    (he : 0<e₀) (A : NoncompactGaugeConfig L) :
    staggeredFermionWeight nf m e₀ A =
      staggeredPeriodicFermionWeight nf m e₀ (A+harmonicAngleShift 0 e₀ Real.pi) := by
  unfold staggeredFermionWeight staggeredPeriodicFermionWeight
  rw [staggeredDiracMatrix_det_periodicHalfShift h0 m e₀ he.ne']

theorem staggeredFermionIntegral_eq_periodic (hSize : ∀ i,1<L i)
    (nf : ℕ) (m e₀ ξ : ℝ) (he : 0<e₀) (F : NoncompactGaugeConfig L→ℝ)
    (hF : ∀ α θ A,F (A+harmonicAngleShift α e₀ θ)=F A) :
    (∫ A,staggeredFermionWeight nf m e₀ A*F A ∂originalMaxwellMeasure e₀ ξ) =
      ∫ A,staggeredPeriodicFermionWeight nf m e₀ A*F A ∂originalMaxwellMeasure e₀ ξ := by
  calc
    _ = ∫ A,staggeredPeriodicFermionWeight nf m e₀ (A+harmonicAngleShift 0 e₀ Real.pi)*
      F (A+harmonicAngleShift 0 e₀ Real.pi) ∂originalMaxwellMeasure e₀ ξ := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun A ↦ by
        simp only [staggeredFermionWeight_halfPeriod (hSize 0) nf m e₀ he,hF])
    _ = _ := originalMaxwell_integral_harmonicHalfShift 0 e₀ ξ he
      (fun A ↦ staggeredPeriodicFermionWeight nf m e₀ A*F A)
      (fun A ↦ by rw [staggeredPeriodicFermionWeight_period hSize nf m e₀ he,hF])

theorem staggeredWeightedPlaquetteExpectation_perm (hSize : ∀ i,1<L i)
    (hEven : ∀ i,2 ∣ L i) (hIso : ∀ i j,L i=L j) (σ : Equiv.Perm (Fin 4))
    (nf : ℕ) (m e₀ ξ : ℝ) (he : 0<e₀) (G : PlaquetteConfigZ4→ℝ) :
    fermionWeightedExpectation (L:=L) e₀ ξ (staggeredFermionWeight nf m e₀)
        (fun A ↦ G (permPlaquetteConfigZ4 σ (torusPlaquetteConfigZ4 A))) =
      fermionWeightedExpectation (L:=L) e₀ ξ (staggeredFermionWeight nf m e₀)
        (fun A ↦ G (torusPlaquetteConfigZ4 A)) := by
  unfold fermionWeightedExpectation
  congr 1
  simp_rw [mul_assoc,← originalMaxwell_integral_real]
  rw [staggeredFermionIntegral_eq_periodic hSize nf m e₀ ξ he
    (fun A ↦ G (permPlaquetteConfigZ4 σ (torusPlaquetteConfigZ4 A)))
    (fun α θ A ↦ by rw [torusPlaquetteConfigZ4_harmonicAngleShift]),
    staggeredFermionIntegral_eq_periodic hSize nf m e₀ ξ he
      (fun A ↦ G (torusPlaquetteConfigZ4 A))
      (fun α θ A ↦ by rw [torusPlaquetteConfigZ4_harmonicAngleShift])]
  simp_rw [← torusPlaquetteConfigZ4_permRealLinks σ hIso]
  have h := originalMaxwell_integral_permRealLinks σ hIso e₀ ξ
    (fun A ↦ staggeredPeriodicFermionWeight nf m e₀ A*G (torusPlaquetteConfigZ4 A))
  simpa only [staggeredPeriodicFermionWeight_perm hEven] using h

/-- The frozen nonnegative-mass staggered plaquette probability is
invariant under every permutation of the axes on isotropic tori. -/
theorem staggeredPlaquetteProbability_perm (K : Fin 4→ℕ) (hK : ∀ i,1≤K i)
    (hL : ∀ i,L i=4*K i) (hEven : ∀ i,2 ∣ L i)
    (Nf : ℕ) (hNf : 1≤Nf) (m e₀ ξ : ℝ) (hm : 0≤m) (he : 0<e₀) (hξ : 0<ξ)
    (hIso : ∀ i j,L i=L j) (σ : Equiv.Perm (Fin 4)) :
    Measure.map (permPlaquetteConfigZ4 σ)
      (staggeredPlaquetteProbability (L:=L) hEven Nf m e₀ ξ hm he hξ : Measure PlaquetteConfigZ4) =
      (staggeredPlaquetteProbability (L:=L) hEven Nf m e₀ ξ hm he hξ : Measure PlaquetteConfigZ4) := by
  have hSize (i : Fin 4) : 1<L i := by rw [hL]; have := hK i; omega
  have hZ := staggeredPartition_positive_of_haar K hK hL Nf hNf m e₀ ξ hm he hξ
  apply plaquetteProbability_map_eq_of_integrals _ _ (continuous_permPlaquetteConfigZ4 σ)
  intro f
  change (∫ F,((f : PlaquetteConfigZ4→ℝ) ∘ permPlaquetteConfigZ4 σ) F
    ∂(staggeredPlaquetteProbability (L:=L) hEven Nf m e₀ ξ hm he hξ : Measure PlaquetteConfigZ4))=_
  rw [integral_staggeredPlaquetteProbability hEven Nf m e₀ ξ hm he hξ hZ _
    (f.continuous.comp (continuous_permPlaquetteConfigZ4 σ)),
    integral_staggeredPlaquetteProbability hEven Nf m e₀ ξ hm he hξ hZ _ f.continuous]
  simp only [Function.comp_apply,← staggeredWeightedExpectation_eq]
  exact staggeredWeightedPlaquetteExpectation_perm hSize hEven hIso σ Nf m e₀ ξ he f

end TruthMines.Results.ChiralCriticalQED4DGlobalScreening
