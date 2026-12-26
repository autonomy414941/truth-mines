/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Probability.FreeProbability.FreePoissonMoments
public import TruthMines.Core.Probability.FreeProbability.CentralLimit
public import TruthMines.Core.Probability.FreeProbability.KrewerasConnectivity

/-! # Free Poisson limit theorem

Nica–Speicher, Proposition 12.11: all rates and real jump sizes.
The finite Bernoulli rows are genuinely freely independent, and all
their moments converge to the actual scaled Marchenko–Pastur measure.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset MeasureTheory Filter Set
open scoped BigOperators Topology ENNReal
namespace TruthMines.Core.Probability.FreeProbability
open RootBlock MarchenkoPastur
open TruthMines.Core.MeasureTheory.GaugeTheory.CircularUnitaryEnsemble

/-- The actual free Poisson probability measure, with rate lambda
and real jump size alpha. -/
def freePoissonLaw (rate α : ℝ) : Measure ℝ :=
  (mpLaw (Real.sqrt rate)).map (fun x=>α*x)

theorem freePoissonLaw_probability (rate α : ℝ) : IsProbabilityMeasure (freePoissonLaw rate α) := by
  have := mpLaw_probability (Real.sqrt_nonneg rate)
  exact (Measure.isProbabilityMeasure_map_iff
    (show AEMeasurable (fun x : ℝ=>α*x) _ from
      (continuous_const.mul continuous_id).aemeasurable)).mpr inferInstance

theorem freePoissonLaw_zero_rate (α : ℝ) : freePoissonLaw 0 α=Measure.dirac 0 := by
  rw [freePoissonLaw,Real.sqrt_zero,mpLaw_zero,Measure.map_dirac'
    (show Measurable (fun x : ℝ=>α*x) from (continuous_const.mul continuous_id).measurable) 0]
  simp

theorem freePoissonLaw_zero_jump (rate : ℝ) : freePoissonLaw rate 0=Measure.dirac 0 := by
  have := mpLaw_probability (Real.sqrt_nonneg rate)
  simp [freePoissonLaw,Measure.map_const]

theorem freePoissonLaw_integrable_pow (rate α : ℝ) (n : ℕ) :
    Integrable (fun x : ℝ=>x^n) (freePoissonLaw rate α) := by
  rw [freePoissonLaw,integrable_map_measure
    (show AEStronglyMeasurable (fun x : ℝ=>x^n) _ from (continuous_id.pow n).aestronglyMeasurable)
    (show AEMeasurable (fun x : ℝ=>α*x) _ from (continuous_const.mul continuous_id).aemeasurable)]
  change Integrable (fun x : ℝ=>(α*x)^n) (mpLaw (Real.sqrt rate))
  simp_rw [mul_pow]
  exact (mpLaw_integrable_pow (Real.sqrt_nonneg rate) n).const_mul _

theorem freePoissonLaw_moment_scale (rate α : ℝ) (n : ℕ) :
    (∫ x : ℝ,x^n ∂freePoissonLaw rate α)=α^n*(∫ x : ℝ,x^n ∂mpLaw (Real.sqrt rate)) := by
  rw [freePoissonLaw,integral_map
    (show AEMeasurable (fun x : ℝ=>α*x) _ from (continuous_const.mul continuous_id).aemeasurable)
    (show AEStronglyMeasurable (fun x : ℝ=>x^n) _ from (continuous_id.pow n).aestronglyMeasurable)]
  simp_rw [mul_pow]
  exact integral_const_mul _ _

theorem freePoissonLaw_moments (rate α : ℝ) (hrate : 0≤rate) (n : ℕ) :
    (((∫ x : ℝ,x^n ∂freePoissonLaw rate α):ℝ):ℂ)=
      (α:ℂ)^n*∑ P : NCPartition (univ : Finset (Fin n)),(rate:ℂ)^P.val.parts.card := by
  rw [freePoissonLaw_moment_scale,Complex.ofReal_mul,Complex.ofReal_pow,
    mpLaw_moments _ (Real.sqrt_nonneg rate)]
  have he : ((Real.sqrt rate:ℝ):ℂ)^2=(rate:ℂ) := by exact_mod_cast Real.sq_sqrt hrate
  simp_rw [he]

def freePoissonState (rate α : ℝ) : Polynomial ℂ→ₗ[ℂ] ℂ :=
  polynomialLawState (freePoissonLaw rate α) (freePoissonLaw_integrable_pow rate α)

theorem freePoissonState_one (rate α : ℝ) : freePoissonState rate α 1=1 := by
  have := freePoissonLaw_probability rate α
  exact polynomialLawState_one _ _

section Algebraic
variable {A B : Type*} [Ring A] [Algebra ℂ A] [Ring B] [Algebra ℂ B]

theorem scalarCumulant_eq_of_powerMoments (φ : A→ₗ[ℂ] ℂ) (ψ : B→ₗ[ℂ] ℂ)
    (a : A) (b : B) (h : ∀ n : ℕ,0<n→φ (a^n)=ψ (b^n)) (n : ℕ) :
    scalarCumulant φ a n=scalarCumulant ψ b n := by
  unfold scalarCumulant freeCum cumulantPart
  apply sum_congr rfl
  intro P _
  congr 1
  unfold momentPart
  apply prod_congr rfl
  intro C hC
  rw [wordProd_constant,wordProd_constant]
  exact h _ (card_pos.mpr (P.val.nonempty_of_mem_parts hC))

end Algebraic

/-- All genuine positive-order cumulants of the scaled actual measure
are lambda times alpha to their order (including zero or negative jumps). -/
theorem freePoissonState_cumulant (rate α : ℝ) (hrate : 0≤rate) (n : ℕ) (hn : 0<n) :
    scalarCumulant (freePoissonState rate α) Polynomial.X n=(rate:ℂ)*(α:ℂ)^n := by
  let r := Real.sqrt rate
  let φ := mpState r (Real.sqrt_nonneg rate)
  have h (k : ℕ) (_ : 0<k) :
      freePoissonState rate α (Polynomial.X^k)=φ (((α:ℂ) • (Polynomial.X : Polynomial ℂ))^k) := by
    rw [freePoissonState,polynomialLawState_X_pow,freePoissonLaw_moment_scale,
      Complex.ofReal_mul,Complex.ofReal_pow,Algebra.smul_def,mul_pow,← map_pow,← Algebra.smul_def,
      LinearMap.map_smul,smul_eq_mul]
    congr 1
    exact (polynomialLawState_X_pow _ _ k).symm
  rw [scalarCumulant_eq_of_powerMoments _ φ _ _ h n,scalarCumulant,freeCum_scale,
    ← scalarCumulant,mpState_cumulant _ _ _ hn]
  have he : (r:ℂ)^2=(rate:ℂ) := by exact_mod_cast Real.sq_sqrt hrate
  rw [he,mul_comm]

/-- The scalar Bernoulli cumulant polynomial, directly from the
Möbius inversion formula. -/
def bernoulliCumulant (p α : ℂ) (n : ℕ) : ℂ :=
  ∑ P : NCPartition (univ : Finset (Fin n)),
    IncidenceAlgebra.mu ℂ P ⊤ * (p^P.val.parts.card*α^n)

section Bernoulli
variable {A : Type*} [Ring A] [Algebra ℂ A]

theorem scalarCumulant_bernoulli (φ : A→ₗ[ℂ] ℂ) (a : A) (p α : ℂ)
    (h : ∀ n : ℕ,0<n→φ (a^n)=p*α^n) (n : ℕ) :
    scalarCumulant φ a n=bernoulliCumulant p α n := by
  unfold scalarCumulant freeCum cumulantPart bernoulliCumulant
  rw [Finset.Iic_top]
  apply sum_congr rfl
  intro P _
  congr 1
  unfold momentPart
  have he (C : Finset (Fin n)) (hC : C∈P.val.parts) :
      φ (wordProd C (fun _=>a))=p*α^C.card := by
    rw [wordProd_constant]
    exact h _ (card_pos.mpr (P.val.nonempty_of_mem_parts hC))
  rw [show (∏ C∈P.val.parts,φ (wordProd C (fun _=>a)))=
      ∏ C∈P.val.parts,p*α^C.card from prod_congr rfl he,prod_mul_distrib,prod_const,
    prod_pow_eq_pow_sum,P.val.sum_card_parts,card_univ,Fintype.card_fin]

end Bernoulli

private theorem bernoulli_rate_scale (rate : ℂ) (N k : ℕ) (hk : 0<k) :
    ((N+1:ℕ):ℂ)*(rate/((N+1:ℕ):ℂ))^k=rate*(rate/((N+1:ℕ):ℂ))^(k-1) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [Nat.succ_sub_one,pow_succ']
  field_simp

theorem bernoulliCumulant_scaled_limit (rate α : ℂ) (n : ℕ) (hn : 0<n) :
    Tendsto (fun N : ℕ=>((N+1:ℕ):ℂ)*bernoulliCumulant (rate/((N+1:ℕ):ℂ)) α n)
      atTop (𝓝 (rate*α^n)) := by
  let T := (⊤ : NCPartition (univ : Finset (Fin n)))
  have hpart : T.val.parts.card=1 := by
    change (⊤ : Finpartition (univ : Finset (Fin n))).parts.card=1
    rw [top_parts_nonempty _ (univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.1 hn)),Finset.card_singleton]
  have hlim : Tendsto (fun N : ℕ=>rate/((N+1:ℕ):ℂ)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv,Nat.cast_add,Nat.cast_one,one_mul,mul_zero] using
      (tendsto_const_nhds (x:=rate)).mul (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℂ))
  let term (P : NCPartition (univ : Finset (Fin n))) (N : ℕ) :=
    IncidenceAlgebra.mu ℂ P T * (((N+1:ℕ):ℂ)*(rate/((N+1:ℕ):ℂ))^P.val.parts.card)*α^n
  have hterm (P : NCPartition (univ : Finset (Fin n))) :
      Tendsto (term P) atTop (𝓝 (if P=T then rate*α^n else 0)) := by
    by_cases h : P=T
    · subst P
      simp only [ite_true,term,hpart,IncidenceAlgebra.mu_self,one_mul,pow_one]
      have he (N : ℕ) : ((N+1:ℕ):ℂ)*(rate/((N+1:ℕ):ℂ))=rate := by field_simp
      simp_rw [he]
      exact tendsto_const_nhds
    · have hcard : 1<P.val.parts.card := by
        have h' := refinement_card_lt (show P.val≤T.val from le_top)
          (fun he=>h (Subtype.ext he))
        rwa [hpart] at h'
      have he (N : ℕ) : term P N=IncidenceAlgebra.mu ℂ P T *
          (rate*(rate/((N+1:ℕ):ℂ))^(P.val.parts.card-1))*α^n := by
        change IncidenceAlgebra.mu ℂ P T * (((N+1:ℕ):ℂ)*(rate/((N+1:ℕ):ℂ))^P.val.parts.card)*α^n=_
        rw [bernoulli_rate_scale rate N _ (by omega)]
      rw [show term P=(fun N=>IncidenceAlgebra.mu ℂ P T *
          (rate*(rate/((N+1:ℕ):ℂ))^(P.val.parts.card-1))*α^n) from funext he,ite_eq_right h]
      have hh := ((hlim.pow (P.val.parts.card-1)).const_mul rate).const_mul (IncidenceAlgebra.mu ℂ P T)
      simpa [zero_pow (show P.val.parts.card-1≠0 by omega)] using hh.mul_const (α^n)
  have hsum := tendsto_finsetSum (univ : Finset (NCPartition (univ : Finset (Fin n))))
    (fun P _=>hterm P)
  have htarget : (∑ P : NCPartition (univ : Finset (Fin n)),if P=T then rate*α^n else 0)=rate*α^n := by simp
  rw [htarget] at hsum
  have he (N : ℕ) :
      ((N+1:ℕ):ℂ)*bernoulliCumulant (rate/((N+1:ℕ):ℂ)) α n=∑ P,term P N := by
    rw [bernoulliCumulant,mul_sum]
    apply sum_congr rfl
    intro P _
    unfold term
    ring
  simp_rw [he]
  exact hsum


section Limit
variable {A : ℕ→Type*} [∀ N,Ring (A N)] [∀ N,Algebra ℂ (A N)]

theorem freeBernoulli_cumulant_limit (φ : ∀ N,A N→ₗ[ℂ] ℂ) (hφ : ∀ N,φ N 1=1)
    (S : (N : ℕ)→Fin (N+1)→Subalgebra ℂ (A N))
    (hFree : ∀ N,FreelyIndependent (φ N) (S N))
    (a : (N : ℕ)→Fin (N+1)→A N) (ha : ∀ N i,a N i∈S N i)
    (rate α : ℂ)
    (hmom : ∀ᶠ N in atTop,∀ (i : Fin (N+1)) (k : ℕ),0<k→
      φ N (a N i^k)=(rate/((N+1:ℕ):ℂ))*α^k)
    (n : ℕ) (hn : 0<n) :
    Tendsto (fun N=>scalarCumulant (φ N) (∑ i : Fin (N+1),a N i) n)
      atTop (𝓝 (rate*α^n)) := by
  apply (bernoulliCumulant_scaled_limit rate α n hn).congr'
  filter_upwards [hmom] with N hN
  symm
  unfold scalarCumulant
  rw [freeCum_sum_family id Function.injective_id (φ N) (S N)
    ((freelyIndependent_iff_mixedCumulantsVanish (φ N) (hφ N) (S N)).mp (hFree N))
    n hn (fun _ i=>a N i) (fun _ i=>ha N i)]
  change (∑ i : Fin (N+1),scalarCumulant (φ N) (a N i) n)=_
  have he (i : Fin (N+1)) : scalarCumulant (φ N) (a N i) n=
      bernoulliCumulant (rate/((N+1:ℕ):ℂ)) α n :=
    scalarCumulant_bernoulli (φ N) _ _ _ (fun k hk=>hN i k hk) n
  simp_rw [he]
  simp [nsmul_eq_mul]

/-- The free Poisson limit theorem (Nica–Speicher Proposition 12.11):
for freely independent Bernoulli rows with rate/N and arbitrary real
jump size, all moments of their sums converge to the actual free
Poisson probability law. Each row may live in a different complex
noncommutative probability algebra. The Bernoulli moment assumption
need only hold eventually, so rates greater than one introduce no
restriction on the unavailable small rows. -/
theorem freePoisson_limit (φ : ∀ N,A N→ₗ[ℂ] ℂ) (hφ : ∀ N,φ N 1=1)
    (S : (N : ℕ)→Fin (N+1)→Subalgebra ℂ (A N))
    (hFree : ∀ N,FreelyIndependent (φ N) (S N))
    (a : (N : ℕ)→Fin (N+1)→A N) (ha : ∀ N i,a N i∈S N i)
    (rate α : ℝ) (hRate : 0≤rate)
    (hmom : ∀ᶠ N in atTop,∀ (i : Fin (N+1)) (k : ℕ),0<k→
      φ N (a N i^k)=((rate:ℂ)/((N+1:ℕ):ℂ))*(α:ℂ)^k)
    (n : ℕ) :
    Tendsto (fun N=>φ N ((∑ i : Fin (N+1),a N i)^n)) atTop
      (𝓝 (((∫ x : ℝ,x^n ∂freePoissonLaw rate α):ℝ):ℂ)) := by
  let x (N : ℕ) := ∑ i : Fin (N+1),a N i
  let ψ := freePoissonState rate α
  have hterm (P : NCPartition (univ : Finset (Fin n))) :
      Tendsto (fun N=>∏ B∈P.val.parts,scalarCumulant (φ N) (x N) B.card) atTop
        (𝓝 (∏ B∈P.val.parts,scalarCumulant ψ Polynomial.X B.card)) := by
    apply tendsto_finsetProd
    intro B hB
    have hb : 0<B.card := card_pos.mpr (P.val.nonempty_of_mem_parts hB)
    rw [freePoissonState_cumulant rate α hRate _ hb]
    exact freeBernoulli_cumulant_limit φ hφ S hFree a ha (rate:ℂ) (α:ℂ) hmom _ hb
  have hs := tendsto_finsetSum (univ : Finset (NCPartition (univ : Finset (Fin n))))
    (fun P _=>hterm P)
  have htarget : (∑ P : NCPartition (univ : Finset (Fin n)),
      ∏ B∈P.val.parts,scalarCumulant ψ Polynomial.X B.card)=
        (((∫ x : ℝ,x^n ∂freePoissonLaw rate α):ℝ):ℂ) := by
    have h := moments_as_cumulants (univ : Finset (Fin n)) ψ (freePoissonState_one rate α) Polynomial.X
    simp only [card_univ,Fintype.card_fin,freeCum_const_card] at h
    rw [h]
    exact polynomialLawState_X_pow _ _ n
  rw [htarget] at hs
  apply hs.congr'
  filter_upwards [] with N
  have h := moments_as_cumulants (univ : Finset (Fin n)) (φ N) (hφ N) (x N)
  simpa only [card_univ,Fintype.card_fin,freeCum_const_card] using h

end Limit

end TruthMines.Core.Probability.FreeProbability
