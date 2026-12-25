/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.NumberTheory.Automorphic.Global.RankinSelberg.WhittakerUnfolding
public import TruthMines.Core.NumberTheory.Automorphic.Global.RankinSelberg.SpectralMeasurability
public import TruthMines.Core.NumberTheory.Automorphic.Global.Whittaker.CuspidalModel
public import TruthMines.Core.NumberTheory.Automorphic.Global.Whittaker.StagePair

/-!
# Global Rankin--Selberg Whittaker unfolding in every positive rank

Jacquet--Shalika, *On Euler Products and the Classification of
Automorphic Representations I* (1981), §4.4--4.5, pp. 550--551, (4)--(5).
The already-established norm-one formulation of the mirabolic zeta
integral unfolds to the genuine maximal-unipotent quotient, with
the same normalization of Haar and idele class measure. Mixed
compact-column Parseval for the cuspidal first form and Bessel for
the other supply the finite absolute integral at every stage.
The final product integral is absolutely convergent for `3 < s.re`,
using the existing conservative initial mirabolic majorant. No
pointwise absolutely convergent global Fourier series, Euler product
factorization or analytic assertion at `s = 1` is postulated.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open Matrix Set NumberField _root_.MeasureTheory _root_.MeasureTheory.Measure Filter
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Automorphic.Whittaker
open TruthMines.Core.NumberTheory.Automorphic.GodementJacquet.AdelicPoisson
open TruthMines.Core.MeasureTheory.DiscreteQuotient
open TruthMines.Core.MeasureTheory.InverseCoset
open scoped Classical ENNReal Topology
namespace TruthMines.Core.NumberTheory.Automorphic.Global
variable {n r : ℕ} {K : Type*} [Field K] [NumberField K]
local notation "G" => normOneGL n K

/-- Left multiplication by the actual adelic mirabolic subgroup leaves
the last-row test unchanged. The argument only uses the commutative
adelic ring, not a spurious field structure on the adeles. -/
theorem rowScaleRight_lastMatrixRow_mirabolic (t : Idele K)
    (u g : AdelicGL (n+1) K) (hu : u∈mirabolicSubgroup (n+1) (Adele K)) :
    rowScaleRight t (u*g) (diagVec (Fin (n+1)) K (lastMatrixRow 1))=
      rowScaleRight t g (diagVec (Fin (n+1)) K (lastMatrixRow 1)) := by
  let e : Fin (n+1)→Adele K := diagVec (Fin (n+1)) K (lastMatrixRow 1)
  have he (i : Fin (n+1)) : e i=if i=Fin.last n then 1 else 0 := by
    by_cases hi : i=Fin.last n <;> simp [e,diagVec,lastMatrixRow,hi,eq_comm]
  have hrow : e ᵥ* u.val=e := by
    funext j
    have hj := (mem_mirabolicSubgroup_succ u).mp hu j
    simp only [Matrix.vecMul,dotProduct,he,ite_mul,one_mul,zero_mul]
    rw [Finset.sum_ite_eq' Finset.univ (Fin.last n) _]
    simpa [Matrix.one_apply,eq_comm] using hj
  change rowScaleRight t (u*g) e=rowScaleRight t g e
  funext j
  change Idele.toAdele t*(e ᵥ* (u.val*g.val)) j=Idele.toAdele t*(e ᵥ* g.val) j
  rw [←Matrix.vecMul_vecMul,hrow]

theorem rationalWhittakerNormOne_end_succ (n : ℕ) (K : Type*) [Field K] [NumberField K] :
    rationalWhittakerNormOne (K:=K) (le_refl (n+1))=rationalMirabolicNormOne n K := by
  unfold rationalWhittakerNormOne
  rw [rationalWhittakerStage_end]
  ext g
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨⟨x,hx⟩,rfl⟩
  · rintro ⟨x,rfl⟩
    exact ⟨x.val,x.property,rfl⟩

local notation "A" => normOneGL (n+1) K

private theorem isFundamentalDomain_mirabolicStage (μ : Measure A) [μ.IsHaarMeasure] :
    IsFundamentalDomain (rationalWhittakerNormOne (K:=K) (le_refl (n+1)))
      (mirabolicDomain n K) μ := by
  rw [rationalWhittakerNormOne_end_succ]
  exact isFundamentalDomain_mirabolicDomain μ

private theorem lintegral_terminal_diagonal
    (μ : Measure A) [μ.IsHaarMeasure]
    {φ : AdelicGL (n+1) K→ℂ} (hφ : IsLeftRationalGLInvariant φ)
    {w : A→ℂ}
    (hw : ∀ u : A,u.val∈mirabolicSubgroup (n+1) (Adele K)→∀ g,w (u*g)=w g) :
    (∫⁻ g in exactDomain (rationalWhittakerNormOne (K:=K) (le_refl (n+1))),
        whittakerPairStageDiagonal (n+1) φ w g ∂μ) =
      ∫⁻ g in mirabolicDomain n K,‖(φ g.val*starRingEnd ℂ (φ g.val))*w g‖ₑ ∂μ := by
  let J : Subgroup A := rationalWhittakerNormOne (K:=K) (le_refl (n+1))
  have hInv (j : J) (g : A) :
      whittakerPairStageDiagonal (n+1) φ w (j.val*g)=
        whittakerPairStageDiagonal (n+1) φ w g := by
    simp only [←whittakerPairStage_diag_enorm]
    exact congrArg enorm (whittakerPairStage_rational_invariant (le_refl (n+1)) hφ hφ hw j g)
  have hd := isFundamentalDomain_exactDomain J μ
  have hd' := isFundamentalDomain_mirabolicStage μ
  change (∫⁻ g in exactDomain J,whittakerPairStageDiagonal (n+1) φ w g ∂μ)=_
  rw [hd.setLIntegral_eq hd' _ hInv]
  apply lintegral_congr
  intro g
  simp only [←whittakerPairStage_diag_enorm,whittakerPairStage,columnWhittakerPeriod_end]

private theorem integral_terminal_pair
    (μ : Measure A) [μ.IsHaarMeasure]
    {φ ψ : AdelicGL (n+1) K→ℂ}
    (hφ : IsLeftRationalGLInvariant φ) (hψ : IsLeftRationalGLInvariant ψ)
    {w : A→ℂ}
    (hw : ∀ u : A,u.val∈mirabolicSubgroup (n+1) (Adele K)→∀ g,w (u*g)=w g) :
    (∫ g in exactDomain (rationalWhittakerNormOne (K:=K) (le_refl (n+1))),
        whittakerPairStage (n+1) φ ψ w g ∂μ) =
      ∫ g in mirabolicDomain n K,(φ g.val*starRingEnd ℂ (ψ g.val))*w g ∂μ := by
  let J : Subgroup A := rationalWhittakerNormOne (K:=K) (le_refl (n+1))
  have hInv (j : J) (g : A) :
      whittakerPairStage (n+1) φ ψ w (j.val*g)=whittakerPairStage (n+1) φ ψ w g :=
    whittakerPairStage_rational_invariant (le_refl (n+1)) hφ hψ hw j g
  have hd := isFundamentalDomain_exactDomain J μ
  have hd' := isFundamentalDomain_mirabolicStage μ
  change (∫ g in exactDomain J,whittakerPairStage (n+1) φ ψ w g ∂μ)=_
  rw [hd.setIntegral_eq hd' hInv]
  simp only [whittakerPairStage,columnWhittakerPeriod_end]

private theorem integral_mirabolic_eq_whittakerQuotient
    (μ : Measure A) [μ.IsHaarMeasure]
    {φ ψ : AdelicGL (n+1) K→ℂ}
    (hφ : IsCuspidalAutomorphicFunction φ)
    (hψc : Continuous ψ) (hψ : IsLeftRationalGLInvariant ψ)
    {w : A→ℂ} (hwc : Continuous w)
    (hw : ∀ u : A,u.val∈mirabolicSubgroup (n+1) (Adele K)→∀ g,w (u*g)=w g)
    (h₁ : IntegrableOn (fun g : A=>(φ g.val*starRingEnd ℂ (φ g.val))*w g)
      (mirabolicDomain n K) μ)
    (h₂ : IntegrableOn (fun g : A=>(ψ g.val*starRingEnd ℂ (ψ g.val))*w g)
      (mirabolicDomain n K) μ) :
    (∫ g in mirabolicDomain n K,(φ g.val*starRingEnd ℂ (ψ g.val))*w g ∂μ)=
      ∫ q : A⧸adelicUnipotentNormOne (n+1) K,
        (globalWhittakerCoeff φ q.out⁻¹.val*
          starRingEnd ℂ (globalWhittakerCoeff ψ q.out⁻¹.val))*w q.out⁻¹
      ∂unipotentQuotientMeasure μ := by
  have hFin₁ : (∫⁻ g in exactDomain (rationalWhittakerNormOne (K:=K) (le_refl (n+1))),
      whittakerPairStageDiagonal (n+1) φ w g ∂μ)<⊤ := by
    rw [lintegral_terminal_diagonal μ hφ.left_invariant hw]
    exact hasFiniteIntegral_iff_enorm.mp h₁.hasFiniteIntegral
  have hFin₂ : (∫⁻ g in exactDomain (rationalWhittakerNormOne (K:=K) (le_refl (n+1))),
      whittakerPairStageDiagonal (n+1) ψ w g ∂μ)<⊤ := by
    rw [lintegral_terminal_diagonal μ hψ hw]
    exact hasFiniteIntegral_iff_enorm.mp h₂.hasFiniteIntegral
  calc
    _ = ∫ g in exactDomain (rationalWhittakerNormOne (K:=K) (le_refl (n+1))),
          whittakerPairStage (n+1) φ ψ w g ∂μ :=
      (integral_terminal_pair μ hφ.left_invariant hψ hw).symm
    _ = ∫ g in exactDomain (rationalWhittakerNormOne (K:=K) (by omega : 1≤n+1)),
          whittakerPairStage 1 φ ψ w g ∂μ :=
      (whittakerPairStage_induction (le_refl (n+1)) μ hφ hψc hψ hwc hw hFin₁ hFin₂).symm
    _ = _ := whittakerPairStage_one_to_adelicQuotient (by omega : 1≤n+1) μ
      hφ.continuous hφ.left_invariant hψc hψ hwc hw

set_option maxHeartbeats 500000 in
/-- Full all-rank global Rankin--Selberg Whittaker unfolding of the
genuine pairing with the first form cuspidal, with its native norm-one quotient Haar
normalization. Jacquet--Shalika I, §4.4--4.5. Every positive rank and
every number field, exact idele class measure and actual unipotent
Haar. The conservative Re(s)>3 range is inherited from the already
proved absolute mirabolic convergence estimate. -/
theorem globalRankinSelberg_whittaker_unfolding
    {Φ : (Fin (n+1)→Adele K)→ℂ} (hΦ : Φ∈SchwartzBruhat (Fin (n+1)) K)
    {μ : Measure A} [μ.IsHaarMeasure]
    (ω : CFT.Hecke K) (φ₁ φ₂ : GlobalRapidInput μ)
    (hφ₁ : IsCuspidalAutomorphicFunction φ₁.toFun)
    (hφ₂c : Continuous φ₂.toFun)
    {s : ℂ} (hs : 3<s.re) :
    globalRankinSelberg Φ ω φ₁ φ₂ s =
      ∫ t,(∫ q : A ⧸ adelicUnipotentNormOne (n+1) K,
        (globalWhittakerCoeff φ₁.toFun q.out⁻¹.val*
          starRingEnd ℂ (globalWhittakerCoeff φ₂.toFun q.out⁻¹.val))*
          Φ (rowScaleRight t q.out⁻¹.val (diagVec (Fin (n+1)) K (lastMatrixRow 1)))
        ∂unipotentQuotientMeasure μ)*
        ((ω t:ℂ)*(Idele.moduleCharacter t:ℂ)^(((n+1:ℕ):ℂ)*s)) ∂Idele.classSlice K := by
  have h1 := mirabolicDomain_integrable_ae hΦ ω φ₁ φ₁ hs
  have h2 := mirabolicDomain_integrable_ae hΦ ω φ₂ φ₂ hs
  refine (globalRankinSelberg_mirabolic_unfolding (n:=n) hΦ ω φ₁ φ₂ hs).trans ?_
  apply integral_congr_ae
  filter_upwards [h1,h2] with t ht₁ ht₂
  apply congrArg (fun z : ℂ => z * ((ω t:ℂ)*(Idele.moduleCharacter t:ℂ)^(((n+1:ℕ):ℂ)*s)))
  let e₀ : Fin (n+1) → Adele K := diagVec (Fin (n+1)) K (lastMatrixRow 1)
  let w (g : A) : ℂ:=Φ (rowScaleRight t g.val e₀)
  have hΦc : Continuous Φ := (schwartzBruhat_summation hΦ).1
  have hinc : Continuous (fun g : A=>(g,t)) := Continuous.prodMk_left t
  have hrowProd : Continuous (fun p : A×Idele K=>rowScaleRight p.2 p.1.val e₀) :=
    continuous_rowScaleRight_normOne_prod (K:=K) (n:=n+1) e₀
  have hrow : Continuous (fun g : A=>rowScaleRight t g.val e₀) := by
    change Continuous ((fun p : A×Idele K=>rowScaleRight p.2 p.1.val e₀) ∘
      (fun g : A=>(g,t)))
    exact Continuous.comp (f:=fun g : A=>(g,t))
      (g:=fun p : A×Idele K=>rowScaleRight p.2 p.1.val e₀) hrowProd hinc
  have hwc : Continuous w := hΦc.comp hrow
  have hw (u : A) (hu : u.val∈mirabolicSubgroup (n+1) (Adele K)) (g : A) :
      w (u*g)=w g := by
    dsimp only [w,e₀]
    rw [show (u*g).val=u.val*g.val from rfl,rowScaleRight_lastMatrixRow_mirabolic _ _ _ hu]
  exact integral_mirabolic_eq_whittakerQuotient (n:=n) μ hφ₁ hφ₂c φ₂.automorphic_left (w:=w) hwc hw ht₁ ht₂

/-- The positive diagonal bound also propagates for any continuous
rationally left-invariant function, not only genuine cusp forms. -/
theorem whittakerPairStageDiagonal_induction_le
    (h : r+1≤n) (μ : Measure G) [μ.IsHaarMeasure]
    {φ : AdelicGL n K→ℂ} (hφc : Continuous φ) (hφ : IsLeftRationalGLInvariant φ)
    {w : G→ℂ} (hwc : Continuous w)
    (hw : ∀ u : G,u.val∈mirabolicSubgroup n (Adele K)→∀ g,w (u*g)=w g) :
    (∫⁻ g in exactDomain (rationalWhittakerNormOne (K:=K) (by omega : 1≤n)),
        whittakerPairStageDiagonal 1 φ w g ∂μ)≤
      ∫⁻ g in exactDomain (rationalWhittakerNormOne (K:=K) h),
        whittakerPairStageDiagonal (r+1) φ w g ∂μ := by
  induction r with
  | zero => exact le_rfl
  | succ m ih =>
    have hm : m+1<n := by omega
    exact (ih (Nat.le_of_lt hm)).trans
      (whittakerPairStageDiagonal_step_le hm μ hφc hφ hwc hw)

private theorem whittakerPairStageDiagonal_induction_le_end
    (hn : 1≤n) (μ : Measure G) [μ.IsHaarMeasure]
    {φ : AdelicGL n K→ℂ} (hφc : Continuous φ) (hφ : IsLeftRationalGLInvariant φ)
    {w : G→ℂ} (hwc : Continuous w)
    (hw : ∀ u : G,u.val∈mirabolicSubgroup n (Adele K)→∀ g,w (u*g)=w g) :
    (∫⁻ g in exactDomain (rationalWhittakerNormOne (K:=K) hn),
      whittakerPairStageDiagonal 1 φ w g ∂μ)≤
    ∫⁻ g in exactDomain (rationalWhittakerNormOne (K:=K) (le_refl n)),
      whittakerPairStageDiagonal n φ w g ∂μ := by
  cases n with
  | zero => omega
  | succ m =>
    exact whittakerPairStageDiagonal_induction_le (r:=m) (le_refl (m+1)) μ hφc hφ hwc hw

/-- Exact transport of the absolute first-stage pair to the genuine
maximal-unipotent quotient. -/
theorem lintegral_whittakerQuotient_pair_eq_stageOne
    (hn : 1≤n) (μ : Measure G) [μ.IsHaarMeasure]
    {φ ψ : AdelicGL n K→ℂ}
    (hφc : Continuous φ) (hφ : IsLeftRationalGLInvariant φ)
    (hψc : Continuous ψ) (hψ : IsLeftRationalGLInvariant ψ)
    {w : G→ℂ} (hwc : Continuous w)
    (hw : ∀ u : G,u.val∈mirabolicSubgroup n (Adele K)→∀ g,w (u*g)=w g) :
    (∫⁻ q : G ⧸ adelicUnipotentNormOne n K,
      ‖(globalWhittakerCoeff φ q.out⁻¹.val*
        starRingEnd ℂ (globalWhittakerCoeff ψ q.out⁻¹.val))*w q.out⁻¹‖ₑ
        ∂unipotentQuotientMeasure μ)=
      ∫⁻ g in exactDomain (rationalWhittakerNormOne (K:=K) hn),
        ‖whittakerPairStage 1 φ ψ w g‖ₑ ∂μ := by
  let H:=adelicUnipotentNormOne n K
  let D:=exactDomain (rationalWhittakerNormOne (K:=K) hn)
  let F:=whittakerPairStage 1 φ ψ w
  have hF : Measurable F := (continuous_whittakerPairStage 1 hφc hψc hwc).measurable
  have hInv (u : H) (g : G) : F (u.val*g)=F g :=
    whittakerPairStage_one_radical_invariant hφ hψ hw u g
  let f:=descend H F hInv
  have hf : Measurable f := measurable_descend H hF hInv
  have hEq (q : G ⧸ H) : f q =
      (globalWhittakerCoeff φ q.out⁻¹.val*
        starRingEnd ℂ (globalWhittakerCoeff ψ q.out⁻¹.val))*w q.out⁻¹ := by
    rw [←inverseCoset_out_inv H q]
    rw [show f (inverseCoset H q.out⁻¹)=F q.out⁻¹ from descend_inverseCoset _ _ _ _]
    unfold F whittakerPairStage
    rw [columnWhittakerPeriod_one,columnWhittakerPeriod_one,inverseCoset_out_inv]
  calc
    _ = ∫⁻ q,‖f q‖ₑ ∂unipotentQuotientMeasure μ := by simp_rw [hEq]
    _ = ∫⁻ g in D,‖F g‖ₑ ∂μ := by
      rw [←map_whittakerStageOne_quotient hn μ,
        lintegral_map hf.enorm (measurable_inverseCoset H)]
      simp only [f,descend_inverseCoset]
      rfl

/-- The actual norm-one Whittaker integral has diagonal absolute bounds
from the mirabolic domain without assuming any convergence. -/
theorem lintegral_whittakerQuotient_pair_le_diagonals
    (hn : 1≤n) (μ : Measure G) [μ.IsHaarMeasure]
    {φ ψ : AdelicGL n K→ℂ}
    (hφc : Continuous φ) (hφ : IsLeftRationalGLInvariant φ)
    (hψc : Continuous ψ) (hψ : IsLeftRationalGLInvariant ψ)
    {w : G→ℂ} (hwc : Continuous w)
    (hw : ∀ u : G,u.val∈mirabolicSubgroup n (Adele K)→∀ g,w (u*g)=w g) :
    (∫⁻ q : G ⧸ adelicUnipotentNormOne n K,
      ‖(globalWhittakerCoeff φ q.out⁻¹.val*
        starRingEnd ℂ (globalWhittakerCoeff ψ q.out⁻¹.val))*w q.out⁻¹‖ₑ
        ∂unipotentQuotientMeasure μ)≤
      (∫⁻ g in exactDomain (rationalWhittakerNormOne (K:=K) (le_refl n)),
        whittakerPairStageDiagonal n φ w g ∂μ)+
      (∫⁻ g in exactDomain (rationalWhittakerNormOne (K:=K) (le_refl n)),
        whittakerPairStageDiagonal n ψ w g ∂μ) := by
  let D:=exactDomain (rationalWhittakerNormOne (K:=K) hn)
  have h₁ := whittakerPairStageDiagonal_induction_le_end hn μ hφc hφ hwc hw
  have h₂ := whittakerPairStageDiagonal_induction_le_end hn μ hψc hψ hwc hw
  rw [lintegral_whittakerQuotient_pair_eq_stageOne hn μ hφc hφ hψc hψ hwc hw]
  calc
    _ ≤ (∫⁻ g in D,whittakerPairStageDiagonal 1 φ w g ∂μ)+
        (∫⁻ g in D,whittakerPairStageDiagonal 1 ψ w g ∂μ) := by
      calc
        _ ≤ ∫⁻ g in D,whittakerPairStageDiagonal 1 φ w g+
            whittakerPairStageDiagonal 1 ψ w g ∂μ :=
          lintegral_mono (whittakerPairStage_enorm_le_diagonal 1 φ ψ w)
        _ = _ := lintegral_add_left
          (continuous_whittakerPairStageDiagonalReal 1 hφc hwc).measurable.ennreal_ofReal _
    _ ≤ _ := add_le_add h₁ h₂

/-- The positive diagonal has exact mass, not just an upper bound,
when the form is cuspidal. This is all-rank compact-column Parseval
with the original mirabolic and maximal-unipotent Haar normalizations. -/
theorem lintegral_whittakerQuotient_diagonal_eq
    (μ : Measure A) [μ.IsHaarMeasure]
    {φ : AdelicGL (n+1) K→ℂ} (hφ : IsCuspidalAutomorphicFunction φ)
    {w : A→ℂ} (hwc : Continuous w)
    (hw : ∀ u : A,u.val∈mirabolicSubgroup (n+1) (Adele K)→∀ g,w (u*g)=w g) :
    (∫⁻ q : A ⧸ adelicUnipotentNormOne (n+1) K,
      ‖(globalWhittakerCoeff φ q.out⁻¹.val*
        starRingEnd ℂ (globalWhittakerCoeff φ q.out⁻¹.val))*w q.out⁻¹‖ₑ
        ∂unipotentQuotientMeasure μ)=
    ∫⁻ g in mirabolicDomain n K,‖(φ g.val*starRingEnd ℂ (φ g.val))*w g‖ₑ ∂μ := by
  rw [lintegral_whittakerQuotient_pair_eq_stageOne (by omega : 1≤n+1) μ
    hφ.continuous hφ.left_invariant hφ.continuous hφ.left_invariant hwc hw]
  simp only [whittakerPairStage_diag_enorm]
  rw [whittakerPairStageDiagonal_induction (le_refl (n+1)) μ hφ hwc hw,
    lintegral_terminal_diagonal μ hφ.left_invariant hw]

set_option maxHeartbeats 500000 in
/-- Joint continuity of the genuine unipotent quotient pair,
for a continuous family of mirabolic-invariant weights. -/
theorem continuous_whittakerQuotient_pair {X : Type*} [TopologicalSpace X]
    {φ ψ : AdelicGL n K→ℂ}
    (hφc : Continuous φ) (hφ : IsLeftRationalGLInvariant φ)
    (hψc : Continuous ψ) (hψ : IsLeftRationalGLInvariant ψ)
    (w : X→G→ℂ) (hwC : Continuous (fun p : G×X=>w p.2 p.1))
    (hw : ∀ (x : X) (u : G),u.val∈mirabolicSubgroup n (Adele K)→∀ g,w x (u*g)=w x g) :
    Continuous (fun p : (G⧸adelicUnipotentNormOne n K)×X=>
      (globalWhittakerCoeff φ p.1.out⁻¹.val*
        starRingEnd ℂ (globalWhittakerCoeff ψ p.1.out⁻¹.val))*w p.2 p.1.out⁻¹) := by
  let H : Subgroup G:=adelicUnipotentNormOne n K
  let P (g : G) (t : X) : ℂ:=whittakerPairStage 1 φ ψ (w t) g
  let F (q : G⧸H) (t : X) : ℂ:=
    (globalWhittakerCoeff φ q.out⁻¹.val*
      starRingEnd ℂ (globalWhittakerCoeff ψ q.out⁻¹.val))*w t q.out⁻¹
  have hP : Continuous (fun p : G×X=>P p.1 p.2) := by
    unfold P whittakerPairStage
    exact ((((continuous_columnWhittakerPeriod 1 hφc).comp continuous_subtype_val).comp
      continuous_fst).mul (continuous_star.comp
      (((continuous_columnWhittakerPeriod 1 hψc).comp continuous_subtype_val).comp
      continuous_fst))).mul hwC
  have hInv (u : H) (g : G) (t : X) : P (u.val*g) t=P g t :=
    whittakerPairStage_one_radical_invariant hφ hψ (hw t) u g
  have hRep (g : G) (t : X) : F (inverseCoset H g) t=P g t := by
    let q:=inverseCoset H g
    obtain ⟨u,hu⟩ := (inverseCoset_eq_iff H g q.out⁻¹).mp
      (by simp [q])
    change F q t=P g t
    unfold F
    rw [←columnWhittakerPeriod_one,←columnWhittakerPeriod_one]
    change P q.out⁻¹ t=P g t
    rw [hu,hInv]
  change Continuous (fun p : (G⧸H)×X=>F p.1 p.2)
  have hc : IsOpenQuotientMap (inverseCoset H : G→G⧸H) :=
    ⟨inverseCoset_surj H,continuous_inverseCoset H,isOpenMap_inverseCoset H⟩
  apply (hc.prodMap (IsOpenQuotientMap.id (X:=X))).isQuotientMap.continuous_iff.mpr
  change Continuous (fun p : G×X=>F (inverseCoset H p.1) p.2)
  simp only [hRep]
  exact hP

/-- The actual last-row test weighted by the unipotent Whittaker pair and
idele zeta character. This is a function on the native quotient model,
not on an independently postulated section measure. -/
def globalRankinSelbergWhittakerIntegrand
    (Φ : (Fin (n+1)→Adele K)→ℂ) (ω : CFT.Hecke K)
    (φ₁ φ₂ : AdelicGL (n+1) K→ℂ) (s : ℂ)
    (p : (normOneGL (n+1) K ⧸ adelicUnipotentNormOne (n+1) K) × Idele K) : ℂ :=
    ((globalWhittakerCoeff φ₁ p.1.out⁻¹.val*
        starRingEnd ℂ (globalWhittakerCoeff φ₂ p.1.out⁻¹.val))*
        Φ (rowScaleRight p.2 p.1.out⁻¹.val (diagVec (Fin (n+1)) K (lastMatrixRow 1))))*
        ((ω p.2:ℂ)*(Idele.moduleCharacter p.2:ℂ)^(((n+1:ℕ):ℂ)*s))

set_option maxHeartbeats 500000 in
/-- Absolute convergence of the true, fully unfolded global
Rankin--Selberg integral on the product of the actual continuous
unipotent quotient and idele class measure. -/
theorem integrable_globalRankinSelberg_whittaker
    {Φ : (Fin (n+1)→Adele K)→ℂ} (hΦ : Φ∈SchwartzBruhat (Fin (n+1)) K)
    {μ : Measure (normOneGL (n+1) K)} [μ.IsHaarMeasure]
    (ω : CFT.Hecke K) (φ₁ φ₂ : GlobalRapidInput μ)
    (hφ₁c : Continuous φ₁.toFun) (hφ₂c : Continuous φ₂.toFun)
    {s : ℂ} (hs : 3<s.re) :
    Integrable (globalRankinSelbergWhittakerIntegrand Φ ω φ₁.toFun φ₂.toFun s)
      ((unipotentQuotientMeasure μ).prod (Idele.classSlice K)) := by
  let H : Subgroup A:=adelicUnipotentNormOne (n+1) K
  let ν : Measure (A⧸H):=unipotentQuotientMeasure μ
  let σ : Measure (Idele K):=Idele.classSlice K
  let e₀ : Fin (n+1)→Adele K:=diagVec (Fin (n+1)) K (lastMatrixRow 1)
  let tw (t : Idele K) : ℂ := (ω t:ℂ)*(Idele.moduleCharacter t:ℂ)^(((n+1:ℕ):ℂ)*s)
  let w (t : Idele K) (g : A) : ℂ:=Φ (rowScaleRight t g.val e₀)*tw t
  let F (q : A⧸H) (t : Idele K) : ℂ:=
    (globalWhittakerCoeff φ₁.toFun q.out⁻¹.val*
      starRingEnd ℂ (globalWhittakerCoeff φ₂.toFun q.out⁻¹.val))*w t q.out⁻¹
  have hH : IsClosed (H : Set A) := isClosed_radicalNormOne_range (Pattern.full (n+1))
  let : IsClosed (H : Set A) := hH
  let : PolishSpace A := polish_of_lcsc_group A
  let : BorelSpace (A⧸H) := CosetSpace.borelSpace
  have hΦc : Continuous Φ := (schwartzBruhat_summation hΦ).1
  have htw : Continuous tw := ω.continuous_zetaTwist (((n+1:ℕ):ℂ)*s)
  have hwC : Continuous (fun p : A×Idele K=>w p.2 p.1) :=
    (hΦc.comp (continuous_rowScaleRight_normOne_prod e₀)).mul
        (htw.comp continuous_snd)
  have hwc (t : Idele K) : Continuous (w t) := by
    have hinc : Continuous (fun g : A=>(g,t)) := Continuous.prodMk_left t
    change Continuous ((fun p : A×Idele K=>w p.2 p.1) ∘ (fun g : A=>(g,t)))
    exact Continuous.comp (f:=fun g : A=>(g,t))
      (g:=fun p : A×Idele K=>w p.2 p.1) hwC hinc
  have hw (t : Idele K) (u : A) (hu : u.val∈mirabolicSubgroup (n+1) (Adele K))
      (g : A) : w t (u*g)=w t g := by
    dsimp only [w,e₀]
    rw [show (u*g).val=u.val*g.val from rfl,rowScaleRight_lastMatrixRow_mirabolic _ _ _ hu]
  have hFc : Continuous (fun p : (A⧸H)×Idele K=>F p.1 p.2) :=
    continuous_whittakerQuotient_pair hφ₁c φ₁.automorphic_left hφ₂c
      φ₂.automorphic_left w hwC hw
  let B (φ : GlobalRapidInput μ) (t : Idele K) : ℝ≥0∞:=
    ∫⁻ g in mirabolicDomain n K,
      ‖((φ.toFun g.val*starRingEnd ℂ (φ.toFun g.val))*w t g)‖ₑ ∂μ
  have hBm (φ : GlobalRapidInput μ) : Measurable (B φ) := by
    have hP : Continuous (fun p : A×Idele K=>
        (φ.toFun p.1.val*starRingEnd ℂ (φ.toFun p.1.val))*w p.2 p.1) :=
      ((φ.continuous_on_norm_one.comp continuous_fst).mul
        (continuous_star.comp (φ.continuous_on_norm_one.comp continuous_fst))).mul hwC
    exact hP.measurable.enorm.lintegral_prod_left'
  have hBound (t : Idele K) :
      (∫⁻ q,‖F q t‖ₑ ∂ν)≤B φ₁ t+B φ₂ t := by
    have h := lintegral_whittakerQuotient_pair_le_diagonals
      (by omega : 1≤n+1) μ hφ₁c φ₁.automorphic_left hφ₂c φ₂.automorphic_left
      (hwc t) (hw t)
    rw [lintegral_terminal_diagonal μ φ₁.automorphic_left (hw t),
      lintegral_terminal_diagonal μ φ₂.automorphic_left (hw t)] at h
    exact h
  have hfin : (∫⁻ p,‖F p.1 p.2‖ₑ ∂ν.prod σ)<⊤ := by
    have hFm : Measurable (fun p : (A⧸H)×Idele K=>‖F p.1 p.2‖ₑ) :=
      hFc.measurable.enorm
    rw [lintegral_prod_symm _ hFm.aemeasurable]
    calc
      _ ≤ ∫⁻ t,B φ₁ t+B φ₂ t ∂σ := lintegral_mono hBound
      _ = (∫⁻ t,B φ₁ t ∂σ)+(∫⁻ t,B φ₂ t ∂σ) :=
        lintegral_add_left (hBm φ₁) _
      _ < ⊤ := by
        apply ENNReal.add_lt_top.mpr
        exact ⟨by simpa only [B,w,tw,e₀,←mul_assoc] using
          lintegral_mirabolicDomain_weighted_lt_top hΦ ω φ₁ φ₁ hs,
          by simpa only [B,w,tw,e₀,←mul_assoc] using
          lintegral_mirabolicDomain_weighted_lt_top hΦ ω φ₂ φ₂ hs⟩
  have hI : Integrable (fun p : (A⧸H)×Idele K=>F p.1 p.2) (ν.prod σ) :=
    ⟨hFc.aestronglyMeasurable,hasFiniteIntegral_iff_enorm.mpr hfin⟩
  have he : globalRankinSelbergWhittakerIntegrand Φ ω φ₁.toFun φ₂.toFun s =
      (fun p : (A⧸H)×Idele K=>F p.1 p.2) := by
    funext p
    unfold globalRankinSelbergWhittakerIntegrand
    dsimp only [F,w,tw,e₀]
    rw [mul_assoc]
  rw [he]
  exact hI

/-- The full zeta integral as one absolutely convergent Bochner integral
on the product of the actual continuous unipotent quotient and idelic
class slice (rather than only an iterated equality). -/
theorem globalRankinSelberg_whittaker_product_integral
    {Φ : (Fin (n+1)→Adele K)→ℂ} (hΦ : Φ∈SchwartzBruhat (Fin (n+1)) K)
    {μ : Measure A} [μ.IsHaarMeasure]
    (ω : CFT.Hecke K) (φ₁ φ₂ : GlobalRapidInput μ)
    (hφ₁ : IsCuspidalAutomorphicFunction φ₁.toFun) (hφ₂c : Continuous φ₂.toFun)
    {s : ℂ} (hs : 3<s.re) :
    globalRankinSelberg Φ ω φ₁ φ₂ s =
      ∫ p,globalRankinSelbergWhittakerIntegrand Φ ω φ₁.toFun φ₂.toFun s p
        ∂(unipotentQuotientMeasure μ).prod (Idele.classSlice K) := by
  have hI := integrable_globalRankinSelberg_whittaker hΦ ω φ₁ φ₂ hφ₁.continuous hφ₂c hs
  refine (globalRankinSelberg_whittaker_unfolding hΦ ω φ₁ φ₂ hφ₁ hφ₂c hs).trans ?_
  rw [integral_prod_symm _ hI]
  apply integral_congr_ae
  filter_upwards [] with t
  simp only [globalRankinSelbergWhittakerIntegrand,integral_mul_const]




end TruthMines.Core.NumberTheory.Automorphic.Global
end
