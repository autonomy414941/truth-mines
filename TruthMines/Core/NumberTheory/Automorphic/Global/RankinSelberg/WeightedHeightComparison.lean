/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Global.RankinSelberg.WeightedQuotientHeight
import Mathlib.Topology.Order.Monotone

/-! # Polynomially equivalent quotient heights and right translation -/

@[expose] public noncomputable section
set_option autoImplicit false
open Matrix NumberField Set Filter Topology
open TruthMines.Core.NumberTheory.Arith
open scoped Classical RestrictedProduct
namespace TruthMines.Core.NumberTheory.Automorphic.Global

variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

section Local

variable {F : Type*} [NormedField F]
private def rawEntryProduct (A : Matrix (Fin (n+1)) (Fin (n+1)) F) : ℝ :=
  ∏ i : Fin (n+1),∏ j : Fin (n+1),max 1 ‖A i j‖

private theorem one_le_rawEntryProduct (A : Matrix (Fin (n+1)) (Fin (n+1)) F) :
    1≤rawEntryProduct A := Finset.one_le_prod₀ fun i _=>Finset.one_le_prod₀ fun j _=>le_max_left ..

private theorem one_component_le_prod {ι : Type*} (s : Finset ι) (f : ι→ℝ)
    (h : ∀ i∈s,1≤f i) {i : ι} (hi : i∈s) :
    f i≤∏ j∈s,f j := by
  rw [←Finset.mul_prod_erase s f hi]
  exact le_mul_of_one_le_right (zero_le_one.trans (h _ hi))
    (Finset.one_le_prod₀ fun j hj=>h _ (Finset.mem_of_mem_erase hj))

private theorem norm_entry_le_rawEntryProduct (A : Matrix (Fin (n+1)) (Fin (n+1)) F)
    (i j : Fin (n+1)) : ‖A i j‖≤rawEntryProduct A := by
  calc
    _ ≤ max 1 ‖A i j‖ := le_max_right ..
    _ ≤ ∏ j : Fin (n+1),max 1 ‖A i j‖ :=
      one_component_le_prod Finset.univ (fun k : Fin (n+1)=>max 1 ‖A i k‖) (fun _ _=>le_max_left ..) (Finset.mem_univ j)
    _ ≤ _ := one_component_le_prod Finset.univ
      (fun k : Fin (n+1)=>∏ j : Fin (n+1),max 1 ‖A k j‖)
      (fun _ _=>Finset.one_le_prod₀ fun _ _=>le_max_left ..) (Finset.mem_univ i)

private theorem unitEntryMaxNorm_le_rawEntryProduct (g : GeneralLinearGroup (Fin (n+1)) F) :
    unitEntryMaxNorm g≤rawEntryProduct g.val*rawEntryProduct g⁻¹.val := by
  have h := one_le_rawEntryProduct g.val
  have hi := one_le_rawEntryProduct g⁻¹.val
  apply unitEntryMaxNorm_le _ (one_le_mul_of_one_le_of_one_le h hi)
  · intro i j
    exact (norm_entry_le_rawEntryProduct g.val i j).trans
      (le_mul_of_one_le_right (zero_le_one.trans h) hi)
  · intro i j
    exact (norm_entry_le_rawEntryProduct g⁻¹.val i j).trans
      (le_mul_of_one_le_left (zero_le_one.trans hi) h)

end Local

private def localEntryProduct (v : Place K)
    (A : Matrix (Fin (n+1)) (Fin (n+1)) v.Completion) : ℝ :=
  ∏ i : Fin (n+1),∏ j : Fin (n+1),max 1 (v.moduleCharacter (A i j))

private theorem one_le_localEntryProduct (v : Place K)
    (A : Matrix (Fin (n+1)) (Fin (n+1)) v.Completion) :
    1≤localEntryProduct v A := Finset.one_le_prod₀ fun i _=>Finset.one_le_prod₀ fun j _=>le_max_left ..

private theorem rawEntryProduct_pow_eq (v : Place K)
    (A : Matrix (Fin (n+1)) (Fin (n+1)) v.Completion) :
    rawEntryProduct A ^ v.deg=localEntryProduct v A := by
  unfold rawEntryProduct localEntryProduct
  simp_rw [←Finset.prod_pow]
  apply Finset.prod_congr rfl
  intro i _
  apply Finset.prod_congr rfl
  intro j _
  rw [Place.moduleCharacter_def]
  by_cases h : ‖A i j‖≤1
  · rw [max_eq_left h,one_pow,max_eq_left (pow_le_one₀ (norm_nonneg _) h)]
  · have h' : 1≤‖A i j‖ := le_of_lt (lt_of_not_ge h)
    rw [max_eq_right h',max_eq_right (one_le_pow₀ h')]

private theorem localMultiplicativeGLHeight_le_entryProduct (v : Place K) (g : PlaceGL (n+1) v) :
    localMultiplicativeGLHeight v g ≤ (matrixHeightPlaceScale n v)^v.deg *
      localEntryProduct v g.val * localEntryProduct v g⁻¹.val := by
  unfold localMultiplicativeGLHeight
  calc
    _ = matrixHeightPlaceScale n v ^ v.deg * unitEntryMaxNorm g ^ v.deg := mul_pow _ _ _
    _ ≤ matrixHeightPlaceScale n v ^ v.deg *
        (rawEntryProduct g.val*rawEntryProduct g⁻¹.val)^v.deg :=
      mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (zero_le_one.trans (one_le_unitEntryMaxNorm g))
          (unitEntryMaxNorm_le_rawEntryProduct g) _) (pow_nonneg
            (zero_le_one.trans (one_le_matrixHeightPlaceScale n v)) _)
    _ = _ := by rw [mul_pow,rawEntryProduct_pow_eq,rawEntryProduct_pow_eq,mul_assoc]

theorem local_entryHeight_le_multiplicative (v : Place K) (g : PlaceGL (n+1) v)
    (i j : Fin (n+1)) :
    max 1 (v.moduleCharacter (g.val i j))≤localMultiplicativeGLHeight v g := by
  apply max_le (one_le_localMultiplicativeGLHeight v g)
  rw [Place.moduleCharacter_def,localMultiplicativeGLHeight]
  exact pow_le_pow_left₀ (norm_nonneg _)
    ((norm_entry_le_unitEntryMaxNorm g i j).trans
      (le_mul_of_one_le_left (zero_le_one.trans (one_le_unitEntryMaxNorm g))
        (one_le_matrixHeightPlaceScale n v))) _

private theorem finite_localEntryProduct (A : Matrix (Fin (n+1)) (Fin (n+1)) (Adele K)) :
    Function.HasFiniteMulSupport (fun v : Place K=>localEntryProduct v
      (fun i j=>A i j v)) := by
  show ∀ᶠ v : Place K in cofinite,localEntryProduct v (fun i j=>A i j v)=1
  have h : ∀ᶠ v : Place K in cofinite,∀ i j, max 1 (v.moduleCharacter (A i j v))=1 :=
    eventually_all.2 fun i=>eventually_all.2 fun j=>(A i j).finite_height
  filter_upwards [h] with v hv
  simp [localEntryProduct,hv]

private theorem adelicMatrixEntryHeight_finprod (A : Matrix (Fin (n+1)) (Fin (n+1)) (Adele K)) :
    adelicMatrixEntryHeight A=∏ᶠ v : Place K,localEntryProduct v (fun i j=>A i j v) := by
  let f (i j : Fin (n+1)) (v : Place K) := max 1 (v.moduleCharacter (A i j v))
  change (∏ i,∏ j,∏ᶠ v,f i j v)=∏ᶠ v,∏ i,∏ j,f i j v
  calc
    _ = ∏ i,∏ᶠ v,∏ j,f i j v := by
      apply Finset.prod_congr rfl
      intro i _
      exact prod_finprod_comm _ (f i) fun j _=>(A i j).finite_height
    _ = _ := by
      apply prod_finprod_comm
      intro i _
      show ∀ᶠ v : Place K in cofinite,(∏ j,f i j v)=1
      have h : ∀ᶠ v : Place K in cofinite,∀ j,f i j v=1 :=
        eventually_all.2 fun j=>(A i j).finite_height
      filter_upwards [h] with v hv
      simp [hv]

/-- Constant accounting for the finitely many archimedean rank factors. -/
def multiplicativeHeightScale (n : ℕ) (K : Type*) [Field K] [NumberField K] : ℝ :=
  ∏ᶠ v : Place K,(matrixHeightPlaceScale n v)^v.deg

theorem one_le_multiplicativeHeightScale (n : ℕ) :
    1≤multiplicativeHeightScale n K :=
  one_le_finprod fun v=>one_le_pow₀ (one_le_matrixHeightPlaceScale n v)

theorem multiplicativeGLHeight_le_entryHeight (g : AdelicGL (n+1) K) :
    multiplicativeGLHeight g ≤ multiplicativeHeightScale n K * adelicGLHeight g ^ 2 := by
  let s (v : Place K) := (matrixHeightPlaceScale n v)^v.deg
  let p (v : Place K) := localEntryProduct v (adelicGLEval (n+1) v g).val
  let q (v : Place K) := localEntryProduct v (adelicGLEval (n+1) v g⁻¹).val
  have hs : Function.HasFiniteMulSupport s := by
    apply Place.eventually_iff_fin.mpr
    exact .of_forall fun v=>by simp [s,matrixHeightPlaceScale]
  have hp : Function.HasFiniteMulSupport p := finite_localEntryProduct g.val
  have hq : Function.HasFiniteMulSupport q := finite_localEntryProduct g⁻¹.val
  calc
    _ ≤ ∏ᶠ v : Place K,s v*p v*q v :=
      finprod_le_finprod₀ (finite_multiplicativeGLHeight g)
        (fun v=>zero_le_one.trans (one_le_localMultiplicativeGLHeight v _))
        ((hs.mul hp).mul hq) (fun v=>by
          rw [show q v=localEntryProduct v (adelicGLEval (n+1) v g)⁻¹.val from by
            dsimp only [q]; rw [map_inv]]
          exact localMultiplicativeGLHeight_le_entryProduct v _)
    _ = multiplicativeHeightScale n K * adelicMatrixEntryHeight g.val * adelicMatrixEntryHeight g⁻¹.val := by
      have h1 := finprod_mul_distrib (hs.mul hp) hq
      have h2 := finprod_mul_distrib hs hp
      simp only [Pi.mul_apply] at h1 h2
      rw [h1,h2]
      change multiplicativeHeightScale n K * (∏ᶠ v,p v) * (∏ᶠ v,q v)=_
      rw [adelicMatrixEntryHeight_finprod,adelicMatrixEntryHeight_finprod]
      rfl
    _ ≤ _ := by
      rw [mul_assoc,pow_two]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (le_max_left ..) (le_max_right ..)
          (zero_le_one.trans (one_le_adelicMatrixEntryHeight _))
          (zero_le_one.trans (one_le_adelicGLHeight g)))
        (zero_le_one.trans (one_le_multiplicativeHeightScale n (K:=K)))

theorem adelicEntryHeight_le_multiplicative (g : AdelicGL (n+1) K) (i j : Fin (n+1)) :
    (g.val i j).height≤multiplicativeGLHeight g :=
  finprod_le_finprod₀ (g.val i j).finite_height (fun _=>by positivity)
    (finite_multiplicativeGLHeight g) (fun v=>by
      have he : (adelicGLEval (n+1) v g).val i j = (g.val i j) v := rfl
      rw [←he]
      exact local_entryHeight_le_multiplicative v (adelicGLEval (n+1) v g) i j)

theorem entryHeight_le_multiplicativeGLHeight (g : AdelicGL (n+1) K) :
    adelicGLHeight g≤multiplicativeGLHeight g^((n+1)*(n+1)) := by
  have h (a : AdelicGL (n+1) K) :
      adelicMatrixEntryHeight a.val≤multiplicativeGLHeight a^((n+1)*(n+1)) := by
    calc
      _ ≤ ∏ _i : Fin (n+1),∏ _j : Fin (n+1),multiplicativeGLHeight a := by
        unfold adelicMatrixEntryHeight
        apply Finset.prod_le_prod₀
        · intro i _
          exact zero_le_one.trans (Finset.one_le_prod₀ fun j _=>Adele.one_le_height (a.val i j))
        · intro i _
          exact Finset.prod_le_prod₀ (fun j _=>zero_le_one.trans (Adele.one_le_height (a.val i j)))
            (fun j _=>adelicEntryHeight_le_multiplicative a i j)
      _ = _ := by simp [Fintype.card_fin,pow_mul]
  unfold adelicGLHeight
  apply max_le (h g)
  exact (h g⁻¹).trans_eq (by rw [multiplicativeGLHeight_inv])

/-- Infimum of the submultiplicative group height over the genuine
rational left orbit. -/
def multiplicativeQuotientHeight (g : AdelicGL (n+1) K) : ℝ :=
  ⨅ γ : GeneralLinearGroup (Fin (n+1)) K,multiplicativeGLHeight (rationalGL (n+1) K γ*g)

theorem bddBelow_multiplicativeGLHeight_orbit (g : AdelicGL (n+1) K) :
    BddBelow (Set.range fun γ : GeneralLinearGroup (Fin (n+1)) K =>
      multiplicativeGLHeight (rationalGL (n+1) K γ*g)) :=
  ⟨1,by rintro _ ⟨γ,rfl⟩; exact one_le_multiplicativeGLHeight _⟩

theorem one_le_multiplicativeQuotientHeight (g : AdelicGL (n+1) K) : 1≤multiplicativeQuotientHeight g :=
  le_ciInf fun _=>one_le_multiplicativeGLHeight _

theorem multiplicativeQuotientHeight_right_mul (g h : AdelicGL (n+1) K) :
    multiplicativeQuotientHeight (g*h)≤multiplicativeQuotientHeight g*multiplicativeGLHeight h := by
  have he : multiplicativeQuotientHeight g*multiplicativeGLHeight h =
      ⨅ γ : GeneralLinearGroup (Fin (n+1)) K,
        multiplicativeGLHeight (rationalGL (n+1) K γ*g)*multiplicativeGLHeight h :=
    Monotone.map_ciInf_of_continuousAt
      (continuous_id.mul continuous_const).continuousAt
      (fun _ _ hab=>mul_le_mul_of_nonneg_right hab (zero_le_one.trans (one_le_multiplicativeGLHeight h)))
      (bddBelow_multiplicativeGLHeight_orbit g)
  rw [he]
  apply le_ciInf
  intro γ
  exact (ciInf_le (bddBelow_multiplicativeGLHeight_orbit (g*h)) γ).trans
    (by rw [←mul_assoc]; exact multiplicativeGLHeight_mul _ _)

@[simp] theorem multiplicativeQuotientHeight_rational_mul
    (γ₀ : GeneralLinearGroup (Fin (n+1)) K) (g : AdelicGL (n+1) K) :
    multiplicativeQuotientHeight (rationalGL (n+1) K γ₀*g)=multiplicativeQuotientHeight g := by
  unfold multiplicativeQuotientHeight iInf
  congr 1
  ext x
  simp only [Set.mem_range]
  constructor
  · rintro ⟨γ,rfl⟩
    exact ⟨γ*γ₀,by rw [map_mul,mul_assoc]⟩
  · rintro ⟨γ,rfl⟩
    exact ⟨γ*γ₀⁻¹,by rw [map_mul,map_inv,mul_assoc,inv_mul_cancel_left]⟩

theorem upperSemicontinuous_multiplicativeQuotientHeight :
    UpperSemicontinuous (multiplicativeQuotientHeight (n:=n) (K:=K)) :=
  upperSemicontinuous_ciInf bddBelow_multiplicativeGLHeight_orbit
    fun _=>(continuous_multiplicativeGLHeight.comp (continuous_const.mul continuous_id)).upperSemicontinuous

/-- The new orbit height is polynomially bounded by the original orbit
height, so every actual rapid cusp seed retains its pointwise bounds. -/
theorem multiplicativeQuotientHeight_le_old (g : AdelicGL (n+1) K) :
    multiplicativeQuotientHeight g≤multiplicativeHeightScale n K*quotientGLHeight g^2 := by
  let F (x : ℝ) := multiplicativeHeightScale n K*(max 1 x)^2
  have hF : Monotone F := fun x y hxy=>mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (zero_le_one.trans (le_max_left ..)) (max_le_max le_rfl hxy) _)
    (zero_le_one.trans (one_le_multiplicativeHeightScale n (K:=K)))
  have hFc : Continuous F := continuous_const.mul ((continuous_const.max continuous_id).pow 2)
  have he : F (quotientGLHeight g) =
      ⨅ γ : GeneralLinearGroup (Fin (n+1)) K,F (adelicGLHeight (rationalGL (n+1) K γ*g)) :=
    Monotone.map_ciInf_of_continuousAt hFc.continuousAt hF (bddBelow_adelicGLHeight_rationalOrbit g)
  have hval : F (quotientGLHeight g)=multiplicativeHeightScale n K*quotientGLHeight g^2 := by
    simp [F,max_eq_right (one_le_quotientGLHeight g)]
  rw [←hval,he]
  apply le_ciInf
  intro γ
  exact (ciInf_le (bddBelow_multiplicativeGLHeight_orbit g) γ).trans
    (by simpa [F,max_eq_right (one_le_adelicGLHeight _)] using (multiplicativeGLHeight_le_entryHeight (rationalGL (n+1) K γ*g)))

/-- Conversely, every weighted estimate in the new quotient height
controls the old quotient height used in global zeta integration. -/
theorem quotientGLHeight_le_multiplicative (g : AdelicGL (n+1) K) :
    quotientGLHeight g≤multiplicativeQuotientHeight g^((n+1)*(n+1)) := by
  let F (x : ℝ) := (max 1 x)^((n+1)*(n+1))
  have hF : Monotone F := fun x y hxy=>pow_le_pow_left₀
    (zero_le_one.trans (le_max_left ..)) (max_le_max le_rfl hxy) _
  have hc : Continuous F := (continuous_const.max continuous_id).pow _
  have he : F (multiplicativeQuotientHeight g)=
      ⨅ γ : GeneralLinearGroup (Fin (n+1)) K,F (multiplicativeGLHeight (rationalGL (n+1) K γ*g)) :=
    Monotone.map_ciInf_of_continuousAt hc.continuousAt hF (bddBelow_multiplicativeGLHeight_orbit g)
  have hval : F (multiplicativeQuotientHeight g)=multiplicativeQuotientHeight g^((n+1)*(n+1)) := by
    simp [F,max_eq_right (one_le_multiplicativeQuotientHeight g)]
  rw [←hval,he]
  apply le_ciInf
  intro γ
  exact (ciInf_le (bddBelow_adelicGLHeight_rationalOrbit g) γ).trans
    (by simpa [F,max_eq_right (one_le_multiplicativeGLHeight _)] using
      (entryHeight_le_multiplicativeGLHeight (rationalGL (n+1) K γ*g)))

end TruthMines.Core.NumberTheory.Automorphic.Global
end
