/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Probability.GammaDirichlet
public import TruthMines.Core.Probability.FreeProbability.ArrowInterlacing
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.Lagrange

/-! # Native beta-Hermite tridiagonal matrices

The real symmetric Jacobi border adds one independent standard-normal
diagonal and a positive square-root Gamma off-diagonal. The first
coordinate is the new endpoint. The pair of characteristic polynomials
of the matrix and its endpoint-deleted principal minor gives a faithful
continuous spectral signature; interpolation is used only as the native
finite coefficient recovery, not as an independent spectral model.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open MeasureTheory MeasureTheory.Measure ProbabilityTheory Set Finset Real Matrix Polynomial
open scoped ENNReal NNReal
open TruthMines.Core.Probability.DirichletSimplex
namespace TruthMines.Core.Probability.GaussianSpectral
def jacobiBorder {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (c b : ℝ) :
    Matrix (Fin (n+1)) (Fin (n+1)) ℝ :=
  fun i j => Fin.cases (Fin.cases c (fun k => if k.val=0 then b else 0) j)
     (fun k=>Fin.cases (if k.val=0 then b else 0) (A k) j) i

theorem jacobiBorder_charpoly {n : ℕ} (A : Matrix (Fin (n+1)) (Fin (n+1)) ℝ)
    (c b : ℝ) :
    (jacobiBorder A c b).charpoly =
      (X-C c)*A.charpoly-C (b^2)*(A.submatrix Fin.succ Fin.succ).charpoly := by
  let B := (jacobiBorder A c b).charmatrix
  have h00 : B 0 0 = X-C c := by simp [B, jacobiBorder, charmatrix_apply_eq]
  have h01 : B 0 1 = -C b := by
    have he : jacobiBorder A c b 0 1=b := by
      change jacobiBorder A c b 0 (Fin.succ (0:Fin (n+1)))=b
      rfl
    have hn : (0:Fin (n+2))≠1 := by
      intro h
      have hh := congrArg Fin.val h
      simp at hh
    simp only [B,charmatrix_apply,Matrix.diagonal_apply,hn,ite_false,he,zero_sub]
  have h0j (j : Fin n) : B 0 j.succ.succ = 0 := by
    have hn : (0 : Fin (n+2))≠j.succ.succ := by intro h; have hh:=congrArg Fin.val h; simp at hh
    simp [B, charmatrix_apply, Matrix.diagonal_apply, jacobiBorder,hn]
  have hminor0 : B.submatrix Fin.succ (0 : Fin (n+2)).succAbove = A.charmatrix := by
    ext i j : 1
    simp only [Fin.succAbove_zero, B, submatrix_apply, charmatrix_apply]
    simp [jacobiBorder, Matrix.diagonal_apply, Fin.succ_inj]
  let M := B.submatrix Fin.succ (1 : Fin (n+2)).succAbove
  have hm00 : M 0 0 = -C b := by
    change B (0:Fin (n+1)).succ ((1:Fin (n+2)).succAbove 0) = _
    rw [show (1:Fin (n+2)).succAbove 0=0 by rfl]
    have he : jacobiBorder A c b (0:Fin (n+1)).succ 0=b := by rfl
    have hn : (0:Fin (n+1)).succ≠(0:Fin (n+2)) := Fin.succ_ne_zero _
    simp only [B,charmatrix_apply,Matrix.diagonal_apply,hn,ite_false,he,zero_sub]
  have hmi0 (i : Fin n) : M i.succ 0 = 0 := by
    change B i.succ.succ ((1:Fin (n+2)).succAbove 0) = _
    rw [show (1:Fin (n+2)).succAbove 0=0 by rfl]
    simp [B, charmatrix_apply, Matrix.diagonal_apply, jacobiBorder]
  have hm1 : M.submatrix Fin.succ Fin.succ =
      (A.submatrix Fin.succ Fin.succ).charmatrix := by
    ext i j : 1
    have hj : (1 : Fin (n+2)).succAbove j.succ=j.succ.succ := by
      apply Fin.ext
      simp [Fin.succAbove,Fin.lt_def]
    simp only [M, B, submatrix_apply, Fin.succAbove_zero, hj, charmatrix_apply]
    simp [jacobiBorder, Matrix.diagonal_apply, Fin.succ_inj]
  have hmdet : M.det = (-C b)*(A.submatrix Fin.succ Fin.succ).charpoly := by
    rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
    simp only [Fin.succAbove_zero, hm00, hmi0, Fin.val_zero, pow_zero, one_mul,
      mul_zero, Finset.sum_const_zero, add_zero, hm1, charpoly]
    simp
  change B.det=_
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.sum_univ_succ]
  have hsub0 : B.submatrix Fin.succ Fin.succ=A.charmatrix := by simpa only [Fin.succAbove_zero] using hminor0
  have hsub1 : B.submatrix Fin.succ (1 : Fin (n+2)).succAbove=M := rfl
  simp only [Fin.succAbove_zero,hsub0,Fin.val_zero,pow_zero,one_mul,h00,
    Fin.val_succ,Fin.succ_zero_eq_one,h01,hsub1,hmdet,h0j,mul_zero,zero_mul,
    Finset.sum_const_zero,add_zero,charpoly,map_pow]
  rw [show ((1 : Fin (n+2)) : ℕ)=1 by rfl,pow_one]
  ring

theorem jacobiBorder_minor {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (c b : ℝ) :
    (jacobiBorder A c b).submatrix Fin.succ Fin.succ=A := by
  ext i j : 1
  rfl

@[fun_prop]
theorem continuous_jacobiBorder (n : ℕ) :
    Continuous (fun p : Matrix (Fin n) (Fin n) ℝ×(ℝ×ℝ)=>jacobiBorder p.1 p.2.1 p.2.2) := by
  apply continuous_matrix
  intro i j
  refine Fin.cases ?_ (fun k=>?_) i
  · refine Fin.cases ?_ (fun l=>?_) j
    · change Continuous (fun p : Matrix (Fin n) (Fin n) ℝ×(ℝ×ℝ)=>p.2.1)
      fun_prop
    · change Continuous (fun p : Matrix (Fin n) (Fin n) ℝ×(ℝ×ℝ)=>if l.val=0 then p.2.2 else 0)
      by_cases h : l.val=0 <;> simp [h] <;> fun_prop
  · refine Fin.cases ?_ (fun l=>?_) j
    · change Continuous (fun p : Matrix (Fin n) (Fin n) ℝ×(ℝ×ℝ)=>if k.val=0 then p.2.2 else 0)
      by_cases h : k.val=0 <;> simp [h] <;> fun_prop
    · change Continuous (fun p : Matrix (Fin n) (Fin n) ℝ×(ℝ×ℝ)=>p.1 k l)
      fun_prop

theorem jacobiBorder_isHermitian {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (c b : ℝ) : (jacobiBorder A c b).IsHermitian := by
  rw [Matrix.isHermitian_iff_isSymm] at hA ⊢
  ext i j : 1
  change jacobiBorder A c b j i=jacobiBorder A c b i j
  refine Fin.cases ?_ (fun k=>?_) i <;> refine Fin.cases ?_ (fun l=>?_) j
  · rfl
  · rfl
  · rfl
  · exact hA.apply k l

def hermiteSingleton (c : ℝ) : Matrix (Fin 1) (Fin 1) ℝ := fun _ _=>c

@[fun_prop]
theorem continuous_hermiteSingleton : Continuous hermiteSingleton := by
  unfold hermiteSingleton
  fun_prop

theorem hermiteSingleton_charpoly (c : ℝ) : (hermiteSingleton c).charpoly=X-C c := by
  rw [Matrix.charpoly,Matrix.det_unique]
  simp [hermiteSingleton,Matrix.charmatrix_apply_eq]

theorem hermiteSingleton_minor_charpoly (c : ℝ) :
    ((hermiteSingleton c).submatrix (Fin.succ : Fin 0→Fin 1) Fin.succ).charpoly=1 := by
  simp [Matrix.charpoly]

def hermiteBorderMap (n : ℕ) (p : Matrix (Fin (n+1)) (Fin (n+1)) ℝ×(ℝ×ℝ)) :
    Matrix (Fin (n+2)) (Fin (n+2)) ℝ :=
  jacobiBorder p.1 p.2.1 (Real.sqrt p.2.2)

@[fun_prop]
theorem continuous_hermiteBorderMap (n : ℕ) : Continuous (hermiteBorderMap n) := by
  exact (continuous_jacobiBorder (n+1)).comp (by fun_prop :
    Continuous (fun p : Matrix (Fin (n+1)) (Fin (n+1)) ℝ×(ℝ×ℝ)=> (p.1,(p.2.1,Real.sqrt p.2.2))))

 /-- The real symmetric tridiagonal matrix with independent standard-normal
 diagonals and independent squared subdiagonals of Gamma shape kα and
 unit rate. Rank is n+1, the usual beta parameter is 2α. At each step
 the new corner is independent of the entire preceding principal minor. -/
def betaHermiteMatrixLaw (α : ℝ) : (n : ℕ)→Measure (Matrix (Fin (n+1)) (Fin (n+1)) ℝ)
  | 0 => Measure.map hermiteSingleton (gaussianReal 0 1)
  | n+1 => Measure.map (hermiteBorderMap n)
      ((betaHermiteMatrixLaw α n).prod ((gaussianReal 0 1).prod (gammaMeasure ((n+1:ℕ)*α) 1)))

theorem betaHermiteMatrixLaw_probability (α : ℝ) (hα : 0<α) (n : ℕ) :
    IsProbabilityMeasure (betaHermiteMatrixLaw α n) := by
  induction n with
  | zero =>
    exact (Measure.isProbabilityMeasure_map_iff continuous_hermiteSingleton.measurable.aemeasurable).2 inferInstance
  | succ n ih =>
    haveI := ih
    haveI := isProbabilityMeasure_gammaMeasure (a:=((n+1:ℕ):ℝ)*α) (r:=1)
      (mul_pos (by positivity) hα) zero_lt_one
    exact (Measure.isProbabilityMeasure_map_iff (continuous_hermiteBorderMap n).measurable.aemeasurable).2 inferInstance

/-- Deterministic realization from all diagonal and squared-subdiagonal
coordinates (in descending subdiagonal shape order). -/
def betaHermiteMatrix : (n : ℕ)→(Fin (n+1)→ℝ)→(Fin n→ℝ)→Matrix (Fin (n+1)) (Fin (n+1)) ℝ
  | 0,a,_ => hermiteSingleton (a 0)
  | n+1,a,r => jacobiBorder (betaHermiteMatrix n (a∘Fin.succ) (r∘Fin.succ))
      (a 0) (Real.sqrt (r 0))

theorem continuous_betaHermiteMatrix (n : ℕ) :
    Continuous (fun p : (Fin (n+1)→ℝ)×(Fin n→ℝ)=>betaHermiteMatrix n p.1 p.2) := by
  induction n with
  | zero => exact continuous_hermiteSingleton.comp (by fun_prop)
  | succ n ih =>
    have ht : Continuous (fun p : (Fin (n+2)→ℝ)×(Fin (n+1)→ℝ)=>
        (p.1∘Fin.succ,p.2∘Fin.succ)) := by
      apply Continuous.prodMk <;> apply continuous_pi <;> intro i <;> fun_prop
    have hq : Continuous (fun p : (Fin (n+2)→ℝ)×(Fin (n+1)→ℝ)=> (p.1 0,Real.sqrt (p.2 0))) := by fun_prop
    exact (continuous_jacobiBorder (n+1)).comp ((ih.comp ht).prodMk hq)

theorem betaHermiteMatrix_isHermitian (n : ℕ) (a : Fin (n+1)→ℝ) (r : Fin n→ℝ) :
    (betaHermiteMatrix n a r).IsHermitian := by
  induction n with
  | zero =>
    rw [Matrix.isHermitian_iff_isSymm]
    ext i j : 1
    rfl
  | succ n ih =>
    exact jacobiBorder_isHermitian (ih _ _) _ _

def gammaSubdiagonal (α : ℝ) (n : ℕ) (i : Fin n) : Measure ℝ :=
  gammaMeasure ((n-i.val:ℕ)*α) 1

private theorem gammaSubdiagonal_probability (α : ℝ) (hα : 0<α) (n : ℕ) (i : Fin n) :
    IsProbabilityMeasure (gammaSubdiagonal α n i) := by
  unfold gammaSubdiagonal
  exact isProbabilityMeasure_gammaMeasure (mul_pos (Nat.cast_pos.mpr (Nat.sub_pos_of_lt i.isLt)) hα)
    zero_lt_one

private theorem gammaSubdiagonal_succ (α : ℝ) (n : ℕ) (i : Fin n) :
    gammaSubdiagonal α (n+1) i.succ=gammaSubdiagonal α n i := by
  unfold gammaSubdiagonal
  congr 2
  exact_mod_cast (show n+1-i.succ.val=n-i.val by simp only [Fin.val_succ];omega)

private theorem reorderFour_preserving {A B C D : Type*}
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C] [MeasurableSpace D]
    (μ : Measure A) (ν : Measure B) (η : Measure C) (ρ : Measure D)
    [SigmaFinite μ] [SigmaFinite ν] [SigmaFinite η] [SigmaFinite ρ] :
    MeasurePreserving (fun p : (A×B)×(C×D)=>((p.1.2,p.2.2),(p.1.1,p.2.1)))
      ((μ.prod ν).prod (η.prod ρ)) ((ν.prod ρ).prod (μ.prod η)) := by
  have idμ : MeasurePreserving id μ μ := ⟨measurable_id,Measure.map_id⟩
  have idρ : MeasurePreserving id ρ ρ := ⟨measurable_id,Measure.map_id⟩
  let e1 := measurePreserving_prodAssoc μ ν (η.prod ρ)
  let e2 := idμ.prod ((measurePreserving_prodAssoc ν η ρ).symm
    (MeasurableEquiv.prodAssoc : (B×C)×D ≃ᵐ B×(C×D)))
  let e3 := idμ.prod
    ((measurePreserving_swap (μ:=ν) (ν:=η)).prod idρ)
  let e4 := idμ.prod (measurePreserving_prodAssoc η ν ρ)
  let e5 := (measurePreserving_prodAssoc μ η (ν.prod ρ)).symm (MeasurableEquiv.prodAssoc : (A×C)×(B×D) ≃ᵐ A×(C×(B×D)))
  let e6 := measurePreserving_swap (μ:=μ.prod η) (ν:=ν.prod ρ)
  exact e6.comp (e5.comp (e4.comp (e3.comp (e2.comp e1))))

/-- The recursive matrix law is exactly the map of the finite product of
all independent diagonal and squared-subdiagonal distributions. -/
theorem betaHermiteMatrixLaw_entries (α : ℝ) (hα : 0<α) (n : ℕ) :
    betaHermiteMatrixLaw α n=
      Measure.map (fun p : (Fin (n+1)→ℝ)×(Fin n→ℝ)=>betaHermiteMatrix n p.1 p.2)
        ((Measure.pi fun _ : Fin (n+1)=>gaussianReal 0 1).prod (Measure.pi (gammaSubdiagonal α n))) := by
  classical
  induction n with
  | zero =>
    let E := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 1=>ℝ) (0:Fin 1)
    have he := measurePreserving_piFinSuccAbove (fun _ : Fin 1=>gaussianReal 0 1) 0
    haveI (i : Fin 0) : IsProbabilityMeasure (gammaSubdiagonal α 0 i) := Fin.elim0 i
    haveI : IsProbabilityMeasure (Measure.pi (gammaSubdiagonal α 0)) := by infer_instance
    apply Measure.ext_of_lintegral
    intro f hf
    have hm : Measurable (fun p : (Fin 1→ℝ)×(Fin 0→ℝ)=>f (betaHermiteMatrix 0 p.1 p.2)) :=
      hf.comp (continuous_betaHermiteMatrix 0).measurable
    rw [betaHermiteMatrixLaw,lintegral_map hf continuous_hermiteSingleton.measurable,
      lintegral_map hf (continuous_betaHermiteMatrix 0).measurable,
      lintegral_prod _ hm.aemeasurable]
    simp only [betaHermiteMatrix]
    simp_rw [lintegral_const,measure_univ,mul_one]
    have hf' : Measurable (fun p : ℝ×(Fin 0→ℝ)=>f (hermiteSingleton p.1)) :=
      hf.comp (continuous_hermiteSingleton.comp continuous_fst).measurable
    have h := he.lintegral_comp hf'
    change (∫⁻ a,f (hermiteSingleton (a 0)) ∂(Measure.pi fun _ : Fin 1=>gaussianReal 0 1))=
      ∫⁻ p : ℝ×(Fin 0→ℝ),f (hermiteSingleton p.1)
        ∂((gaussianReal 0 1).prod (Measure.pi fun _ : Fin 0=>gaussianReal 0 1)) at h
    rw [lintegral_prod _ hf'.aemeasurable] at h
    simp_rw [lintegral_const,measure_univ,mul_one] at h
    exact h.symm
  | succ n ih =>
    let μ := gaussianReal 0 1
    let ν := Measure.pi (fun _ : Fin (n+1)=>μ)
    let η := gammaMeasure (((n+1:ℕ):ℝ)*α) 1
    let ρ := Measure.pi (gammaSubdiagonal α n)
    haveI : IsProbabilityMeasure η := isProbabilityMeasure_gammaMeasure (mul_pos (by positivity) hα) zero_lt_one
    haveI (i : Fin n) : IsProbabilityMeasure (gammaSubdiagonal α n i) :=
      gammaSubdiagonal_probability α hα n i
    haveI (i : Fin (n+1)) : IsProbabilityMeasure (gammaSubdiagonal α (n+1) i) :=
      gammaSubdiagonal_probability α hα (n+1) i
    let ea := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+2)=>ℝ) (0:Fin (n+2))
    let er := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1)=>ℝ) (0:Fin (n+1))
    have ha : MeasurePreserving ea (Measure.pi fun _ : Fin (n+2)=>μ) (μ.prod ν) :=
      measurePreserving_piFinSuccAbove _ _
    have hr : MeasurePreserving er (Measure.pi (gammaSubdiagonal α (n+1))) (η.prod ρ) := by
      have h := measurePreserving_piFinSuccAbove (gammaSubdiagonal α (n+1)) (0:Fin (n+1))
      have heq : (fun j : Fin n=>gammaSubdiagonal α (n+1) ((0:Fin (n+1)).succAbove j))=
          gammaSubdiagonal α n := by
        funext j
        rw [Fin.succAbove_zero,gammaSubdiagonal_succ]
      rw [heq] at h
      simpa [er,η,ρ,gammaSubdiagonal] using h
    have hprod := ha.prod hr
    have hreorder := (reorderFour_preserving μ ν η ρ).comp hprod
    have hmap : MeasurePreserving
        (fun p : (Fin (n+2)→ℝ)×(Fin (n+1)→ℝ)=>
          ((p.1∘Fin.succ,p.2∘Fin.succ),(p.1 0,p.2 0)))
        ((Measure.pi fun _ : Fin (n+2)=>μ).prod (Measure.pi (gammaSubdiagonal α (n+1))))
        ((ν.prod ρ).prod (μ.prod η)) := by
      convert hreorder using 1
      rfl
    have hp := Measure.map_prod_map (ν.prod ρ) (μ.prod η)
      (continuous_betaHermiteMatrix n).measurable (measurable_id : Measurable (id : ℝ×ℝ→ℝ×ℝ))
    rw [Measure.map_id] at hp
    rw [betaHermiteMatrixLaw,ih]
    change Measure.map (hermiteBorderMap n)
       ((Measure.map (fun p : (Fin (n+1)→ℝ)×(Fin n→ℝ)=>betaHermiteMatrix n p.1 p.2) (ν.prod ρ)).prod (μ.prod η))=_
    have hpm : Measurable (Prod.map (fun p : (Fin (n+1)→ℝ)×(Fin n→ℝ)=>betaHermiteMatrix n p.1 p.2)
        (id : ℝ×ℝ→ℝ×ℝ)) := (continuous_betaHermiteMatrix n).measurable.prodMap measurable_id
    rw [hp,Measure.map_map (continuous_hermiteBorderMap n).measurable hpm,← hmap.map_eq,
      Measure.map_map ((continuous_hermiteBorderMap n).measurable.comp hpm) hmap.measurable]
    rfl

def polynomialValues (m : ℕ) (P : ℝ[X]) : Fin (m+1)→ℝ :=
  fun i=>P.eval (i.val:ℝ)

def recoverPolynomial (m : ℕ) (v : Fin (m+1)→ℝ) : ℝ[X] :=
  Lagrange.interpolate Finset.univ (fun i : Fin (m+1)=>(i.val:ℝ)) v

theorem recoverPolynomial_values (m : ℕ) (P : ℝ[X]) (hP : P.natDegree≤m) :
    recoverPolynomial m (polynomialValues m P)=P := by
  symm
  apply Lagrange.eq_interpolate
  · intro i _ j _ h
    exact Fin.ext (Nat.cast_injective h)
  · simp only [Finset.card_univ,Fintype.card_fin]
    exact Polynomial.degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr (hP.trans_lt (Nat.lt_succ_self m)))

private theorem continuous_recoverPolynomial_eval (m : ℕ) (t : ℝ) :
    Continuous (fun v : Fin (m+1)→ℝ=>(recoverPolynomial m v).eval t) := by
  simp only [recoverPolynomial,Lagrange.interpolate_apply,Polynomial.eval_finsetSum,
    Polynomial.eval_mul,Polynomial.eval_C]
  fun_prop

/-- A faithful signature of the native real symmetric matrix and
its endpoint-deleted principal minor. -/
def jacobiSignature {n : ℕ} (A : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) :
    (Fin (n+2)→ℝ)×(Fin (n+1)→ℝ) :=
  (polynomialValues (n+1) A.charpoly,polynomialValues n (A.submatrix Fin.succ Fin.succ).charpoly)

@[fun_prop]
theorem continuous_jacobiSignature (n : ℕ) : Continuous (jacobiSignature (n:=n)) := by
  apply Continuous.prodMk <;> apply continuous_pi <;> intro i
  · simp only [jacobiSignature,polynomialValues,Matrix.eval_charpoly]
    exact (continuous_const.sub continuous_id).matrix_det
  · simp only [jacobiSignature,polynomialValues,Matrix.eval_charpoly]
    exact (continuous_const.sub (by fun_prop)).matrix_det

theorem signature_recover {n : ℕ} (A : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) :
    recoverPolynomial (n+1) (jacobiSignature A).1=A.charpoly ∧
      recoverPolynomial n (jacobiSignature A).2=(A.submatrix Fin.succ Fin.succ).charpoly := by
  constructor <;> apply recoverPolynomial_values <;> simp

def fullDirichletCoordinates {n : ℕ} (u : Fin n→ℝ) : Fin (n+1)→ℝ :=
  Fin.snoc u (1-∑ i,u i)

theorem fullDirichletCoordinates_sum {n : ℕ} (u : Fin n→ℝ) :
    ∑ i,fullDirichletCoordinates u i=1 := by rw [Fin.sum_univ_castSucc];simp [fullDirichletCoordinates]

def spectrumSignature {n : ℕ} (p : (Fin (n+1)→ℝ)×(Fin n→ℝ)) :
    (Fin (n+2)→ℝ)×(Fin (n+1)→ℝ) :=
  (polynomialValues (n+1) (dixonRootPoly p.1),
    polynomialValues n (dixonMixturePoly p.1 (fullDirichletCoordinates p.2)))

theorem spectrumSignature_recover {n : ℕ} (p : (Fin (n+1)→ℝ)×(Fin n→ℝ)) :
    recoverPolynomial (n+1) (spectrumSignature p).1=dixonRootPoly p.1 ∧
      recoverPolynomial n (spectrumSignature p).2=dixonMixturePoly p.1 (fullDirichletCoordinates p.2) := by
  constructor
  · apply recoverPolynomial_values;rw [dixonRootPoly_natDegree]
  · apply recoverPolynomial_values;exact dixonMixturePoly_natDegree_le _ _

@[fun_prop]
theorem continuous_spectrumSignature (n : ℕ) : Continuous (spectrumSignature (n:=n)) := by
  apply Continuous.prodMk <;> apply continuous_pi <;> intro i
  · simp only [spectrumSignature,polynomialValues,dixonRootPoly_eval]
    fun_prop
  · simp only [spectrumSignature,polynomialValues,dixonMixturePoly,Polynomial.eval_finsetSum,
      Polynomial.eval_mul,Polynomial.eval_C,dixonNodePoly,dixonRootPoly_eval]
    apply continuous_finset_sum
    intro j _
    apply Continuous.mul _ (by fun_prop)
    refine Fin.lastCases ?_ (fun k=>?_) j <;>
      simp only [fullDirichletCoordinates,Fin.snoc_last,Fin.snoc_castSucc] <;> fun_prop

def borderSignature (n : ℕ) (p : ((Fin (n+2)→ℝ)×(Fin (n+1)→ℝ))×(ℝ×ℝ)) :
    (Fin (n+3)→ℝ)×(Fin (n+2)→ℝ) :=
  (polynomialValues (n+2) ((X-C p.2.1)*recoverPolynomial (n+1) p.1.1-
    C p.2.2*recoverPolynomial n p.1.2),p.1.1)

@[fun_prop]
theorem continuous_borderSignature (n : ℕ) : Continuous (borderSignature n) := by
  apply Continuous.prodMk
  · apply continuous_pi
    intro i
    simp only [borderSignature,polynomialValues,Polynomial.eval_sub,
      Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_C]
    apply Continuous.sub
    · exact (by fun_prop : Continuous fun p : ((Fin (n+2)→ℝ)×(Fin (n+1)→ℝ))×(ℝ×ℝ)=>
        (i.val:ℝ)-p.2.1).mul ((continuous_recoverPolynomial_eval _ _).comp (by fun_prop))
    · exact (by fun_prop : Continuous fun p : ((Fin (n+2)→ℝ)×(Fin (n+1)→ℝ))×(ℝ×ℝ)=>p.2.2).mul
        ((continuous_recoverPolynomial_eval _ _).comp (by fun_prop))
  · fun_prop

theorem signature_hermiteBorder {n : ℕ} (A : Matrix (Fin (n+1)) (Fin (n+1)) ℝ)
    (c r : ℝ) (hr : 0≤r) :
    jacobiSignature (hermiteBorderMap n (A,(c,r)))=borderSignature n (jacobiSignature A,(c,r)) := by
  change (polynomialValues (n+2) (jacobiBorder A c (Real.sqrt r)).charpoly,
    polynomialValues (n+1) ((jacobiBorder A c (Real.sqrt r)).submatrix Fin.succ Fin.succ).charpoly)=_
  rw [jacobiBorder_charpoly,jacobiBorder_minor,Real.sq_sqrt hr]
  simp only [borderSignature,jacobiSignature]
  rw [recoverPolynomial_values _ _ (by simp),recoverPolynomial_values _ _ (by simp)]

theorem signature_arrowBorder {n : ℕ} (x : Fin (n+1)→ℝ) (u : Fin n→ℝ) (c r : ℝ) :
    borderSignature n (spectrumSignature (x,u),(c,r))=
      (polynomialValues (n+2) (arrowPolynomial x (dirichletRadial (u,r)) c),
      polynomialValues (n+1) (dixonRootPoly x)) := by
  unfold borderSignature
  rw [(spectrumSignature_recover (x,u)).1,(spectrumSignature_recover (x,u)).2]
  apply Prod.ext
  · simp only [arrowPolynomial]
    congr 2
    have he (i : Fin (n+1)) : dirichletRadial (u,r) i=r*fullDirichletCoordinates u i := by
      refine Fin.lastCases ?_ (fun j=>?_) i <;> simp [dirichletRadial,fullDirichletCoordinates]
    simp only [dixonMixturePoly,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [he,Polynomial.C_mul,mul_assoc]
  · rfl

end TruthMines.Core.Probability.GaussianSpectral
