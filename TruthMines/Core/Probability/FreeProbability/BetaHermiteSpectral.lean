/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Probability.FreeProbability.BetaHermite

/-! # Ordered eigenvalues and true endpoint spectral weights

The faithful polynomial signature is decoded by a measurable embedding
on strictly ordered spectra. The endpoint residue is identified with
the square of the actual eigenvector coordinate via the adjugate.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open MeasureTheory MeasureTheory.Measure ProbabilityTheory Set Finset Matrix Polynomial Real
open scoped ENNReal NNReal
open TruthMines.Core.Probability.DirichletSimplex
namespace TruthMines.Core.Probability.GaussianSpectral

private theorem dixonRootPoly_injective_ordered {n : ℕ} {x y : Fin n→ℝ}
    (hx : StrictMono x) (hy : StrictMono y) (h : dixonRootPoly x=dixonRootPoly y) : x=y := by
  apply hx.eq_of_range_eq hy
  ext t
  have he (z : Fin n→ℝ) : t∈Set.range z ↔ (dixonRootPoly z).eval t=0 := by
    rw [dixonRootPoly_eval,Finset.prod_eq_zero_iff]
    simp [sub_eq_zero,eq_comm]
  rw [he x,he y,h]

def orderedSpectrumDomain (n : ℕ) : Set ((Fin (n+1)→ℝ)×(Fin n→ℝ)) :=
  {p | StrictMono p.1}

theorem measurableSet_orderedSpectrumDomain (n : ℕ) : MeasurableSet (orderedSpectrumDomain n) :=
  (measurableSet_orderedChamber (n+1)).preimage measurable_fst

theorem spectrumSignature_injOn (n : ℕ) :
    Set.InjOn (spectrumSignature (n:=n)) (orderedSpectrumDomain n) := by
  intro p hp q hq h
  have h₁ : dixonRootPoly p.1=dixonRootPoly q.1 := by
    rw [← (spectrumSignature_recover p).1,← (spectrumSignature_recover q).1,h]
  have hpq : p.1=q.1 := dixonRootPoly_injective_ordered hp hq h₁
  have h₂ : dixonMixturePoly p.1 (fullDirichletCoordinates p.2)=dixonMixturePoly q.1 (fullDirichletCoordinates q.2) := by
    rw [← (spectrumSignature_recover p).2,← (spectrumSignature_recover q).2,h]
  apply Prod.ext hpq
  funext i
  rw [← hpq] at h₂
  have he := congrArg (fun P : ℝ[X]=>P.eval (p.1 i.castSucc)) h₂
  rw [dixonMixturePoly_eval_node,dixonMixturePoly_eval_node] at he
  simpa [fullDirichletCoordinates] using mul_right_cancel₀ (dixonNodePoly_eval_ne hp i.castSucc) he

def spectrumEmbedding (n : ℕ) :
    MeasurableEmbedding ((orderedSpectrumDomain n).domRestrict (spectrumSignature (n:=n))) :=
  (continuous_spectrumSignature n).continuousOn.measurableEmbedding
    (measurableSet_orderedSpectrumDomain n) (spectrumSignature_injOn n)

instance orderedSpectrumDomain_nonempty (n : ℕ) : Nonempty (orderedSpectrumDomain n) := by
  refine ⟨⟨((fun i=>(i.val:ℝ)),0),?_⟩⟩
  intro i j hij
  exact Nat.cast_lt.mpr hij

/-- Measurable inverse of the polynomial signature on the ordered
spectral domain. The default off its range is immaterial to the law. -/
def decodeSignature (n : ℕ) (v : (Fin (n+2)→ℝ)×(Fin (n+1)→ℝ)) :
    (Fin (n+1)→ℝ)×(Fin n→ℝ) :=
  ((spectrumEmbedding n).invFun v).val

@[fun_prop]
theorem measurable_decodeSignature (n : ℕ) : Measurable (decodeSignature n) :=
  measurable_subtype_coe.comp (spectrumEmbedding n).measurable_invFun

theorem decodeSignature_spectrum {n : ℕ} (p : (Fin (n+1)→ℝ)×(Fin n→ℝ)) (hp : StrictMono p.1) :
    decodeSignature n (spectrumSignature p)=p :=
  congrArg Subtype.val ((spectrumEmbedding n).leftInverse_invFun ⟨p,hp⟩)

def betaHermiteSpectralCoordinates {n : ℕ} (A : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) :
    (Fin (n+1)→ℝ)×(Fin n→ℝ) :=
  decodeSignature n (jacobiSignature A)

@[fun_prop]
theorem measurable_betaHermiteSpectralCoordinates (n : ℕ) :
    Measurable (betaHermiteSpectralCoordinates (n:=n)) :=
  (measurable_decodeSignature n).comp (continuous_jacobiSignature n).measurable

private theorem orderedHermiteLaw_ae_ordered (α : ℝ) (n : ℕ) :
    ∀ᵐ x ∂orderedHermiteLaw α n,StrictMono x := by
  rw [ae_iff,show {x : Fin n→ℝ | ¬StrictMono x}=(orderedChamber n)ᶜ by ext x;simp [orderedChamber],
    orderedHermiteLaw,withDensity_apply _ (measurableSet_orderedChamber _).compl]
  rw [setLIntegral_congr_fun (g:=fun _=>0) (measurableSet_orderedChamber _).compl]
  · simp
  · intro x hx
    exact Set.indicator_of_notMem hx _

private theorem dirichletLaw_ae_simplex {n : ℕ} (s : Fin (n+1)→ℝ) :
    ∀ᵐ u ∂dirichletLaw s,u∈openDirichletSimplex n := by
  rw [ae_iff,show {u : Fin n→ℝ | ¬u∈openDirichletSimplex n}=(openDirichletSimplex n)ᶜ by rfl,
    dirichletLaw,withDensity_apply _ (measurableSet_openDirichletSimplex _).compl]
  rw [setLIntegral_congr_fun (g:=fun _=>0) (measurableSet_openDirichletSimplex _).compl]
  · simp
  · intro u hu
    exact Set.indicator_of_notMem hu _

/-- Dumitriu–Edelman's exact joint law in ascending eigenvalue order:
the Gaussian Vandermonde density and the independent first n
coordinates of the endpoint Dirichlet vector. -/
theorem betaHermiteSpectralCoordinates_law (α : ℝ) (hα : 0<α) (n : ℕ) :
    Measure.map betaHermiteSpectralCoordinates (betaHermiteMatrixLaw α n)=
      (orderedHermiteLaw α (n+1)).prod (dirichletLaw (fun _ : Fin (n+1)=>α)) := by
  let T := (orderedHermiteLaw α (n+1)).prod (dirichletLaw (fun _ : Fin (n+1)=>α))
  haveI := orderedHermiteLaw_probability α hα n
  haveI := dirichletLaw_probability (fun _ : Fin (n+1)=>α) (fun _=>hα)
  change Measure.map (decodeSignature n ∘ jacobiSignature) (betaHermiteMatrixLaw α n)=T
  rw [← Measure.map_map (measurable_decodeSignature n) (continuous_jacobiSignature n).measurable,
    betaHermiteSignature_law α hα,hermiteSignatureLaw,
    Measure.map_map (measurable_decodeSignature n) (continuous_spectrumSignature n).measurable]
  have he : (decodeSignature n ∘ spectrumSignature)=ᵐ[T] id := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (orderedHermiteLaw_ae_ordered α (n+1))] with p hp
    exact decodeSignature_spectrum p hp
  change Measure.map (decodeSignature n ∘ spectrumSignature) T=T
  rw [Measure.map_congr he,Measure.map_id]

private theorem betaHermiteMatrixLaw_ae_hermitian (α : ℝ) (hα : 0<α) (n : ℕ) :
    ∀ᵐ A ∂betaHermiteMatrixLaw α n,A.IsHermitian := by
  rw [betaHermiteMatrixLaw_entries α hα n,
    ae_map_iff (continuous_betaHermiteMatrix n).measurable.aemeasurable]
  · exact Filter.Eventually.of_forall fun p=>betaHermiteMatrix_isHermitian n p.1 p.2
  · change MeasurableSet {A : Matrix (Fin (n+1)) (Fin (n+1)) ℝ | Aᴴ=A}
    exact (isClosed_eq (by fun_prop : Continuous (fun A : Matrix (Fin (n+1)) (Fin (n+1)) ℝ=>Aᴴ)) continuous_id).measurableSet

theorem betaHermiteSpectralCoordinates_ae_signature (α : ℝ) (hα : 0<α) (n : ℕ) :
    ∀ᵐ A ∂betaHermiteMatrixLaw α n,
      A.IsHermitian ∧ StrictMono (betaHermiteSpectralCoordinates A).1 ∧
      (betaHermiteSpectralCoordinates A).2∈openDirichletSimplex n ∧
      A.charpoly=dixonRootPoly (betaHermiteSpectralCoordinates A).1 ∧
      (A.submatrix Fin.succ Fin.succ).charpoly=
        dixonMixturePoly (betaHermiteSpectralCoordinates A).1
          (fullDirichletCoordinates (betaHermiteSpectralCoordinates A).2) := by
  let T := (orderedHermiteLaw α (n+1)).prod (dirichletLaw (fun _ : Fin (n+1)=>α))
  haveI := orderedHermiteLaw_probability α hα n
  haveI := dirichletLaw_probability (fun _ : Fin (n+1)=>α) (fun _=>hα)
  let E := spectrumEmbedding n
  have hE : MeasurableSet (Set.range ((orderedSpectrumDomain n).domRestrict (spectrumSignature (n:=n)))) :=
    E.measurableSet_range
  have hAE : ∀ᵐ v ∂Measure.map spectrumSignature T,
      v∈Set.range ((orderedSpectrumDomain n).domRestrict (spectrumSignature (n:=n))) := by
    apply (ae_map_iff (μ:=T) (p:=fun v=>v∈Set.range ((orderedSpectrumDomain n).domRestrict (spectrumSignature (n:=n))))
      (continuous_spectrumSignature n).measurable.aemeasurable hE).2
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (orderedHermiteLaw_ae_ordered α (n+1))] with p hp
    exact ⟨⟨p,hp⟩,rfl⟩
  change ∀ᵐ v ∂hermiteSignatureLaw α n,v∈Set.range ((orderedSpectrumDomain n).domRestrict (spectrumSignature (n:=n))) at hAE
  have hAE' : ∀ᵐ A ∂betaHermiteMatrixLaw α n,jacobiSignature A∈
      Set.range ((orderedSpectrumDomain n).domRestrict (spectrumSignature (n:=n))) :=
    (ae_map_iff (μ:=betaHermiteMatrixLaw α n)
      (p:=fun v=>v∈Set.range ((orderedSpectrumDomain n).domRestrict (spectrumSignature (n:=n))))
      (continuous_jacobiSignature n).measurable.aemeasurable hE).1
      (by rw [betaHermiteSignature_law α hα n];exact hAE)
  have hsimplex : ∀ᵐ v ∂T,v.2∈openDirichletSimplex n :=
    Measure.quasiMeasurePreserving_snd.ae (dirichletLaw_ae_simplex (fun _ : Fin (n+1)=>α))
  have hs' : ∀ᵐ A ∂betaHermiteMatrixLaw α n,(betaHermiteSpectralCoordinates A).2∈openDirichletSimplex n :=
    (ae_map_iff (μ:=betaHermiteMatrixLaw α n) (p:=fun v=>v.2∈openDirichletSimplex n)
      (measurable_betaHermiteSpectralCoordinates n).aemeasurable
      ((measurableSet_openDirichletSimplex n).preimage measurable_snd)).1
      (by rw [betaHermiteSpectralCoordinates_law α hα n];exact hsimplex)
  filter_upwards [hAE',hs',betaHermiteMatrixLaw_ae_hermitian α hα n] with A hA hs hhA
  obtain ⟨p,hp⟩ := hA
  have he : spectrumSignature p.val=jacobiSignature A := hp
  have hd : betaHermiteSpectralCoordinates A=p.val := by
    unfold betaHermiteSpectralCoordinates
    rw [← he,decodeSignature_spectrum _ p.property]
  refine ⟨hhA,by rw [hd];exact p.property,hs,?_,?_⟩
  · rw [hd,← (signature_recover A).1,← (spectrumSignature_recover p.val).1,he]
  · rw [hd,← (signature_recover A).2,← (spectrumSignature_recover p.val).2,he]

private theorem rootPoly_derivative_eval {n : ℕ} (x : Fin (n+1)→ℝ) (i : Fin (n+1)) :
    (dixonRootPoly x).derivative.eval (x i)=dixonDenom x i := by
  classical
  rw [dixonRootPoly,Polynomial.derivative_prod_finset]
  simp only [Polynomial.derivative_X_sub_C,mul_one,Polynomial.eval_finsetSum,
    Polynomial.eval_prod,Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C]
  rw [Finset.sum_eq_single i]
  · rw [← dixonDenom_erase] -- signed product of differences
  · intro j _ hj
    exact Finset.prod_eq_zero (by simp [hj.symm]) (sub_self _)
  · simp

private theorem unitary_adjugate_conj {n : ℕ} (U B : Matrix (Fin (n+1)) (Fin (n+1)) ℝ)
    (hU : U*Uᵀ=1) (hU' : Uᵀ*U=1) :
    (U*B*Uᵀ).adjugate=U*B.adjugate*Uᵀ := by
  have h1 : U.adjugate=U.det • Uᵀ := by
    calc
      U.adjugate=U.adjugate*(U*Uᵀ) := by rw [hU,mul_one]
      _=(U.adjugate*U)*Uᵀ := by rw [Matrix.mul_assoc]
      _=_ := by rw [Matrix.adjugate_mul,Matrix.smul_mul,one_mul]
  have h2 : Uᵀ.adjugate=(Uᵀ).det • U := by
    calc
      Uᵀ.adjugate=Uᵀ.adjugate*(Uᵀ*U) := by rw [hU',mul_one]
      _=(Uᵀ.adjugate*Uᵀ)*U := by rw [Matrix.mul_assoc]
      _=_ := by rw [Matrix.adjugate_mul,Matrix.smul_mul,one_mul]
  have hd : (Uᵀ).det*U.det=1 := by
    rw [← Matrix.det_mul,hU',Matrix.det_one]
  rw [Matrix.adjugate_mul_distrib,Matrix.adjugate_mul_distrib,h1,h2,
    Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_smul,smul_smul,hd,one_smul,Matrix.mul_assoc]

/-- The residue of the endpoint-deleted minor at a simple eigenvalue is
the square of the corresponding coordinate of the native orthonormal
eigenvector. Thus the Dirichlet variables are actual endpoint spectral
weights rather than auxiliary formal coordinates. -/
theorem jacobiSignature_endpoint_weight {n : ℕ} (A : Matrix (Fin (n+1)) (Fin (n+1)) ℝ)
    (hA : A.IsHermitian) (x : Fin (n+1)→ℝ) (u : Fin n→ℝ) (hx : StrictMono x)
    (hp : A.charpoly=dixonRootPoly x)
    (hq : (A.submatrix Fin.succ Fin.succ).charpoly=dixonMixturePoly x (fullDirichletCoordinates u))
    (i j : Fin (n+1)) (hij : hA.eigenvalues i=x j) :
    fullDirichletCoordinates u j=((hA.eigenvectorUnitary : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) 0 i)^2 := by
  let U : Matrix (Fin (n+1)) (Fin (n+1)) ℝ := hA.eigenvectorUnitary
  let e := hA.eigenvalues
  let t := x j
  let D := Matrix.diagonal (fun k=>t-e k)
  have hU : U*Uᵀ=1 := by
    simpa [U,Matrix.star_eq_conjTranspose,Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Unitary.mul_star_self_of_mem hA.eigenvectorUnitary.prop)
  have hU' : Uᵀ*U=1 := by
    simpa [U,Matrix.star_eq_conjTranspose,Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Unitary.star_mul_self_of_mem hA.eigenvectorUnitary.prop)
  have hdecomp : A=U*(Matrix.diagonal e)*Uᵀ := by
    simpa [U,e,Unitary.conjStarAlgAut_apply,Matrix.star_eq_conjTranspose,Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.mul_assoc] using hA.spectral_theorem
  have ht : t=e i := hij.symm
  have hB : Matrix.scalar _ t-A=U*D*Uᵀ := by
    rw [hdecomp]
    have hD : D=Matrix.scalar _ t-Matrix.diagonal e := by
      ext k l : 1
      by_cases h : k=l <;> simp [D,Matrix.diagonal_apply,Matrix.scalar_apply,h]
    rw [hD,Matrix.mul_sub,Matrix.sub_mul]
    congr 1
    have hscalar : Matrix.scalar (Fin (n+1)) t=t • (1 : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) := by
      ext k l : 1
      by_cases h : k=l <;> simp [Matrix.scalar_apply,Matrix.diagonal_apply,Matrix.one_apply,h]
    rw [hscalar,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,hU]
  have hAdj : (U*D*Uᵀ).adjugate=U*D.adjugate*Uᵀ := unitary_adjugate_conj U D hU hU'
  have hdiag : D.adjugate=Matrix.diagonal (Pi.single i (dixonDenom e i)) := by
    rw [Matrix.adjugate_diagonal]
    congr 1
    funext k
    by_cases hk : k=i
    · subst k
      simp [Pi.single_apply,ht,dixonDenom_erase]
    · rw [Pi.single_eq_of_ne hk]
      exact Finset.prod_eq_zero (by simp [Ne.symm hk]) (sub_eq_zero.mpr ht)
  have hden : dixonDenom e i=dixonDenom x j := by
    have hpoly : dixonRootPoly e=dixonRootPoly x := by
      rw [← hp]
      simpa [e,dixonRootPoly] using hA.charpoly_eq.symm
    have he := congrArg (fun p : ℝ[X]=>p.derivative.eval t) hpoly
    change (dixonRootPoly e).derivative.eval t=(dixonRootPoly x).derivative.eval t at he
    rw [show t=e i from ht,rootPoly_derivative_eval] at he
    rw [show e i=x j from hij,rootPoly_derivative_eval] at he
    exact he
  have hminor :
      (Matrix.scalar (Fin (n+1)) t-A).adjugate 0 0=
        ((A.submatrix Fin.succ Fin.succ).charpoly).eval t := by
    rw [Matrix.adjugate_fin_succ_eq_det_submatrix,Fin.val_zero,zero_add,pow_zero,one_mul,
      Fin.succAbove_zero,Matrix.eval_charpoly]
    congr 1
    ext k l : 1
    simp [Matrix.submatrix_apply,Matrix.scalar_apply,Matrix.diagonal_apply,Fin.succ_inj]
  rw [hB,hAdj,hdiag] at hminor
  have hentry : (U*Matrix.diagonal (Pi.single i (dixonDenom e i))*Uᵀ) 0 0=
      (U 0 i)^2*dixonDenom e i := by
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_diagonal,Matrix.transpose_apply,Pi.single_apply]
    simp_rw [mul_ite,ite_mul,mul_zero,zero_mul]
    rw [Finset.sum_ite_eq',if_pos (Finset.mem_univ i)]
    ring
  rw [hentry,hden,hq] at hminor
  change (U 0 i)^2*dixonDenom x j=(dixonMixturePoly x (fullDirichletCoordinates u)).eval (x j) at hminor
  rw [dixonMixturePoly_eval_node] at hminor
  have he : (dixonNodePoly x j).eval (x j)=dixonDenom x j := by
    rw [dixonNodePoly_eval_erase,dixonDenom_erase]
  rw [he] at hminor
  exact (mul_right_cancel₀ (dixonDenom_ne hx j) hminor).symm


/-- The ordered coordinates are exactly all the native eigenvalues,
and these eigenvalues are simple. -/
theorem jacobiSignature_eigenvalues {n : ℕ} {A : Matrix (Fin (n+1)) (Fin (n+1)) ℝ}
    (hA : A.IsHermitian) {x : Fin (n+1)→ℝ} (hx : StrictMono x)
    (hp : A.charpoly=dixonRootPoly x) :
    Set.range hA.eigenvalues=Set.range x ∧ Function.Injective hA.eigenvalues := by
  let e := hA.eigenvalues
  have hpoly : dixonRootPoly e=dixonRootPoly x := by
    rw [← hp]
    simpa [e,dixonRootPoly] using hA.charpoly_eq.symm
  have hr : Set.range e=Set.range x := by
    ext t
    have he (z : Fin (n+1)→ℝ) : t∈Set.range z ↔ (dixonRootPoly z).eval t=0 := by
      rw [dixonRootPoly_eval,Finset.prod_eq_zero_iff]
      simp [sub_eq_zero,eq_comm]
    rw [he e,he x,hpoly]
  refine ⟨hr,?_⟩
  intro i k hik
  obtain ⟨j,hj⟩ : e i∈Set.range x := by rw [← hr];exact ⟨i,rfl⟩
  by_contra hne
  have hden : dixonDenom e i=dixonDenom x j := by
    have he := congrArg (fun p : ℝ[X]=>p.derivative.eval (e i)) hpoly
    rw [rootPoly_derivative_eval,← hj,rootPoly_derivative_eval] at he
    exact he
  have hz : dixonDenom e i=0 := by
    rw [dixonDenom_erase]
    exact Finset.prod_eq_zero (by simp [Ne.symm hne]) (sub_eq_zero.mpr hik)
  exact dixonDenom_ne hx j (hden.symm.trans hz)

/-- Almost surely the decoded spectral law describes the distinct
native eigenvalues and all their actual squared endpoint coordinates. -/
theorem betaHermiteSpectralCoordinates_ae_actual (α : ℝ) (hα : 0<α) (n : ℕ) :
    ∀ᵐ A ∂betaHermiteMatrixLaw α n,
      ∃ hA : A.IsHermitian,
        let p := betaHermiteSpectralCoordinates A
        StrictMono p.1 ∧ p.2∈openDirichletSimplex n ∧
          Set.range hA.eigenvalues=Set.range p.1 ∧ Function.Injective hA.eigenvalues ∧
          ∀ i j : Fin (n+1),hA.eigenvalues i=p.1 j →
            fullDirichletCoordinates p.2 j=
              ((hA.eigenvectorUnitary : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) 0 i)^2 := by
  filter_upwards [betaHermiteSpectralCoordinates_ae_signature α hα n] with A h
  let p := betaHermiteSpectralCoordinates A
  obtain ⟨hA,hx,hu,hp,hq⟩:=h
  obtain ⟨hr,hi⟩:=jacobiSignature_eigenvalues hA hx hp
  exact ⟨hA,hx,hu,hr,hi,fun i j h=>jacobiSignature_endpoint_weight A hA p.1 p.2 hx hp hq i j h⟩

@[fun_prop]
theorem continuous_fullDirichletCoordinates (n : ℕ) : Continuous (fullDirichletCoordinates (n:=n)) := by
  apply continuous_pi
  intro i
  refine Fin.lastCases ?_ (fun j=>?_) i <;>
    simp only [fullDirichletCoordinates,Fin.snoc_last,Fin.snoc_castSucc] <;> fun_prop

/-- The joint law with the full vector of squared endpoint coordinates
(rather than only its independent simplex coordinates). -/
theorem betaHermiteFullSpectral_law (α : ℝ) (hα : 0<α) (n : ℕ) :
    Measure.map (fun A : Matrix (Fin (n+1)) (Fin (n+1)) ℝ=>
      ((betaHermiteSpectralCoordinates A).1,fullDirichletCoordinates (betaHermiteSpectralCoordinates A).2))
      (betaHermiteMatrixLaw α n)=
      (orderedHermiteLaw α (n+1)).prod
        (Measure.map fullDirichletCoordinates (dirichletLaw (fun _ : Fin (n+1)=>α))) := by
  haveI := dirichletLaw_probability (fun _ : Fin (n+1)=>α) (fun _=>hα)
  have hm : Measurable (Prod.map (id : (Fin (n+1)→ℝ)→(Fin (n+1)→ℝ)) (fullDirichletCoordinates (n:=n))) :=
    measurable_id.prodMap (continuous_fullDirichletCoordinates n).measurable
  change Measure.map (Prod.map id fullDirichletCoordinates ∘ betaHermiteSpectralCoordinates) _=_
  rw [← Measure.map_map hm (measurable_betaHermiteSpectralCoordinates n),betaHermiteSpectralCoordinates_law α hα,
    ← Measure.map_prod_map _ _ measurable_id (continuous_fullDirichletCoordinates n).measurable,
    Measure.map_id]

end TruthMines.Core.Probability.GaussianSpectral
