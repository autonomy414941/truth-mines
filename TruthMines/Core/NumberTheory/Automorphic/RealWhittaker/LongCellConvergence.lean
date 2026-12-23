module
public import TruthMines.Core.NumberTheory.Automorphic.RealWhittaker.UnipotentColumnMeasure
/-! # Exact mass and absolute convergence of the real long-cell integral

No convergence hypothesis on a lower-rank Jacquet functional is assumed.
The repeated column substitutions reduce the actual group integral to a
product of one-dimensional Cauchy masses, throughout the open Weyl chamber. -/
@[expose] public section
noncomputable section
open MeasureTheory Matrix
open TruthMines.Core.LinearAlgebra TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Automorphic.Intertwining
open scoped BigOperators Matrix
namespace TruthMines.Core.NumberTheory.Automorphic.RealWhittaker
set_option autoImplicit false
variable {n:ℕ}

/-- Real absolute spherical density on the actual upper unipotent group. -/
def rowDensity (e:Fin n→ℝ)(x:UpperCoordinates n):ℝ:=rowEnvelope e (rootChart n x).val

theorem rowDensity_nonneg (e:Fin n→ℝ)(x:UpperCoordinates n):0≤rowDensity e x:=by
  unfold rowDensity rowEnvelope
  exact Finset.prod_nonneg (fun i _=>Real.rpow_nonneg (diagonalCoordinate_pos _ i.rev).le (e i))

theorem continuous_rootMatrix (n:ℕ):
    Continuous (fun x:UpperCoordinates n=>(rootChart n x).val.val):=by
  change Continuous (fun x:UpperCoordinates n=>(Unitriangular.ofUpper x).toMatrix)
  apply continuous_matrix;intro i j
  by_cases h:i<j
  · simpa only [Unitriangular.ofUpper,Matrix.of_apply,dite_eq_left h] using
      continuous_apply (⟨(i,j),h⟩:Unitriangular.UpperIndex n) (A:=fun _=>ℝ)
  · simp only [Unitriangular.ofUpper,Matrix.of_apply,dite_eq_right h];exact continuous_const

theorem continuous_diagonalCoordinate {X:Type*}[TopologicalSpace X](g:X→Gn n ℝ)
    (hg:Continuous (fun x=>(g x).val))(i:Fin n):
    Continuous fun x=>diagonalCoordinate (g x) i:=by
  have hv (s:Finset (Fin n)):Continuous fun x=>flagVolume s (g x):=by
    unfold flagVolume
    exact Real.continuous_sqrt.comp (((hg.matrix_mul hg.matrix_transpose).matrix_submatrix
      (fun j:s=>j.val) (fun j:s=>j.val)).matrix_det)
  exact (hv _).div (hv _) (fun x=>(flagVolume_pos _ _).ne')

theorem measurable_rowDensity (e:Fin n→ℝ):Measurable (rowDensity e):=by
  let g:=fun x:UpperCoordinates n=>Gn.w0 n ℝ*(rootChart n x).val
  have hg:Continuous (fun x=>(g x).val):=continuous_const.matrix_mul (continuous_rootMatrix n)
  unfold rowDensity rowEnvelope
  exact Finset.univ.measurable_fun_prod (fun i _=>
    (continuous_diagonalCoordinate g hg i.rev).measurable.pow_const _)

def columnGap (e:Fin (n+1)→ℝ)(i:Fin n):ℝ:=e (Fin.last n)-e i.castSucc-((n:ℝ)-i.val)
def columnAmplitude (e:Fin (n+1)→ℝ)(v:Fin n→ℝ):ℝ:=
  ∏i,(rankStepDiagonal v i:ℝ)^(e i.castSucc-e (Fin.last n))

theorem columnAmplitude_jacobian (e:Fin (n+1)→ℝ)(v:Fin n→ℝ):
    columnAmplitude e v*|(rootJacobian (rankStepDiagonal v))⁻¹|=
      columnDensity n (columnGap e) v:=by
  let d:=rankStepDiagonal v
  have hp:0<rootJacobian d:=Finset.prod_pos (fun p _=>div_pos
    (rankStepDiagonal_pos v p.val.2) (rankStepDiagonal_pos v p.val.1))
  change columnAmplitude e v*|(rootJacobian d)⁻¹|=_
  rw [abs_of_pos (inv_pos.mpr hp),rootJacobian_powers n d (rankStepDiagonal_pos v),
    ←Finset.prod_inv_distrib,columnDensity_eq_diagonal]
  unfold columnAmplitude
  rw [←Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl;intro i _
  rw [←Real.rpow_neg (rankStepDiagonal_pos v i).le,←Real.rpow_add (rankStepDiagonal_pos v i)]
  congr 1;unfold columnGap;ring

/-- One elementary mass for every positive root. -/
def rowMass : (n:ℕ) → (Fin n→ℝ) → ℝ
  | 0,_=>1
  | n+1,e=>(∏i,cauchyMass (columnGap e i))*rowMass n (fun i=>e i.castSucc)

private theorem rankTransform_measurable (v:Fin n→ℝ):Measurable (rankStepCoordinates v):=by
  unfold rankStepCoordinates
  apply (coordinateRight_preserves_volume _).measurable.comp
  unfold rescaleEntries
  fun_prop

/-- Exact absolute mass of the long real unipotent integral. The hypothesis
compares the inducing exponents after subtracting the Weyl row shifts. -/
theorem rowDensity_integrable_mass (n:ℕ)(e:Fin n→ℝ)(he:StrictMono fun i=>e i-(i.val:ℝ)):
    Integrable (rowDensity e) ∧ (∫x:UpperCoordinates n,rowDensity e x)=rowMass n e:=by
  induction n with
  | zero =>
    let : IsEmpty (Unitriangular.UpperIndex 0):=⟨fun p=>Fin.elim0 p.val.1⟩
    rw [Measure.volume_pi_eq_dirac (0:UpperCoordinates 0)]
    simp [rowDensity,rowEnvelope,rowMass]
  | succ n ih =>
    let d:Fin n→ℝ:=fun i=>e i.castSucc
    let c:=columnGap e
    let f:=rowDensity d
    let S:=fun p:UpperCoordinates n × (Fin n→ℝ)=>Unitriangular.upperEquiv
      ((Unitriangular.ofUpper p.1).snoc ((Unitriangular.ofUpper p.1).actVec p.2))
    let F:UpperCoordinates n × (Fin n→ℝ)→ℝ:=(rowDensity e) ∘ S
    have hS:MeasurePreserving S (volume.prod volume) volume:=measurePreserving_rankSnoc n
    have hF:Measurable F:=(measurable_rowDensity e).comp hS.measurable
    have hf:=ih d fun {i j} h=>he (show i.castSucc<j.castSucc from h)
    have hc:=columnDensity_integrable_mass n c (fun i=>by
      have h:=he (Fin.castSucc_lt_last i)
      change e i.castSucc-(i.val:ℝ)<e (Fin.last n)-(n:ℝ) at h
      change 0<e (Fin.last n)-e i.castSucc-((n:ℝ)-i.val)
      linarith)
    have F_eq (x:UpperCoordinates n)(v:Fin n→ℝ):
        F (x,v)=columnAmplitude e v*f (rankStepCoordinates v x):=by
      change rowEnvelope e (rootChart (n+1) (Unitriangular.upperEquiv _)).val=_
      rw [show ∀u:Unitriangular (n+1) ℝ,rootChart (n+1) (Unitriangular.upperEquiv u)=
        longestUnipotentEquiv (n+1) ℝ u by intro u;simp [rootChart]]
      exact rowEnvelope_rankStep e x v
    have bound (v:Fin n→ℝ):Integrable (fun x:UpperCoordinates n=>F (x,v)):=by
      simp_rw [F_eq]
      apply Integrable.const_mul
      have H:Integrable f (Measure.map (rankStepCoordinates v) volume):=by
        rw [map_rankStepCoordinates]
        exact hf.1.smul_measure ENNReal.ofReal_ne_top
      exact H.comp_measurable (rankTransform_measurable v)
    have inner (v:Fin n→ℝ):
        (∫x:UpperCoordinates n,F (x,v))=columnDensity n c v*rowMass n d:=by
      simp_rw [F_eq]
      rw [integral_const_mul,←integral_map (rankTransform_measurable v).aemeasurable
        (measurable_rowDensity d).aestronglyMeasurable,map_rankStepCoordinates,integral_smul_measure,
        ENNReal.toReal_ofReal (abs_nonneg _),smul_eq_mul,←mul_assoc,columnAmplitude_jacobian,hf.2]
    have hFull:Integrable F (volume.prod volume):=by
      apply (integrable_prod_iff' hF.aestronglyMeasurable).mpr
      refine ⟨Filter.Eventually.of_forall bound,?_⟩
      refine (hc.1.mul_const (rowMass n d)).congr ?_
      filter_upwards with v
      rw [←inner]
      apply integral_congr_ae
      filter_upwards with x
      exact (Real.norm_of_nonneg (rowDensity_nonneg e (S (x,v)))).symm
    constructor
    · exact (hS.integrable_comp (measurable_rowDensity e).aestronglyMeasurable).mp hFull
    · have emp:(∫x:UpperCoordinates (n+1),rowDensity e x)=
        ∫p,F p ∂((volume:Measure (UpperCoordinates n)).prod volume):=by
          calc
            _=∫x,rowDensity e x ∂Measure.map S (volume.prod volume):=by rw [hS.map_eq]
            _=_:=integral_map hS.measurable.aemeasurable (measurable_rowDensity e).aestronglyMeasurable
      rw [emp,integral_prod_symm _ hFull]
      simp_rw [inner]
      rw [integral_mul_const,hc.2];rfl

end TruthMines.Core.NumberTheory.Automorphic.RealWhittaker
end
#print axioms TruthMines.Core.NumberTheory.Automorphic.RealWhittaker.rowDensity_integrable_mass
