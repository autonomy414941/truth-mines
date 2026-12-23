module
public import TruthMines.Core.NumberTheory.Automorphic.RealWhittaker.JacquetTodaWeights
public import TruthMines.Core.NumberTheory.Automorphic.RealWhittaker.GiventalFamily
/-! # The actual spherical Jacquet integral equals the Givental integral

This is the group-to-radial identity, including the class-one gamma
normalization, on the strict chamber of absolute convergence. -/
@[expose] public section
noncomputable section
open MeasureTheory Matrix Set
open TruthMines.Core.LinearAlgebra TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Automorphic.Intertwining
open scoped BigOperators Matrix
namespace TruthMines.Core.NumberTheory.Automorphic.RealWhittaker
set_option autoImplicit false
variable {n:ℕ}

def jacquetGamma (a:Fin n→ℂ):ℂ:=
  ∏q:Unitriangular.UpperIndex n,Complex.Gammaℝ (1+a q.val.1-a q.val.2)

private def gammaColumn (a:Fin n→ℂ)(j:Fin n)(i:Fin j.val):ℂ:=
  Complex.Gammaℝ (1+a ⟨i.val,i.isLt.trans j.isLt⟩-a j)

private theorem gammaColumns (a:Fin n→ℂ):jacquetGamma a=∏j:Fin n,∏i:Fin j.val,gammaColumn a j i:=by
  unfold jacquetGamma
  rw [←Equiv.prod_comp (rootSigmaEquiv n) (fun q:Unitriangular.UpperIndex n=>
    Complex.Gammaℝ (1+a q.val.1-a q.val.2)),Fintype.prod_sigma]
  rfl

theorem jacquetGamma_step (a:Fin (n+1)→ℂ):
    jacquetGamma a=(∏i:Fin n,Complex.Gammaℝ (godementNu a i))*jacquetGamma (tailSpectral a):=by
  have row (j:Fin n):(∏i:Fin j.succ.val,gammaColumn a j.succ i)=
      Complex.Gammaℝ (1+a 0-a j.succ)*(∏i:Fin j.val,gammaColumn (tailSpectral a) j i):=by
    change (∏i:Fin (j.val+1),gammaColumn a j.succ i)=_
    rw [Fin.prod_univ_succ (fun i:Fin (j.val+1)=>gammaColumn a j.succ i)];rfl
  have zero:(∏i:Fin (0:Fin (n+1)).val,gammaColumn a 0 i)=1:=by
    change (∏i:Fin 0,gammaColumn a 0 i)=1
    exact Fintype.prod_empty _
  have nr:(∏i:Fin n,Complex.Gammaℝ (godementNu a i))=∏j:Fin n,Complex.Gammaℝ (1+a 0-a j.succ):=by
    rw [←Equiv.prod_comp (Fin.revPerm (n:=n)) (fun i:Fin n=>Complex.Gammaℝ (1+a 0-a i.succ))]
    apply Finset.prod_congr rfl;intro i _
    have h:i.castSucc.rev=i.rev.succ:=by
      apply Fin.ext;change n+1-(i.val+1)=(n-(i.val+1))+1;omega
    simp only [godementNu,h,Fin.revPerm_apply]
  rw [gammaColumns,Fin.prod_univ_succ,zero,one_mul]
  simp_rw [row]
  rw [Finset.prod_mul_distrib,nr,gammaColumns]

private theorem rankZero (a:Fin 0→ℂ)(x:Fin 0→ℝ):
    sphericalWhittaker a (positiveDiagonalGL (expPositive x))=radialDelta x*radialGivental 0 a x:=by
  haveI : IsEmpty (Unitriangular.UpperIndex 0):=⟨fun q=>Fin.elim0 q.val.1⟩
  have u (q:UpperCoordinates 0):rootChart 0 q=1:=
    (rootChart 0).symm.injective (Subsingleton.elim _ _)
  unfold sphericalWhittaker sphericalJacquet
  rw [Fintype.prod_empty,one_mul]
  simp only [jacquetIntegrand,u,Subgroup.coe_one,map_one,inv_one,Circle.coe_one,sphericalVector,
    Fintype.prod_empty,mul_one]
  rw [Measure.volume_pi_eq_dirac (0:UpperCoordinates 0)]
  simp [radialDelta,rhoPair,radialGivental]

/-- Ishii--Miyazaki real Gaussian propagation, equivalently the positive
Givental representation of the normalized *actual* spherical Jacquet integral
on the absolute chamber, at every positive diagonal matrix in every rank. -/
theorem sphericalWhittaker_givental (n:ℕ)(a:Fin n→ℂ)(ha:StrictAnti (fun i=>(a i).re))(x:Fin n→ℝ):
    sphericalWhittaker a (positiveDiagonalGL (expPositive x))=radialDelta x*radialGivental n a x:=by
  induction n with
  | zero=>exact rankZero a x
  | succ n ih=>
    let b:=tailSpectral a
    let r:=expPositive x
    let D:=fun y:Fin n→ℝ=>positiveDiagonalGL (expPositive y)
    let v:=((|(positiveDiagonalGL r).val.det|:ℝ):ℂ)^godementExponent a (Fin.last n)
    let X:=fun y:Fin n→ℝ=>((logUpperModulus y:ℝ):ℂ)*upperTorusKernel a r (expPositive y)
    have hb:StrictAnti (fun i=>(b i).re):=fun _ _ hij=>ha (Fin.succ_lt_succ_iff.mpr hij)
    have group:= (godement_unfolds_group a ha r).2
    have upper:= (godement_group_log a ha r).2
    change (∫B,godementObservable a r.val B ∂realGLHaar n)*v=_ at group
    change (∫B,godementObservable a r.val B ∂realGLHaar n)=∫y,X y at upper
    rw [upper] at group
    have point (y:Fin n→ℝ):jacquetGamma b*(X y*v)=
        radialDelta x*(rankTodaKernel (a 0) x y*radialGivental n b y):=by
      have low:=ih b hb y
      change jacquetGamma b*sphericalJacquet b (D y)=radialDelta y*radialGivental n b y at low
      have d0:=Complex.exp_ne_zero (rhoPair y)
      have dz:radialDelta y≠0:=d0
      let A:=((logUpperModulus y:ℝ):ℂ)*
        ((|(D y).val.det|:ℝ):ℂ)^(-godementLowerDetExponent a)*
        rootRectValue (fun i=>(Real.exp (y i))⁻¹) (fun j=>Real.exp (x j))*v
      have coef:A=radialDelta x*rankTodaKernel (a 0) x y*(radialDelta y)⁻¹:=godement_toda_weight a x y
      calc
        _=A*(jacquetGamma b*sphericalJacquet b (D y)):=by
          dsimp only [A,X,upperTorusKernel,D,b,r,expPositive];ring
        _=radialDelta x*(rankTodaKernel (a 0) x y*radialGivental n b y):=by
          rw [coef,low];field_simp
    change jacquetGamma a*sphericalJacquet a (positiveDiagonalGL r)=_
    rw [jacquetGamma_step]
    calc
      _=jacquetGamma b*((∏i:Fin n,Complex.Gammaℝ (godementNu a i))*sphericalJacquet a (positiveDiagonalGL r)):=by dsimp only [b];ring
      _=∫y:Fin n→ℝ,jacquetGamma b*(X y*v):=by rw [←group,integral_const_mul,integral_mul_const]
      _=∫y:Fin n→ℝ,radialDelta x*(rankTodaKernel (a 0) x y*radialGivental n b y):=
        integral_congr_ae (Filter.Eventually.of_forall point)
      _=_:=by rw [integral_const_mul];rfl

end TruthMines.Core.NumberTheory.Automorphic.RealWhittaker
end
#print axioms TruthMines.Core.NumberTheory.Automorphic.RealWhittaker.sphericalWhittaker_givental
