module

public import TruthMines.Results.VacuumBlackLensNonexistence.Reduction.OrbitManifold.RegularGramAxial
public import TruthMines.Results.VacuumBlackLensNonexistence.Reduction.OrbitManifold.VacuumCircularity
public import TruthMines.Results.VacuumBlackLensNonexistence.OrbitSpace.RegularGramTransportAlgebra
public import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Actual Killing-Gram derivative in the orthogonal distribution

The three Killing covectors of an actual regular exterior point
admit dual tests by nondegeneracy of the ambient Lorentzian form.
This is distinct from invertibility of the orbit Gram. Combining
the singular-valid five-form evaluation and the intrinsic Killing
equation gives the true determinant transport law along orthogonal
curves.
-/

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace TruthMines.Results.VacuumBlackLensNonexistence.Reduction.OrbitManifold

open Bundle Set
open scoped Classical Manifold ContDiff Matrix BigOperators
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumBlackLensNonexistence
open TruthMines.Results.VacuumBlackLensNonexistence.Reduction

noncomputable section

/-- Actual dual test vectors for the three independent Killing covectors,
whether or not the orbit Gram is invertible. -/
theorem regular_killing_covector_dual (S:SmoothVacuumBlackHoleExterior)
    {p:S.M} (hp:p∈regularExterior S):
    ∃e:Fin 3→TangentSpace IC₅ p,∀i j,
      S.g.form p (killingFieldM S i p) (e j)=if i=j then 1 else 0:=by
  let V:=TangentSpace IC₅ p
  let K:=fun i:Fin 3=>killingFieldM S i p
  have hK:LinearIndependent ℝ K:=by
    convert regular_killing_linearIndependent S hp using 1
    funext i;fin_cases i <;> rfl
  let L:=Fintype.linearCombination ℝ K
  have hL:Function.Injective L:=hK.fintypeLinearCombination_injective
  let B : V→ₗ[ℝ] Module.Dual ℝ V :=
    { toFun := fun u=>(S.g.form p u).toLinearMap
      map_add' := fun u v=>by ext w;simp [map_add]
      map_smul' := fun a u=>by ext w;simp [map_smul] }
  have hB:Function.Injective B:=by
    intro x y heq
    apply S.g.toPseudoRiemannianMetric.eq_of_form_eq
    intro z
    exact DFunLike.congr_fun heq z
  have hBs:Function.Surjective B:=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (Module.dual_finrank_eq ℝ V).symm).mp hB
  have he (j:Fin 3):∃u:V,∀i:Fin 3,S.g.form p (K i) u=if i=j then 1 else 0:=by
    obtain ⟨a,ha⟩:=LinearMap.dualMap_surjective_of_injective hL (LinearMap.proj j)
    obtain ⟨u,hu⟩:=hBs a
    refine ⟨u,fun i=>?_⟩
    have h:=DFunLike.congr_fun ha (Pi.single i (1:ℝ))
    rw [LinearMap.dualMap_apply,Fintype.linearCombination_apply_single,one_smul] at h
    rw [←hu] at h
    change S.g.form p u (K i)= (Pi.single i (1:ℝ)) j at h
    rw [S.g.symmetric]
    simpa [Pi.single_apply,eq_comm] using h
  choose e he using he
  exact ⟨e,he⟩

private theorem killing_covariant_skew (S:SmoothVacuumBlackHoleExterior)
    (D:CovariantDerivative IC₅ Coord5 (TangentSpace IC₅:S.M→Type _))
    (hmet:S.g.toPseudoRiemannianMetric.Compatible D)(ht:D.torsion=0)
    (i:Fin 3)(p:S.M)(u v:TangentSpace IC₅ p):
    S.g.form p (D (killingFieldM S i) p u) v=
      -S.g.form p (D (killingFieldM S i) p v) u:=by
  have h: S.g.toPseudoRiemannianMetric.deformation D (killingFieldM S i) p=0:=
    ((S.g.toPseudoRiemannianMetric.isIntrinsicKillingOn_iff_deformation D hmet ht
      (killingFieldM S i) univ (fun p _=>(killingFieldM_smooth S i p).mdifferentiableAt (by simp))).mp
      (killingFieldM_killing S i)) p (mem_univ _)
  have hh:=DFunLike.congr_fun (DFunLike.congr_fun h u) v
  change S.g.form p (D (killingFieldM S i) p u) v+
    S.g.form p (D (killingFieldM S i) p v) u=0 at hh
  linarith

/-- Orthogonal vectors annihilate the actual covariant Killing
two-form at each regular exterior point. No det-G premise is needed. -/
theorem regular_killing_covariant_annihilator (S:SmoothVacuumBlackHoleExterior)
    (D:CovariantDerivative IC₅ Coord5 (TangentSpace IC₅:S.M→Type _))
    (hmet:S.g.toPseudoRiemannianMetric.Compatible D)(ht:D.torsion=0)
    {p:S.M}(hp:p∈regularExterior S)(i:Fin 3)(u v:TangentSpace IC₅ p)
    (hu:∀j,S.g.form p (killingFieldM S j p) u=0)
    (hv:∀j,S.g.form p (killingFieldM S j p) v=0):
    S.g.form p (D (killingFieldM S i) p u) v=0:=by
  obtain ⟨e,he⟩:=regular_killing_covector_dual S hp
  let κ:=fun j x=>S.g.form p (killingFieldM S j p) x
  let F:=fun x y=>S.g.form p (D (killingFieldM S i) p x) y
  have H:=OrbitSpace.dual_frame_wedge5_eq κ F e u v he hu hv
    (killing_covariant_skew S D hmet ht i p v u)
  have H0:=exterior_circularity_fiveForm_zero S D hmet ht i hp.1
    ![e 0,e 1,e 2,u,v]
  change OrbitSpace.wedge5 (κ 0) (κ 1) (κ 2) F ![e 0,e 1,e 2,u,v]=0 at H0
  rw [H0] at H
  change F u v=0
  linarith

/-- A genuine entrywise directional derivative of the native Killing
Gram; circularity gives right multiplication using dual test vectors
to the three ambient covectors. -/
theorem regular_killingGram_directional_transport (S:SmoothVacuumBlackHoleExterior)
    (D:CovariantDerivative IC₅ Coord5 (TangentSpace IC₅:S.M→Type _))
    (hmet:S.g.toPseudoRiemannianMetric.Compatible D)(ht:D.torsion=0)
    {p:S.M}(hp:p∈regularExterior S)(w:TangentSpace IC₅ p)
    (hw:∀j,S.g.form p (killingFieldM S j p) w=0)
    (e:Fin 3→TangentSpace IC₅ p)
    (he:∀i j,S.g.form p (killingFieldM S i p) (e j)=if i=j then 1 else 0):
    let A:=Matrix.of (fun j i:Fin 3=>2*S.g.form p (D (killingFieldM S i) p w) (e j))
    ∀ l i, mfderiv IC₅ 𝓘(ℝ,ℝ) (fun q=>S.killingGram q l i) p w=(S.killingGram p*A) l i:=by
  intro A l i
  let K:=fun j=>killingFieldM S j p
  let B:=fun j=>S.g.form p (K j)
  let F:=S.g.form p (D (killingFieldM S i) p w)
  have hG(j k:Fin 3):S.killingGram p j k=B j (K k):=by
    fin_cases j <;> fin_cases k <;> rfl
  have hPair:(fun q=>S.killingGram q l i)= S.g.toPseudoRiemannianMetric.pairField
      (killingFieldM S l) (killingFieldM S i):=by
    funext q
    fin_cases l <;> fin_cases i <;> rfl
  rw [hPair,hmet p (killingFieldM S l) (killingFieldM S i)
    ((killingFieldM_smooth S l p).mdifferentiableAt (by simp))
    ((killingFieldM_smooth S i p).mdifferentiableAt (by simp)) w,
    killing_covariant_skew S D hmet ht l p w (K i)]
  have hcomm:D (killingFieldM S l) p (K i)=D (killingFieldM S i) p (K l):=
    killing_comm_covariant S D ht i l p
  rw [hcomm,←killing_covariant_skew S D hmet ht i p w (K l)]
  let r:=K l-∑j:Fin 3,B j (K l) • e j
  have hr(k:Fin 3):B k r=0:=by
    simp only [r,map_sub,map_sum,map_smul,smul_eq_mul,sub_eq_zero]
    simp_rw [show ∀ j,B k (e j)=if k=j then 1 else 0 from he k]
    rw [Fin.sum_univ_three]
    fin_cases k <;> simp
  have H: F r=0:=regular_killing_covariant_annihilator S D hmet ht hp i w r hw hr
  have Hsum:F (K l)=∑j:Fin 3,B j (K l)*F (e j):=by
    simpa only [r,map_sub,map_sum,map_smul,smul_eq_mul,sub_eq_zero] using H
  change F (K l)+F (K l)=(S.killingGram p*A) l i
  rw [Hsum]
  simp only [Matrix.mul_apply,Matrix.of_apply,A,hG]
  simp_rw [show ∀j,B l (K j)=B j (K l) from fun j=>S.g.symmetric p _ _]
  rw [Fin.sum_univ_three,Fin.sum_univ_three]
  ring

end
end TruthMines.Results.VacuumBlackLensNonexistence.Reduction.OrbitManifold
