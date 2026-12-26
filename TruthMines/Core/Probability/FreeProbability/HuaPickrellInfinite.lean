/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Probability.FreeProbability.HuaPickrell
public import Mathlib.Probability.Kernel.IonescuTulcea.Traj

/-! # Infinite real Hua–Pickrell probability measure

The genuine finite Hermitian laws determine a probability measure on the
countable product space of infinite complex matrices. Regular conditional
laws and Ionescu–Tulcea construct a trajectory of finite matrices;
successive corners agree almost surely. Its entrywise realization is
Hermitian almost surely, has the required law at every finite corner,
and is the unique probability measure with those corner laws.

Reference: Borodin–Olshanski, *Infinite random matrices and ergodic
measures*, Proposition 3.1 and the ensuing infinite Hua–Pickrell measure
construction (real parameter s > -1/2).
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open MeasureTheory MeasureTheory.Measure Real Complex Set Finset Matrix
open scoped ENNReal Real NNReal
namespace TruthMines.Core.Probability.GaussianSpectral

open ProbabilityTheory ProbabilityTheory.Kernel Preorder

private theorem map_compProd_comap_pair {X Y Z : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    (μ : Measure X) [IsProbabilityMeasure μ] (κ : Kernel Y Z) [IsMarkovKernel κ]
    (f : X→Y) (hf : Measurable f) :
    (μ ⊗ₘ κ.comap f hf).map (fun p : X×Z=>(f p.1,p.2))=(μ.map f) ⊗ₘ κ := by
  have hfm : Measurable (fun p : X×Z=>(f p.1,p.2)) :=
    (hf.comp measurable_fst).prodMk measurable_snd
  haveI : IsProbabilityMeasure ((μ ⊗ₘ κ.comap f hf).map (fun p : X×Z=>(f p.1,p.2))) :=
    by infer_instance
  haveI : IsProbabilityMeasure (μ.map f) := by infer_instance
  apply Measure.ext_prod
  intro S T hS hT
  rw [Measure.map_apply hfm (hS.prod hT)]
  change (μ ⊗ₘ κ.comap f hf) ((f ⁻¹' S) ×ˢ T)=(μ.map f ⊗ₘ κ) (S×ˢ T)
  rw [Measure.compProd_apply_prod (hf hS) hT,Measure.compProd_apply_prod hS hT,
    setLIntegral_map hS (κ.measurable_coe hT) hf]
  rfl

/-- Ambient space of finite Hermitian matrices, supported on the Hermitian
locus by the probability laws above. -/
abbrev HuaSpace (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

instance instHuaSpaceStandardBorel (n : ℕ) : StandardBorelSpace (HuaSpace n) := by
  change StandardBorelSpace (Fin n→Fin n→ℂ)
  infer_instance

/-- Regular conditional law of the larger matrix given its preceding principal corner. -/
def huaConditional (s : ℝ) (hs : -(1/2:ℝ)<s) (n : ℕ) :
    Kernel (HuaSpace n) (HuaSpace (n+1)) := by
  letI := huaPickrellLaw_probability s hs (n+1)
  exact condDistrib id (principalCorner (n:=n)) (huaPickrellLaw s (n+1))

instance huaConditional_markov (s : ℝ) (hs : -(1/2:ℝ)<s) (n : ℕ) :
    IsMarkovKernel (huaConditional s hs n) := by
  unfold huaConditional
  infer_instance

/-- The last matrix in a finite history. -/
def huaHistoryEval (n : ℕ) (x : ∀ i : Finset.Iic n,HuaSpace i) : HuaSpace n :=
  x ⟨n,Finset.mem_Iic.mpr le_rfl⟩

theorem measurable_huaHistoryEval (n : ℕ) : Measurable (huaHistoryEval n) :=
  measurable_pi_apply _

/-- Transition law depending on the preceding principal corner. -/
def huaTransition (s : ℝ) (hs : -(1/2:ℝ)<s) (n : ℕ) :
    Kernel (∀ i : Finset.Iic n,HuaSpace i) (HuaSpace (n+1)) :=
  (huaConditional s hs n).comap (huaHistoryEval n) (measurable_huaHistoryEval n)

instance huaTransition_markov (s : ℝ) (hs : -(1/2:ℝ)<s) (n : ℕ) :
    IsMarkovKernel (huaTransition s hs n) := by
  unfold huaTransition
  infer_instance

/-- The Ionescu–Tulcea law of the full sequence of finite matrices. -/
def huaTrajectory (s : ℝ) (hs : -(1/2:ℝ)<s) : Measure (∀ n,HuaSpace n) :=
  trajMeasure (huaPickrellLaw s 0) (huaTransition s hs)

instance huaTrajectory_probability (s : ℝ) (hs : -(1/2:ℝ)<s) :
    IsProbabilityMeasure (huaTrajectory s hs) := by
  letI := huaPickrellLaw_probability s hs 0
  unfold huaTrajectory
  infer_instance

private theorem huaConditional_joint (s : ℝ) (hs : -(1/2:ℝ)<s) (n : ℕ) :
    (huaPickrellLaw s n) ⊗ₘ huaConditional s hs n=
      (huaPickrellLaw s (n+1)).map (fun H=>(principalCorner H,H)) := by
  letI := huaPickrellLaw_probability s hs (n+1)
  rw [← huaPickrellLaw_corner s hs n]
  exact compProd_map_condDistrib (measurable_principalCorner n).aemeasurable measurable_id.aemeasurable

private theorem huaTrajectory_joint_of_marginal (s : ℝ) (hs : -(1/2:ℝ)<s) (n : ℕ)
    (h : (huaTrajectory s hs).map (fun x=>x n)=huaPickrellLaw s n) :
    (huaTrajectory s hs).map (fun x=>(x n,x (n+1)))=
      (huaPickrellLaw s (n+1)).map (fun H=>(principalCorner H,H)) := by
  letI := huaPickrellLaw_probability s hs 0
  let T := huaTrajectory s hs
  let τ : Measure (∀ i : Finset.Iic n,HuaSpace i) := T.map (frestrictLe n)
  let e := huaHistoryEval n
  have he : Measurable e := measurable_huaHistoryEval n
  haveI : IsProbabilityMeasure τ :=
    by unfold τ; infer_instance
  have hτ : τ.map e=huaPickrellLaw s n := by
    rw [show τ=T.map (frestrictLe n) by rfl,Measure.map_map he (measurable_frestrictLe n)]
    exact h
  have hh : τ ⊗ₘ huaTransition s hs n=T.map (fun x=>(frestrictLe n x,x (n+1))) :=
    map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure (μ₀:=huaPickrellLaw s 0)
      (κ:=huaTransition s hs) (a:=n)
  let f : (∀ i : Finset.Iic n,HuaSpace i)×HuaSpace (n+1)→HuaSpace n×HuaSpace (n+1) :=
    fun p=>(e p.1,p.2)
  have hf : Measurable f := (he.comp measurable_fst).prodMk measurable_snd
  have hG : Measurable (fun x : ∀ n,HuaSpace n=>(frestrictLe n x,x (n+1))) :=
    (measurable_frestrictLe n).prodMk (measurable_pi_apply _)
  calc
    _=(T.map (fun x=>(frestrictLe n x,x (n+1)))).map f := by
      rw [Measure.map_map hf hG]
      rfl
    _=(τ ⊗ₘ huaTransition s hs n).map f := by rw [hh]
    _=(τ.map e) ⊗ₘ huaConditional s hs n :=
      map_compProd_comap_pair τ (huaConditional s hs n) e he
    _=_ := by rw [hτ,huaConditional_joint s hs n]

private theorem huaTrajectory_marginal (s : ℝ) (hs : -(1/2:ℝ)<s) (n : ℕ) :
    (huaTrajectory s hs).map (fun x=>x n)=huaPickrellLaw s n := by
  induction n with
  | zero =>
    letI := huaPickrellLaw_probability s hs 0
    haveI : IsProbabilityMeasure ((huaTrajectory s hs).map (fun x=>x 0)) :=
      by infer_instance
    ext S hS
    by_cases h : S=∅
    · simp [h]
    · obtain ⟨a,ha⟩ := Set.nonempty_iff_ne_empty.mpr h
      have hU : S=univ := by
        ext b
        have hb : b=a := by ext i; exact Fin.elim0 i
        simp [hb,ha]
      simp [hU]
  | succ n ih =>
    have h := huaTrajectory_joint_of_marginal s hs n ih
    have h' := congrArg (Measure.map (Prod.snd : HuaSpace n×HuaSpace (n+1)→HuaSpace (n+1))) h
    rw [Measure.map_map measurable_snd ((measurable_pi_apply n).prodMk (measurable_pi_apply (n+1))),
      Measure.map_map measurable_snd (show Measurable (fun H : HuaSpace (n+1)=>(principalCorner H,H)) from
        (measurable_principalCorner n).prodMk measurable_id)] at h'
    exact h'.trans Measure.map_id

private theorem huaTrajectory_ae_corner (s : ℝ) (hs : -(1/2:ℝ)<s) (n : ℕ) :
    ∀ᵐ x ∂huaTrajectory s hs, principalCorner (x (n+1))=x n := by
  let p : HuaSpace n×HuaSpace (n+1) → Prop := fun t=>principalCorner t.2=t.1
  have hp : MeasurableSet {t | p t} :=
    measurableSet_eq_fun ((measurable_principalCorner n).comp measurable_snd) measurable_fst
  have hmap := huaTrajectory_joint_of_marginal s hs n (huaTrajectory_marginal s hs n)
  have hp' : ∀ᵐ t ∂(huaPickrellLaw s (n+1)).map (fun H=>(principalCorner H,H)),p t := by
    rw [ae_map_iff (show Measurable (fun H : HuaSpace (n+1)=>(principalCorner H,H)) from
        (measurable_principalCorner n).prodMk measurable_id).aemeasurable hp]
    exact Filter.Eventually.of_forall fun _=>rfl
  rw [← hmap,ae_map_iff ((measurable_pi_apply n).prodMk (measurable_pi_apply (n+1))).aemeasurable hp] at hp'
  exact hp'

private theorem huaTrajectory_ae_all_corners (s : ℝ) (hs : -(1/2:ℝ)<s) :
    ∀ᵐ x ∂huaTrajectory s hs,∀ n,principalCorner (x (n+1))=x n := by
  rw [ae_all_iff]
  exact huaTrajectory_ae_corner s hs


private theorem compatible_corners (x : ∀ n,HuaSpace n)
    (hx : ∀ n,principalCorner (x (n+1))=x n) (m n : ℕ) (h : m≤n) :
    principalCornerTo h (x n)=x m := by
  induction n generalizing m with
  | zero =>
    have hm : m=0 := by omega
    subst m
    ext i j
    rfl
  | succ n ih =>
    by_cases hm : m=n+1
    · subst m
      ext i j
      rfl
    · have hn : m≤n := by omega
      have he : principalCornerTo h=principalCornerTo hn ∘ principalCorner (n:=n) := by
        funext H
        ext i j
        rfl
      rw [he,Function.comp_apply,hx n,ih m hn]

/-- The principal corner of an infinite matrix, on its native countable
product measurable space. -/
def infinitePrincipalCorner (n : ℕ) (H : Matrix ℕ ℕ ℂ) : HuaSpace n :=
  H.submatrix Fin.val Fin.val

theorem measurable_infinitePrincipalCorner (n : ℕ) :
    Measurable (infinitePrincipalCorner n) := by
  unfold infinitePrincipalCorner Matrix.submatrix
  fun_prop

/-- Entrywise realization of the matrix sequence, using the smallest corner containing each entry. -/
def matrixOfCorners (x : ∀ n,HuaSpace n) : Matrix ℕ ℕ ℂ :=
  fun i j=>x (max i j+1) ⟨i,by omega⟩ ⟨j,by omega⟩

private theorem measurable_matrixOfCorners : Measurable matrixOfCorners := by
  unfold matrixOfCorners
  apply Measurable.of_eval
  intro i
  apply Measurable.of_eval
  intro j
  exact (measurable_pi_apply _).comp ((measurable_pi_apply _).comp (measurable_pi_apply _))

private theorem matrixOfCorners_corner (x : ∀ n,HuaSpace n)
    (hx : ∀ n,principalCorner (x (n+1))=x n) (n : ℕ) :
    infinitePrincipalCorner n (matrixOfCorners x)=x n := by
  ext i j
  have h : max i.val j.val+1≤n := by
    have hi := i.isLt
    have hj := j.isLt
    omega
  have e := congrFun (congrFun (compatible_corners x hx _ n h)
    (⟨i.val,by omega⟩ : Fin (max i.val j.val+1))) (⟨j.val,by omega⟩ : Fin (max i.val j.val+1))
  exact e.symm

/-- The real Hua–Pickrell probability measure on infinite Hermitian matrices,
obtained by the genuine Ionescu–Tulcea extension of the finite laws. -/
def infiniteHuaPickrellLaw (s : ℝ) (hs : -(1/2:ℝ)<s) : Measure (Matrix ℕ ℕ ℂ) :=
  (huaTrajectory s hs).map matrixOfCorners

theorem infiniteHuaPickrellLaw_probability (s : ℝ) (hs : -(1/2:ℝ)<s) :
    IsProbabilityMeasure (infiniteHuaPickrellLaw s hs) := by
  unfold infiniteHuaPickrellLaw
  infer_instance

theorem infiniteHuaPickrellLaw_corner (s : ℝ) (hs : -(1/2:ℝ)<s) (n : ℕ) :
    (infiniteHuaPickrellLaw s hs).map (infinitePrincipalCorner n)=huaPickrellLaw s n := by
  rw [infiniteHuaPickrellLaw,Measure.map_map (measurable_infinitePrincipalCorner n) measurable_matrixOfCorners]
  have h : infinitePrincipalCorner n ∘ matrixOfCorners =ᵐ[huaTrajectory s hs] (fun x=>x n) :=
    (huaTrajectory_ae_all_corners s hs).mono fun x hx=>matrixOfCorners_corner x hx n
  rw [Measure.map_congr h,huaTrajectory_marginal s hs n]

theorem huaPickrellLaw_ae_hermitian (s : ℝ) (n : ℕ) : ∀ᵐ H ∂huaPickrellLaw s n,H.IsHermitian := by
  apply Measure.ae_smul_measure
  exact (withDensity_absolutelyContinuous _ _).ae_le (hermitianVolume_ae_hermitian n)

private theorem measurableSet_huaHermitian (n : ℕ) : MeasurableSet {H : HuaSpace n | H.IsHermitian} := by
  change MeasurableSet {H : HuaSpace n | Hᴴ=H}
  apply measurableSet_eq_fun _ measurable_id
  unfold Matrix.conjTranspose Matrix.transpose
  fun_prop

theorem infiniteHuaPickrellLaw_ae_hermitian (s : ℝ) (hs : -(1/2:ℝ)<s) :
    ∀ᵐ H ∂infiniteHuaPickrellLaw s hs,H.IsHermitian := by
  have h (n : ℕ) : ∀ᵐ H ∂infiniteHuaPickrellLaw s hs,(infinitePrincipalCorner n H).IsHermitian := by
    rw [← ae_map_iff (measurable_infinitePrincipalCorner n).aemeasurable (measurableSet_huaHermitian n),
      infiniteHuaPickrellLaw_corner s hs n]
    exact huaPickrellLaw_ae_hermitian s n
  filter_upwards [ae_all_iff.mpr h] with H hH
  ext i j
  have he := congrFun (congrFun (hH (max i j+1))
    (⟨i,by omega⟩ : Fin (max i j+1))) (⟨j,by omega⟩ : Fin (max i j+1))
  exact he

private def huaCylinder : Set (Set (Matrix ℕ ℕ ℂ)) :=
  {S | ∃ (n : ℕ) (T : Set (HuaSpace n)),MeasurableSet T ∧ S=(infinitePrincipalCorner n)⁻¹' T}

private theorem infinitePrincipalCorner_restrict {m n : ℕ} (h : m≤n) :
    principalCornerTo h ∘ infinitePrincipalCorner n=infinitePrincipalCorner m := rfl

private theorem isPiSystem_huaCylinder : IsPiSystem huaCylinder := by
  rintro S ⟨m,U,hU,rfl⟩ T ⟨n,V,hV,rfl⟩ _
  let k := max m n
  have hm : m≤k := le_max_left _ _
  have hn : n≤k := le_max_right _ _
  refine ⟨k,(principalCornerTo hm)⁻¹' U ∩ (principalCornerTo hn)⁻¹' V,
    ((measurable_principalCornerTo hm) hU).inter ((measurable_principalCornerTo hn) hV),?_⟩
  rw [Set.preimage_inter,← Set.preimage_comp,← Set.preimage_comp,infinitePrincipalCorner_restrict,
    infinitePrincipalCorner_restrict]

private theorem generateFrom_huaCylinder :
    (inferInstance : MeasurableSpace (Matrix ℕ ℕ ℂ))=MeasurableSpace.generateFrom huaCylinder := by
  apply le_antisymm
  · have hId : @Measurable (Matrix ℕ ℕ ℂ) (Matrix ℕ ℕ ℂ)
        (MeasurableSpace.generateFrom huaCylinder) inferInstance id := by
      refine @Measurable.of_eval_matrix ℕ ℕ ℂ inferInstance (Matrix ℕ ℕ ℂ)
        (MeasurableSpace.generateFrom huaCylinder) id ?_
      intro i j
      let n := max i j+1
      have hc : @Measurable (Matrix ℕ ℕ ℂ) (HuaSpace n)
          (MeasurableSpace.generateFrom huaCylinder) inferInstance (infinitePrincipalCorner n) := by
        intro S hS
        exact MeasurableSpace.measurableSet_generateFrom ⟨n,S,hS,rfl⟩
      exact (measurable_pi_apply (⟨j,by dsimp [n]; omega⟩ : Fin n)).comp
        ((measurable_pi_apply (⟨i,by dsimp [n]; omega⟩ : Fin n)).comp hc)
    exact fun _ hS=>hId hS
  · apply MeasurableSpace.generateFrom_le
    rintro _ ⟨n,S,hS,rfl⟩
    exact measurable_infinitePrincipalCorner n hS

/-- The infinite measure is uniquely determined by the full family of
principal-corner distributions. -/
theorem infiniteHuaPickrellLaw_unique (s : ℝ) (hs : -(1/2:ℝ)<s)
    (μ : Measure (Matrix ℕ ℕ ℂ)) [IsProbabilityMeasure μ]
    (hμ : ∀ n,μ.map (infinitePrincipalCorner n)=huaPickrellLaw s n) :
    μ=infiniteHuaPickrellLaw s hs := by
  refine Measure.ext_of_generateFrom_of_iUnion huaCylinder (fun _=>univ)
    generateFrom_huaCylinder isPiSystem_huaCylinder (Set.iUnion_const Set.univ) ?_ ?_ ?_
  · intro _
    exact ⟨0,univ,MeasurableSet.univ,Set.preimage_univ.symm⟩
  · intro _
    exact measure_ne_top _ _
  · rintro S ⟨n,T,hT,rfl⟩
    rw [← Measure.map_apply (measurable_infinitePrincipalCorner n) hT,
      ← Measure.map_apply (measurable_infinitePrincipalCorner n) hT,hμ n,
      infiniteHuaPickrellLaw_corner s hs n]

end TruthMines.Core.Probability.GaussianSpectral
