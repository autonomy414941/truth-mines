/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Global.RankinSelberg.WeightedSchwartzPair
public import TruthMines.Core.NumberTheory.Automorphic.Global.Whittaker.ArchimedeanRowChart
public import TruthMines.Core.NumberTheory.Automorphic.GodementJacquet.AdelicPoisson.LocalFinite

/-! # Compact last-row sections for the global Rankin--Selberg integral -/

@[expose] public noncomputable section
set_option autoImplicit false
open Matrix NumberField Set Filter Topology MeasureTheory
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.RepresentationTheory
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Automorphic.Whittaker
open TruthMines.Core.NumberTheory.Automorphic.GodementJacquet.AdelicPoisson
open scoped Classical Matrix Matrix.Norms.Operator ContDiff
namespace TruthMines.Core.NumberTheory.Automorphic.Global

variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
local notation "R" => ArchMatrixAlgebra (n+1) K
local notation "X" => ArchVector (Fin (n+1)) K

/-- The simultaneous native final-pivot row section at every infinite
place. Its inverse supplies the same translations used to remove the
last row before evaluating the common mirabolic factors. -/
def archMirabolicRowSection (r : X) : Rˣ :=
  (ContinuousMulEquiv.piUnits (M:=fun w : InfinitePlace K=>
    Matrix (Fin (n+1)) (Fin (n+1)) (Place.inf w).Completion)).symm
      (fun w=>lastPivotRowSection n (r w))

def archMirabolicRowDomain : Set X := {r|∀ w,r w (Fin.last n)≠0}

theorem isOpen_archMirabolicRowDomain : IsOpen (archMirabolicRowDomain (K:=K) (n:=n)) := by
  rw [show archMirabolicRowDomain (K:=K) (n:=n)=
    ⋂ w : InfinitePlace K,{r : X|r w (Fin.last n)≠0} from by
      ext r; simp [archMirabolicRowDomain]]
  exact isOpen_iInter_of_finite fun w=>
    isOpen_ne_fun ((continuous_apply (Fin.last n)).comp (continuous_apply w)) continuous_const

theorem archMirabolicRowSection_inf (r : X) (w : InfinitePlace K) :
    adelicGLEval (n+1) (.inf w) (archUnitEmbed (archMirabolicRowSection r))=
      lastPivotRowSection n (r w) := by
  rw [adelicGLEval_archUnitEmbed_inf,archMirabolicRowSection,ContinuousMulEquiv.apply_symm_apply]

theorem archMirabolicRowSection_lastRow (r : X)
    (hr : r∈archMirabolicRowDomain) (w : InfinitePlace K) :
    lastMatrixRow (adelicGLEval (n+1) (.inf w) (archUnitEmbed (archMirabolicRowSection r)))=r w := by
  rw [archMirabolicRowSection_inf]
  exact lastPivotRowSection_row (hr w)

theorem contDiffOn_archMirabolicRowSection_inv_val :
    ContDiffOn ℝ ∞ (fun r : X=>((archMirabolicRowSection r)⁻¹).val)
      archMirabolicRowDomain := by
  apply contDiffOn_pi.mpr
  intro w
  have h : ContDiffOn ℝ ∞ (fun r : X=>((lastPivotRowSection n (r w))⁻¹).val)
      archMirabolicRowDomain :=
    (contDiffOn_lastPivotRowSection_inv_val (F:=(Place.inf w).Completion) n).comp
      (contDiff_apply ℝ (fun v : InfinitePlace K=>Fin (n+1)→(Place.inf v).Completion) w).contDiffOn
      (fun r hr=>hr w)
  apply h.congr
  intro r _
  rfl

/-- A compact smooth bump on the genuine Archimedean last-row chart,
normalized at the identity row. -/
theorem exists_archMirabolicRowBump :
    ∃ φ : X→ℂ,ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
      tsupport φ⊆archMirabolicRowDomain ∧
      φ (fun w=>lastMatrixRow (1:PlaceGL (n+1) (.inf w)))=1 := by
  let e : X := fun w=>lastMatrixRow (1:PlaceGL (n+1) (.inf w))
  have he : e∈archMirabolicRowDomain := by
    intro w
    simp [e,lastMatrixRow]
  obtain ⟨τ,hτo,hτc,hτd,_,hτ1⟩ := exists_contDiff_tsupport_subset (n:=⊤)
    (isOpen_archMirabolicRowDomain.mem_nhds he)
  have hsub : Function.support (fun x : X=>(τ x:ℂ))⊆Function.support τ := by
    intro x hx
    exact fun hz=>hx (by simp [hz])
  refine ⟨fun x=>(τ x:ℂ),Complex.ofRealCLM.contDiff.comp hτd,
    hτc.of_isClosed_subset isClosed_closure (closure_mono hsub),
    (closure_mono hsub).trans hτo,by change (τ e:ℂ)=1; rw [hτ1]; norm_num⟩

variable (μ : Measure (normOneGL (n+1) K)) [μ.IsHaarMeasure]
variable (χ₁ χ₂ : Multiplicative ℝ→*Circle)
variable (S₁ S₂ : ClosedSubmodule ℂ (cuspHilbert μ))
variable (hS₁ : IsClosedInvariant (cuspHilbertAction μ (Nat.succ_pos n) χ₁) S₁)
variable (hS₂ : IsClosedInvariant (cuspHilbertAction μ (Nat.succ_pos n) χ₂) S₂)
local notation "ρ₁" => boundedConstituentAction χ₁ μ (Nat.succ_pos n) S₁ hS₁
local notation "ρ₂" => boundedConstituentAction χ₂ μ (Nat.succ_pos n) S₂ hS₂

set_option maxHeartbeats 500000 in
/-- At a finite exceptional place, a single compact-open row test
can be chosen in a chart whose row sections lie in both actual
local stabilizers of the fixed smooth cusp vectors. -/
theorem exists_finiteMirabolicRowTest
    (v : FinPlace K) (f₁ : boundedConstituent χ₁ μ S₁)
    (f₂ : boundedConstituent χ₂ μ S₂)
    (hf₁ : IsFinitePlaceSmoothBoundedCusp μ χ₁ S₁ hS₁ v f₁)
    (hf₂ : IsFinitePlaceSmoothBoundedCusp μ χ₂ S₂ hS₂ v f₂) :
    ∃ τ : FiniteVector (Fin (n+1)) v→ℂ,CompactLocallyConstant (.fin v) τ ∧
      τ (lastMatrixRow (1:FinitePlaceGL (n+1) v))=1 ∧
      (∀ x,τ x=0 ∨ τ x=1) ∧
      ∀ x,τ x≠0→∃ hx : x (Fin.last n)≠0,
        ρ₁ (placeGLEmbed (n+1) (.fin v) (lastRowSection (Fin.last n) ⟨x,hx⟩)) f₁=f₁ ∧
        ρ₂ (placeGLEmbed (n+1) (.fin v) (lastRowSection (Fin.last n) ⟨x,hx⟩)) f₂=f₂ := by
  let Y := FiniteVector (Fin (n+1)) v
  let o : Set Y := {x|x (Fin.last n)≠0}
  let e : Y := lastMatrixRow (1:FinitePlaceGL (n+1) v)
  have he : e∈o := by simp [e,o,lastMatrixRow]
  let E : o := ⟨e,he⟩
  have hE : lastRowSection (Fin.last n) E=1 := by
    apply Units.ext
    ext i j
    change ((Matrix.updateRow 1 (Fin.last n) e).submatrix
      (Equiv.swap (Fin.last n) (Fin.last n)) id) i j=_
    by_cases hi : i=Fin.last n
    · subst i; simp [e,lastMatrixRow,Matrix.updateRow_apply]
    · simp [Matrix.updateRow_apply,hi]
  have hcontinuous : ContinuousAt (lastRowSection (F:=(Place.fin v).Completion) (Fin.last n)) E :=
    (continuous_lastRowSection (F:=(Place.fin v).Completion) (Fin.last n)).continuousAt
  have hT : Tendsto (lastRowSection (Fin.last n)) (𝓝 E) (𝓝 (1:FinitePlaceGL (n+1) v)) := by
    change Tendsto (lastRowSection (Fin.last n)) (𝓝 E) (𝓝 (lastRowSection (Fin.last n) E)) at hcontinuous
    rwa [hE] at hcontinuous
  have hs : ∀ᶠ x : o in 𝓝 E,
      ρ₁ (placeGLEmbed (n+1) (.fin v) (lastRowSection (Fin.last n) x)) f₁=f₁ ∧
      ρ₂ (placeGLEmbed (n+1) (.fin v) (lastRowSection (Fin.last n) x)) f₂=f₂ :=
    hT.eventually (Filter.Eventually.and hf₁ hf₂)
  have ho : IsOpen o := isOpen_ne_fun (continuous_apply _) continuous_const
  have hb : ∀ᶠ x : Y in 𝓝 e,∃ hx : x (Fin.last n)≠0,
      ρ₁ (placeGLEmbed (n+1) (.fin v) (lastRowSection (Fin.last n) ⟨x,hx⟩)) f₁=f₁ ∧
      ρ₂ (placeGLEmbed (n+1) (.fin v) (lastRowSection (Fin.last n) ⟨x,hx⟩)) f₂=f₂ := by
    rw [←ho.isOpenEmbedding_subtypeVal.map_nhds_eq E]
    exact hs.mono fun x hx=>⟨x.property,hx⟩
  obtain ⟨ε,hε,hεsub⟩ := Metric.mem_nhds_iff.mp hb
  let C := Metric.closedBall e (ε/2)
  have hC : IsCompact C := isCompact_closedBall _ _
  have hCo : IsOpen C := by
    change IsOpen (Metric.closedBall e (ε/2))
    rw [closedBall_pi e (half_pos hε).le]
    exact isOpen_set_pi Set.finite_univ (fun i _=>
      IsUltrametricDist.isOpen_closedBall (e i) (half_pos hε).ne')
  have heC : e∈C := Metric.mem_closedBall_self (half_pos hε).le
  have hCs : C⊆Metric.ball e ε := Metric.closedBall_subset_ball (half_lt_self hε)
  let τ : Y→ℂ := C.indicator (fun _=>1)
  refine ⟨τ,⟨?_,HasCompactSupport.of_support_subset_isCompact hC support_indicator_subset⟩,
    indicator_of_mem heC _,fun x=>?_,fun x hx=>?_⟩
  · rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    by_cases hx : x∈C
    · filter_upwards [hCo.mem_nhds hx] with y hy
      simp [τ,hx,hy]
    · filter_upwards [hC.isClosed.isOpen_compl.mem_nhds hx] with y hy
      simp [τ,hx,show y∉C from hy]
  · by_cases hx : x∈C
    · exact Or.inr (indicator_of_mem hx _)
    · exact Or.inl (indicator_of_notMem hx _)
  · have hxC : x∈C := by
      by_contra h
      exact hx (indicator_of_notMem h _)
    exact hεsub (hCs hxC)

end TruthMines.Core.NumberTheory.Automorphic.Global
end
