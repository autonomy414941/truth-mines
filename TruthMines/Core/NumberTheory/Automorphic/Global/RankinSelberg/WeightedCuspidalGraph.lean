/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Global.RankinSelberg.WeightedHeightComparison
public import TruthMines.Core.NumberTheory.Automorphic.Global.Whittaker.BoundedCuspidalOrbit
public import Mathlib.Analysis.Normed.Lp.lpSpace

/-! # Complete spaces of weighted rapid cuspidal vectors -/

@[expose] public noncomputable section
set_option autoImplicit false
open Matrix NumberField Set Filter Topology MeasureTheory
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.RepresentationTheory
open scoped Classical ENNReal BoundedContinuousFunction
namespace TruthMines.Core.NumberTheory.Automorphic.Global

variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
local notation "G" => AdelicGL (n+1) K
local notation "G₁" => normOneGL (n+1) K
local notation "L" => lp (fun _ : normOneGL (n+1) K=>ℂ) ∞
local notation "H" => multiplicativeQuotientHeight

/-- Vanishing weighted tails on the genuine norm-one group,
using its left-rational-invariant arithmetic height. -/
def weightedTail (z : L) : Prop :=
  ∀ ε : ℝ,0<ε→∃ R : ℝ,∀ g : G₁,R<H g.val→‖z g‖≤ε

theorem weightedTail_zero : weightedTail (0:L) := by
  intro ε hε
  exact ⟨0,fun _ _=>by simpa using hε.le⟩

theorem weightedTail_add {x y : L} (hx : weightedTail x) (hy : weightedTail y) :
    weightedTail (x+y) := by
  intro ε hε
  obtain ⟨R,hR⟩ := hx (ε/2) (half_pos hε)
  obtain ⟨S,hS⟩ := hy (ε/2) (half_pos hε)
  refine ⟨max R S,fun g hg=>?_⟩
  change ‖x g+y g‖≤ε
  exact (norm_add_le _ _).trans (by
    have h₁ := hR g ((le_max_left R S).trans_lt hg)
    have h₂ := hS g ((le_max_right R S).trans_lt hg)
    linarith)

theorem weightedTail_smul {x : L} (hx : weightedTail x) (a : ℂ) :
    weightedTail (a • x) := by
  intro ε hε
  by_cases ha : a=0
  · simpa [ha] using weightedTail_zero (K:=K) (n:=n) ε hε
  · have hna : 0<‖a‖ := norm_pos_iff.mpr ha
    obtain ⟨R,hR⟩ := hx (ε/‖a‖) (div_pos hε hna)
    refine ⟨R,fun g hg=>?_⟩
    change ‖a • x g‖≤ε
    rw [norm_smul]
    calc
      _ ≤ ‖a‖*(ε/‖a‖) := mul_le_mul_of_nonneg_left (hR g hg) hna.le
      _ = ε := by rw [mul_comm,div_mul_cancel₀ _ hna.ne']

theorem isClosed_weightedTail : IsClosed {z : L | weightedTail z} := by
  apply isClosed_of_closure_subset
  intro z hz ε hε
  obtain ⟨y,hy,hd⟩ := Metric.mem_closure_iff.mp hz (ε/2) (half_pos hε)
  have hdy : ‖z-y‖<ε/2 := by simpa only [dist_eq_norm,norm_sub_rev] using hd
  obtain ⟨R,hR⟩ := hy (ε/2) (half_pos hε)
  refine ⟨R,fun g hg=>?_⟩
  have hsub : ‖z g-y g‖≤‖z-y‖ := lp.norm_apply_le_norm ENNReal.top_ne_zero (z-y) g
  calc
    ‖z g‖ = ‖(z g-y g)+y g‖ := by rw [sub_add_cancel]
    _ ≤ ‖z g-y g‖+‖y g‖ := norm_add_le _ _
    _ ≤ ε := by linarith [hsub,hR g hg]

variable (μ : Measure (normOneGL (n+1) K)) [μ.IsHaarMeasure]
variable (χ : Multiplicative ℝ→*Circle) (S : ClosedSubmodule ℂ (cuspHilbert μ))
local notation "B" => boundedConstituent χ μ S

/-- The literal weighted evaluation of the actual bounded cuspidal
representative, not an arbitrary fibration of coefficient functions. -/
def weightedCuspEval (k : ℕ) (f : B) (g : G₁) : ℂ :=
  ((H g.val)^k:ℝ) • f.val.val g.val

theorem continuous_weightedCuspEval (k : ℕ) (g : G₁) :
    Continuous (fun f : B=>weightedCuspEval μ χ S k f g) := by
  have he : Continuous (fun f : B=>f.val.val g.val) :=
    (BoundedContinuousFunction.evalCLM (β:=ℂ) ℂ g.val).continuous.comp
      (continuous_subtype_val.comp continuous_subtype_val)
  exact (continuous_const : Continuous (fun _ : B=>((H g.val)^k:ℝ))).smul he

theorem norm_weightedCuspEval (k : ℕ) (f : B) (g : G₁) :
    ‖weightedCuspEval μ χ S k f g‖=H g.val^k*‖f.val.val g.val‖ := by
  rw [weightedCuspEval,norm_smul,Real.norm_of_nonneg]
  exact pow_nonneg (zero_le_one.trans (one_le_multiplicativeQuotientHeight _)) _

/-- The graph of weighted evaluation, with the vanishing-tail
condition needed for strong continuity of translations. -/
def weightedCuspGraphSubmodule (k : ℕ) : Submodule ℂ (B×L) where
  carrier := {p | weightedTail p.2 ∧ ∀ g,p.2 g=weightedCuspEval μ χ S k p.1 g}
  zero_mem' := ⟨weightedTail_zero,fun _=>by simp [weightedCuspEval]⟩
  add_mem' := by
    rintro x y ⟨hx,hxe⟩ ⟨hy,hye⟩
    refine ⟨weightedTail_add hx hy,fun g=>?_⟩
    change x.2 g+y.2 g=weightedCuspEval μ χ S k (x.1+y.1) g
    rw [hxe,hye]
    simp [weightedCuspEval,smul_add]
  smul_mem' := by
    rintro a x ⟨hx,hxe⟩
    refine ⟨weightedTail_smul hx a,fun g=>?_⟩
    change a • x.2 g=weightedCuspEval μ χ S k (a • x.1) g
    rw [hxe]
    change a • ((H g.val)^k:ℝ) • x.1.val.val g.val =
      ((H g.val)^k:ℝ) • (a • x.1.val.val g.val)
    exact smul_comm a _ _

theorem isClosed_weightedCuspGraphSubmodule (k : ℕ) :
    IsClosed (weightedCuspGraphSubmodule μ χ S k : Set (B×L)) := by
  have he : (weightedCuspGraphSubmodule μ χ S k : Set (B×L)) =
      ({p : B×L|weightedTail p.2} ∩ ⋂ g : G₁,
        {p : B×L|p.2 g=weightedCuspEval μ χ S k p.1 g}) := by
    ext p
    simp only [Set.mem_inter_iff,Set.mem_setOf_eq,Set.mem_iInter]
    rfl
  rw [he]
  apply (isClosed_weightedTail.preimage continuous_snd).inter
  refine isClosed_iInter fun g=>isClosed_eq ?_ ?_
  · exact ((lp.evalCLM ℂ (fun _ : G₁=>ℂ) ∞ g).continuous).comp continuous_snd
  · exact (continuous_weightedCuspEval μ χ S k g).comp continuous_fst

/-- The complete weighted cuspidal space with its exact two graph
coordinates. Completeness is inherited from a closed submodule of
the existing Banach bounded constituent and the ordinary bounded
family space. -/
def weightedCuspGraph (k : ℕ) : ClosedSubmodule ℂ (B×L) :=
  ⟨weightedCuspGraphSubmodule μ χ S k,isClosed_weightedCuspGraphSubmodule μ χ S k⟩

theorem weightedCuspGraph_coordinates (k : ℕ) (x : weightedCuspGraph μ χ S k) :
    weightedTail x.val.2 ∧ ∀ g,x.val.2 g=weightedCuspEval μ χ S k x.val.1 g :=
  x.property

/-- The exact unweighted constituent realization is a continuous linear
projection, and it is injective because the other graph coordinate
is determined by actual cusp evaluations. -/
def weightedCuspGraph_projection (k : ℕ) : weightedCuspGraph μ χ S k →L[ℂ] B :=
  (ContinuousLinearMap.fst ℂ B L).comp (weightedCuspGraph μ χ S k).toSubmodule.subtypeL

theorem weightedCuspGraph_projection_injective (k : ℕ) :
    Function.Injective (weightedCuspGraph_projection μ χ S k) := by
  intro x y h
  have h₁ : x.val.1=y.val.1 := h
  apply Subtype.ext
  apply Prod.ext h₁
  apply lp.ext
  funext g
  rw [(weightedCuspGraph_coordinates μ χ S k x).2,
    (weightedCuspGraph_coordinates μ χ S k y).2,h₁]

/-- Actual pointwise rapid bounds in all powers give an element of
each weighted graph, with its literal weighted coordinate. -/
def weightedCuspGraph_of_rapid (k : ℕ) (f : B)
    (hf : ∀ m : ℕ,∃ C≥0,∀ g : G₁,‖weightedCuspEval μ χ S m f g‖≤C) :
    weightedCuspGraph μ χ S k := by
  let z : L := ⟨weightedCuspEval μ χ S k f,by
    obtain ⟨C,hC,hCbound⟩ := hf k
    exact memℓp_infty ⟨C,by rintro _ ⟨g,rfl⟩; exact hCbound g⟩⟩
  refine ⟨(f,z),?_,fun _=>rfl⟩
  intro ε hε
  obtain ⟨D,hD,hDbound⟩ := hf (k+1)
  refine ⟨D/ε,fun g hg=>?_⟩
  have h : ‖z g‖*H g.val≤D := by
    change ‖weightedCuspEval μ χ S k f g‖*H g.val≤D
    rw [norm_weightedCuspEval]
    have h' := hDbound g
    rw [norm_weightedCuspEval,pow_succ] at h'
    rwa [mul_right_comm] at h'
  have hH : 0<H g.val :=
    zero_lt_one.trans_le (one_le_multiplicativeQuotientHeight _)
  refine (le_div_iff₀ hH).mpr h |>.trans (div_le_iff₀ hH |>.mpr ?_)
  have h' := (div_lt_iff₀ hε).mp hg
  exact h'.le.trans_eq (mul_comm _ _)

@[simp] theorem weightedCuspGraph_projection_of_rapid (k : ℕ) (f : B)
    (hf : ∀ m : ℕ,∃ C≥0,∀ g : G₁,‖weightedCuspEval μ χ S m f g‖≤C) :
    weightedCuspGraph_projection μ χ S k (weightedCuspGraph_of_rapid μ χ S k f hf)=f := rfl

end TruthMines.Core.NumberTheory.Automorphic.Global
end
