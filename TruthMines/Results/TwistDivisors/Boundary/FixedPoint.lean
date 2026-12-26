module

public import TruthMines.Results.TwistDivisors.Boundary.Contraction

/-! # The boundary equation has a solution for every admissible input -/

@[expose] public section
noncomputable section

namespace TruthMines.Results.TwistDivisors.Boundary.System

open TruthMines.Results.HybridDensity
open Complex Filter Set Topology
open scoped ComplexConjugate

open Arch
open scoped NNReal

variable {L : ℕ} {h : ℝ} (A : System L h) (F : Frame L h)

def normalized (V : Profile) (x : Index) : ℂ :=
  A.jump F V x.1 (point h x) / envelope L x

lemma normalized_cont (V : Profile) : Continuous (A.normalized F V) := by
  refine Continuous.div ?_ ?_ fun x => ofReal_ne_zero.mpr (A.base.pos x).ne'
  · rw [continuous_prod_of_discrete_left]
    intro i
    refine continuous_iff_continuousAt.mpr fun t => ?_
    exact (A.jump_diff F V i (z := pt h t) (by rw [pt_re]; exact A.pos) (pt_re h t).le).continuousAt.comp
      (f := pt h) (pt_cont h).continuousAt
  · apply Complex.continuous_ofReal.comp
    rw [continuous_prod_of_discrete_left]
    intro i
    have := ℓ_cont A.base.weight i
    unfold envelope E heightWeight
    dsimp only
    fun_prop

lemma normalized_le (V : Profile) (x : Index) : ‖A.normalized F V x‖ ≤ 2 := by
  rw [normalized, norm_div, Complex.norm_real, Real.norm_of_nonneg (A.base.pos x).le,
    div_le_iff₀ (A.base.pos x)]
  exact A.jump_le F V x.1 x.2

def update (V : Profile) : Profile := by
  refine ⟨BoundedContinuousFunction.ofNormedAddCommGroup _ (A.normalized_cont F V)
    2 (A.normalized_le F V), fun x => ⟨A.normalized_le F V x, ?_⟩⟩
  change A.normalized F V (flip x) = conj (A.normalized F V x)
  have he := A.jump_conj F V x.1 (z := point h x)
    (by rw [point,pt_re]; exact A.pos) (pt_re h x.2).le
  rw [normalized, normalized, point_flip, envelope_flip, map_div₀, conj_ofReal]
  exact congrArg (· / (envelope L x : ℂ)) he

lemma contracts : ContractingWith (1/2 : ℝ≥0) (A.update F) := by
  refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun V W => ?_⟩
  rw [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
  apply (BoundedContinuousFunction.dist_le (by positivity : 0 ≤ 1/2 * dist V W)).mpr
  intro x
  change dist (A.normalized F V x) (A.normalized F W x) ≤ _
  rw [dist_eq_norm_sub, normalized, normalized, ← sub_div, norm_div, Complex.norm_real,
    Real.norm_of_nonneg (A.base.pos x).le, div_le_iff₀ (A.base.pos x)]
  exact A.jump_lip F V W x.1 x.2

def Solves (V : Profile) : Prop :=
  ∀ i t, amp L V (i,t) = A.jump F V i (pt h t)

theorem solve : ∃ V, A.Solves F V := by
  let V := (A.contracts F).fixedPoint (A.update F)
  have hV : A.update F V = V := (A.contracts F).fixedPoint_isFixedPt
  refine ⟨V, fun i t => ?_⟩
  have e : A.normalized F V (i,t) = V.1 (i,t) := congrArg (fun U : Profile => U.1 (i,t)) hV
  rw [amp, ← e, normalized, mul_div_cancel₀ _ (ofReal_ne_zero.mpr (A.base.pos (i,t)).ne')]
  rfl

end TruthMines.Results.TwistDivisors.Boundary.System
