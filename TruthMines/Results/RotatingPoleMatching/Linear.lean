module

public import TruthMines.Results.RotatingPoleMatching.Statement
import Mathlib.Tactic.LinearCombination

/-! Constant linear combinations on an open set and elimination of stationary drift. -/
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false

open Set Bundle FiberBundle Filter
open scoped Manifold ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian KillingTransport
namespace TruthMines.Results.RotatingPoleMatching
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [TopologicalSpace M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "I₀" => 𝓘(ℝ,E)
local notation "Field" => PseudoRiemannianMetric.TangentField I₀ M
local notation "Conn" => CovariantDerivative I₀ E (TangentSpace I₀ : M → Type _)
variable {g : PseudoRiemannianMetric 𝓘(ℝ,E) M}
  {D : CovariantDerivative 𝓘(ℝ,E) E (TangentSpace 𝓘(ℝ,E) : M → Type _)}
  {T K : PseudoRiemannianMetric.TangentField 𝓘(ℝ,E) M} {U : Set M}
  (hreg : ∀ W : Set M, IsOpen W → ContMDiffCovariantDerivativeOn E ∞ D.toFun W)
  (hg : g.Compatible D) (ht : D.torsion = 0)

variable {L : PseudoRiemannianMetric.TangentField 𝓘(ℝ,E) M}

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
theorem combineD (hU : IsOpen U) (hK : CentralizesOn g D T K U) (hL : CentralizesOn g D T L U)
    (a b : ℝ) {x : M} (hx : x ∈ U) :
    D (a • K + b • L) x = a • D K x + b • D L x := by
  have k := hK.2.1.1 x hx
  have l := hL.2.1.1 x hx
  rw [D.isCovariantDerivativeOnUniv.add
    (((hK.1.contMDiffAt (hU.mem_nhds hx)).const_smul_section (a := a)).mdifferentiableAt (by simp))
    (((hL.1.contMDiffAt (hU.mem_nhds hx)).const_smul_section (a := b)).mdifferentiableAt (by simp)),
    D.isCovariantDerivativeOnUniv.smul_const a k,D.isCovariantDerivativeOnUniv.smul_const b l]

include hg ht in
theorem combine (hU : IsOpen U) (hK : CentralizesOn g D T K U)
    (hL : CentralizesOn g D T L U) (a b : ℝ) :
    CentralizesOn g D T (a • K + b • L) U := by
  have sm : CMDiff[U] ∞ (T% (a • K + b • L)) :=
    (hK.1.const_smul_section (a := a)).add_section (hL.1.const_smul_section (a := b))
  refine ⟨sm,?_,?_⟩
  · apply (g.isIntrinsicKillingOn_iff_deformation D hg ht _ U
      (fun x hx => (sm.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp))).mpr
    intro x hx
    have k := (g.isIntrinsicKillingOn_iff_deformation D hg ht K U hK.2.1.1).mp hK.2.1 x hx
    have l := (g.isIntrinsicKillingOn_iff_deformation D hg ht L U hL.2.1.1).mp hL.2.1 x hx
    apply ContinuousLinearMap.ext
    intro v
    apply ContinuousLinearMap.ext
    intro w
    have e := DFunLike.congr_fun (DFunLike.congr_fun k v) w
    have f := DFunLike.congr_fun (DFunLike.congr_fun l v) w
    simp only [PseudoRiemannianMetric.deformation, combineD hU hK hL a b hx,
      ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply,add_apply,
      smul_apply,zero_apply,map_add,map_smul,smul_eq_mul] at e f ⊢
    linear_combination a*e + b*f
  · intro x hx
    rw [combineD hU hK hL a b hx]
    change D T x (a • K x + b • L x) = a • D K x (T x) + b • D L x (T x)
    rw [map_add,map_smul,map_smul,hK.2.2 x hx,hL.2.2 x hx]

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
theorem measure_add (hU : IsOpen U) (c : OpenPartialHomeomorph M E) (b : Module.Basis (Fin 4) ℝ E)
    (hK : CentralizesOn g D T K U) (hL : CentralizesOn g D T L U)
    (a r : ℝ) {x : M} (hx : x ∈ U) (i j : Fin 4) :
    firstJetCoeff c b D (a • K + r • L) i j x =
      a * firstJetCoeff c b D K i j x + r * firstJetCoeff c b D L i j x := by
  simp only [firstJetCoeff,coeff,CurvatureOperator.along,combineD hU hK hL a r hx,
    add_apply,smul_apply,map_add,map_smul,smul_eq_mul]

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
theorem no_drift {x : M} (h : g.form x (T x) (T x) < 0)
    (l : 0 ≤ g.form x (L x) (L x)) {a : ℝ} (e : L x = a • T x) : a = 0 := by
  by_contra hn
  simp only [e,map_smul,smul_apply,smul_eq_mul,← mul_assoc] at l
  exact (not_lt.mpr l) (mul_neg_of_pos_of_neg (mul_self_pos.mpr hn) h)

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
theorem weight_sub (hU : IsOpen U) (c : OpenPartialHomeomorph M E)
    (b : Module.Basis (Fin 4) ℝ E) {q : M} (hq : q ∈ U)
    (hK : CentralizesOn g D T K U) (hL : CentralizesOn g D T L U) (r : ℝ) :
    weight D T c b q ((1 : ℝ) • K + (-r) • L) =
      weight D T c b q K - r * weight D T c b q L := by
  unfold weight
  rw [measure_add hU c b hK hL 1 (-r) hq,measure_add hU c b hK hL 1 (-r) hq]
  ring

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
theorem weight_parallel (hU : IsOpen U) (c : OpenPartialHomeomorph M E)
    (b : Module.Basis (Fin 4) ℝ E) {q : M} (hq : q ∈ U)
    (hK : CentralizesOn g D T K U) (hT : CentralizesOn g D T T U)
    (a : ℝ) (h : ∀ x ∈ U, K x = a • T x) : weight D T c b q K = 0 := by
  have e : K =ᶠ[𝓝 q] a • T := by filter_upwards [hU.mem_nhds hq] with x hx using h x hx
  have d := D.isCovariantDerivativeOn.congr_of_eventuallyEq (hK.2.1.1 q hq)
    (((hT.1.contMDiffAt (hU.mem_nhds hq)).const_smul_section (a := a)).mdifferentiableAt
      (by simp)) Filter.univ_mem e
  rw [D.isCovariantDerivativeOnUniv.smul_const a (hT.2.1.1 q hq)] at d
  simp only [weight, firstJetCoeff, coeff, CurvatureOperator.along, d,
    smul_apply, map_smul, smul_eq_mul]
  ring

end TruthMines.Results.RotatingPoleMatching
