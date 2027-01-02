module

public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.CompactIntervalDerivative
public import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic

/-! # Smooth dependence of compact-interval integrals

Iterating the existing dominated Fréchet derivative theorem on the
same compact parameter interval proves all finite derivative orders.
The zeroth order is the native continuity theorem for a compact
parametric integral. This supports the Hadamard factorization and
the singular geodesic endpoint bootstrap. -/
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Filter Set MeasureTheory
open scoped Topology ContDiff Interval
namespace TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
universe u
variable {X:Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [ProperSpace X]

theorem compactIntegral_contDiff_nat (n:ℕ) {a b:ℝ} (hab:a≤b) :
    ∀ {Y:Type u} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
      {F:X×ℝ→Y},ContDiff ℝ n F→ContDiff ℝ n (fun x=>∫ t in a..b,F (x,t)) := by
  induction n with
  | zero =>
    intro Y _ _ _ F hF
    apply contDiff_zero.2
    have C:Continuous (fun x:X=>∫ t in Icc a b,F (x,t)) :=
      continuous_parametric_integral_of_continuous (f:=fun x t=>F (x,t)) hF.continuous isCompact_Icc
    convert C using 1
    funext x
    rw [intervalIntegral.integral_of_le hab,integral_Icc_eq_integral_Ioc]
  | succ n ih =>
    intro Y _ _ _ F hF
    have hf:ContDiff ℝ ((n:ℕ∞ω)+1) F:=by simpa only [Nat.cast_succ] using hF
    have d:=contDiff_succ_iff_fderiv.1 hf
    let H:=fun q:X×ℝ=>(fderiv ℝ F q).comp (ContinuousLinearMap.inl ℝ X ℝ)
    have hH:ContDiff ℝ n H := d.2.2.clm_comp contDiff_const
    have dir (x:X):HasFDerivAt (fun z=>∫ t in a..b,F (z,t)) (∫ t in a..b,H (x,t)) x := by
      apply compactInterval_fderiv (U:=univ) isOpen_univ (mem_univ x) hab
        hF.continuous.continuousOn hH.continuous.continuousOn
      intro y hy t ht
      have A:HasFDerivAt (fun z:X=>(z,t)) (ContinuousLinearMap.inl ℝ X ℝ) y :=
        (hasFDerivAt_id y).prodMk (hasFDerivAt_const t y)
      exact (d.1 (y,t)).hasFDerivAt.comp y A
    have e:fderiv ℝ (fun z=>∫t in a..b,F (z,t))=(fun z=>∫ t in a..b,H (z,t)) :=
      funext fun x=>(dir x).fderiv
    have HH:=ih hH
    rw [Nat.cast_succ]
    apply contDiff_succ_iff_fderiv.2
    refine ⟨fun x=>(dir x).differentiableAt,by simp,?_⟩
    rw [e]
    exact HH

theorem compactIntegral_contDiff_infty {Y:Type u} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [CompleteSpace Y] {a b:ℝ} (hab:a≤b) {F:X×ℝ→Y} (hF:ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (fun x=>∫ t in a..b,F (x,t)) :=
  contDiff_infty.2 fun n=>compactIntegral_contDiff_nat n hab (contDiff_infty.1 hF n)

/-- Local version on a smooth open strip, needed when the metric or a
regular endpoint graph is known only in a neighborhood. The continuity
step uses the continuous clamp in the compact integration variable;
differentiability is proved on the actual open strip. -/
theorem compactIntegral_contDiffOn_nat (n:ℕ) {a b:ℝ} (hab:a≤b)
    {U:Set X} (hU:IsOpen U) {W:Set (X×ℝ)} (hW:IsOpen W) (hI:U×ˢIcc a b⊆W) :
    ∀ {Y:Type u} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
      {F:X×ℝ→Y},ContDiffOn ℝ n F W →
      ContDiffOn ℝ n (fun x=>∫ t in a..b,F (x,t)) U := by
  induction n with
  | zero =>
    intro Y _ _ _ F hF
    apply contDiffOn_zero.2
    letI:LocallyCompactSpace U:=hU.locallyCompactSpace
    let clamp:ℝ→ℝ:=fun t=>max a (min b t)
    have cc:Continuous clamp := continuous_const.max (continuous_const.min continuous_id)
    have cin(t:ℝ):clamp t∈Icc a b:=⟨le_max_left _ _,max_le hab (min_le_left _ _)⟩
    have eq(t:ℝ)(ht:t∈Icc a b):clamp t=t:=by dsimp [clamp];rw [min_eq_right ht.2,max_eq_right ht.1]
    have C:Continuous (Function.uncurry (fun (x:U) (t:ℝ)=>F (x.val,clamp t))) :=
      hF.continuousOn.comp_continuous (continuous_subtype_val.comp continuous_fst |>.prodMk (cc.comp continuous_snd))
        (fun z=>hI ⟨z.1.property,cin z.2⟩)
    have J:=continuous_parametric_integral_of_continuous C (isCompact_Icc (a:=a) (b:=b)) (μ:=volume)
    rw [continuousOn_iff_continuous_restrict]
    convert J using 1
    funext x
    change (∫ t in a..b,F (x.val,t))=∫ t in Icc a b,F (x.val,clamp t)
    rw [intervalIntegral.integral_of_le hab,integral_Icc_eq_integral_Ioc]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro t ht
    change F (x.val,t)=F (x.val,clamp t)
    rw [eq t (Ioc_subset_Icc_self ht)]
  | succ n ih =>
    intro Y _ _ _ F hF
    have hf:ContDiffOn ℝ ((n:ℕ∞ω)+1) F W:=by simpa only [Nat.cast_succ] using hF
    have d:=(contDiffOn_succ_iff_fderiv_of_isOpen hW).1 hf
    let H:=fun q:X×ℝ=>(fderiv ℝ F q).comp (ContinuousLinearMap.inl ℝ X ℝ)
    have hH:ContDiffOn ℝ n H W:=d.2.2.clm_comp contDiffOn_const
    have dir(x:X)(hx:x∈U):HasFDerivAt (fun z=>∫ t in a..b,F (z,t)) (∫ t in a..b,H (x,t)) x := by
      apply compactInterval_fderiv hU hx hab
        (hf.continuousOn.mono hI)
        (hH.continuousOn.mono hI)
      intro y hy t ht
      have A:HasFDerivAt (fun z:X=>(z,t)) (ContinuousLinearMap.inl ℝ X ℝ) y :=
        (hasFDerivAt_id y).prodMk (hasFDerivAt_const t y)
      exact ((d.1 _ (hI ⟨hy,ht⟩)).differentiableAt (hW.mem_nhds (hI ⟨hy,ht⟩))).hasFDerivAt.comp y A
    have e:EqOn (fderiv ℝ (fun z=>∫ t in a..b,F (z,t))) (fun z=>∫ t in a..b,H (z,t)) U :=
      fun x hx=>(dir x hx).fderiv
    rw [Nat.cast_succ]
    apply (contDiffOn_succ_iff_fderiv_of_isOpen hU).2
    refine ⟨fun x hx=>(dir x hx).differentiableAt.differentiableWithinAt,by simp,?_⟩
    exact (ih hH).congr e

end TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
