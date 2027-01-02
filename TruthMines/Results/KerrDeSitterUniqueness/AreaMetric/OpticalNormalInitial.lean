module

public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.FlowGaussPair
public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.IndexTrace
import Mathlib.Tactic

/-! # The actual unit optical normal of a regular compact meridian

The normal is obtained by rotating the genuine velocity in the
anisotropic conformal metric and then normalizing its actual
positive squared length. The two choices have identical unit and
orthogonality identities; no local angle or smooth field on a
wave-front is prescribed. -/
@[expose] public noncomputable section
open Set Filter
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
namespace TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
local notation "Plane" => (ℝ × ℝ)

def opticalNormalVelocity (μ σ:ℝ)(b:Plane→ℝ)(β:ℝ→Plane)(s:ℝ):Plane :=
  (σ/Real.sqrt (conformalAreaPair μ b (β s) (deriv β s) (deriv β s)))•rotateTangent μ (deriv β s)

theorem optical_rotated_pair {μ:ℝ}(hm:μ≠0)(b:Plane→ℝ)(q v:Plane):
    conformalAreaPair μ b q (rotateTangent μ v) (rotateTangent μ v)=conformalAreaPair μ b q v v∧
    conformalAreaPair μ b q v (rotateTangent μ v)=0:=by
  unfold conformalAreaPair
  simp only [smul_apply,smul_eq_mul,flatAreaPair_apply,rotateTangent]
  constructor <;> field_simp [hm] <;> ring

theorem optical_normal_unit {μ σ:ℝ}(hm:μ≠0)(sign:σ^2=1)(b:Plane→ℝ)
    (β:ℝ→Plane){s:ℝ}(regular:deriv β s≠0):
    let n:=opticalNormalVelocity μ σ b β s
    conformalAreaPair μ b (β s) n n=1∧conformalAreaPair μ b (β s) (deriv β s) n=0 := by
  dsimp only
  let P:=conformalAreaPair μ b (β s)
  let v:=deriv β s
  let w:=rotateTangent μ v
  let e:=P v v
  let u:=σ/Real.sqrt e
  have e0:0<e:=conformalAreaPair_positive hm b (β s) v regular
  have sq:Real.sqrt e^2=e:=Real.sq_sqrt e0.le
  have H:=optical_rotated_pair hm b (β s) v
  change P w w=e∧P v w=0 at H
  change P (u•w) (u•w)=1∧P v (u•w)=0
  constructor
  · rw [map_smul,map_smul,smul_apply,H.1,smul_eq_mul,smul_eq_mul]
    dsimp only [u]
    have S: (σ/Real.sqrt e)^2*e=1:=by
      rw [div_pow,sign,sq]
      field_simp [e0.ne']
    nlinarith only [S]
  · rw [map_smul,H.2,smul_zero]

theorem compact_normal_initial_data {μ σ:ℝ}(hm:μ≠0)(sign:σ^2=1){b:Plane→ℝ}
    (bs:ContDiff ℝ ∞ b){β:ℝ→Plane}
    (reg:∀s∈Icc 0 1,ContDiffAt ℝ ∞ β s)(nonzero:∀s∈Icc 0 1,deriv β s≠0):
    ∃J:Set ℝ,IsOpen J∧Icc 0 1⊆J∧
      ContDiffOn ℝ 3 β J∧ContDiffOn ℝ 3 (opticalNormalVelocity μ σ b β) J∧
      ∀s∈J,conformalAreaPair μ b (β s) (opticalNormalVelocity μ σ b β s)
        (opticalNormalVelocity μ σ b β s)=1∧
        conformalAreaPair μ b (β s) (deriv β s) (opticalNormalVelocity μ σ b β s)=0 := by
  let J:Set ℝ:={s|ContDiffAt ℝ 4 β s ∧ deriv β s≠0}
  have Jo:IsOpen J:=by
    rw [isOpen_iff_mem_nhds]
    intro s hs
    change ContDiffAt ℝ 4 β s∧deriv β s≠0 at hs
    have C:ContinuousAt (deriv β) s:=
      (hs.1.continuousAt_fderiv (by norm_num)).clm_apply (continuousAt_const (y:=(1:ℝ)))
    have E:∀ᶠ t in 𝓝 s,ContDiffAt ℝ 4 β t:=hs.1.eventually (by norm_num)
    exact E.and (C.tendsto.eventually (isOpen_ne.mem_nhds hs.2))
  have sub:Icc (0:ℝ) 1⊆J:=fun s hs=>⟨(reg s hs).of_le (by simp),nonzero s hs⟩
  have qs:ContDiffOn ℝ 4 β J:=fun s hs=>hs.1.contDiffWithinAt
  have ds:ContDiffOn ℝ 3 (deriv β) J:=qs.deriv_of_isOpen Jo (by norm_num)
  let e:=fun s=>conformalAreaPair μ b (β s) (deriv β s) (deriv β s)
  have E(s:ℝ):e s=Real.exp (2*b (β s))*(μ^2*(deriv β s).1^2+(deriv β s).2^2):=by
    simp [e,conformalAreaPair,flatAreaPair_apply,pow_two,mul_assoc]
  have es:ContDiffOn ℝ 3 e J:=by
    rw [show e=(fun s=>Real.exp (2*b (β s))*(μ^2*(deriv β s).1^2+(deriv β s).2^2)) from funext E]
    exact ((contDiffOn_const.mul ((bs.of_le (by simp:(3:ℕ∞ω)≤∞)).contDiffOn.comp (qs.of_le (by norm_num)) (fun _ _=>mem_univ _))).exp).mul
      ((contDiffOn_const.mul (ds.fst.pow 2)).add (ds.snd.pow 2))
  have ep(s:ℝ)(hs:s∈J):0<e s:=conformalAreaPair_positive hm b (β s) (deriv β s) hs.2
  have Rs:ContDiffOn ℝ 3 (fun s=>rotateTangent μ (deriv β s)) J:=
    (ds.snd.neg.div_const μ).prodMk (contDiffOn_const.mul ds.fst)
  have ns:ContDiffOn ℝ 3 (opticalNormalVelocity μ σ b β) J:=
    (contDiffOn_const.div (es.sqrt (fun s hs=>(ep s hs).ne'))
      (fun s hs=>(Real.sqrt_pos.2 (ep s hs)).ne')).smul Rs
  exact ⟨J,Jo,sub,qs.of_le (by norm_num),ns,fun s hs=>optical_normal_unit hm sign b β hs.2⟩

end TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
