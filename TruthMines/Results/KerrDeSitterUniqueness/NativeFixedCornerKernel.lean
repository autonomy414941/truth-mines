/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeAugmentedKernelNoncritical
import Mathlib.Tactic

/-! # Uniform fixed-background corner columns

The three auxiliary columns are determined by the background rather
than by the tangent direction. This is the quantifier order needed
for injectivity of one bounded bordered derivative on the genuine
Banach domain. The corner-rate elimination itself is the same
actual Noether identity and boundary calculation. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Complex
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RegularTrialFields

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

/-- Actual fixed-background columns, with their genuine off-shell
corner forcing identity. -/
structure FixedCornerColumns (S:Space)(T:GlobalTwist S) where
  f : Fin 3→OrbitPlane→ℝ
  E : Fin 3→OrbitPlane→ℝ
  G : Fin 3→OrbitPlane→ℝ
  f_smooth : ∀i,ContDiff ℝ ∞ (f i)
  E_smooth : ∀i,ContDiff ℝ ∞ (E i)
  G_smooth : ∀i,ContDiff ℝ ∞ (G i)
  f_reflected : ∀i,IsReflectedEven2D (f i)
  E_reflected : ∀i,IsReflectedEven2D (E i)
  G_reflected : ∀i,IsReflectedEven2D (G i)
  values : ∀(i:Fin 3)(j:Fin 4),f i (cornerPoint j)=(if i.succ=j then 1 else 0)
  forcing : ∀(i:Fin 3)(p:OrbitPlane),p∈Exterior→
    (nativeRegularFields S T).constraintForcing S.μ (E i) (G i) p=
      dbarConformal S.μ (fun q=>I*(f i q:ℂ)) p

theorem fixedCornerColumns_exists (S:Space)(T:GlobalTwist S):Nonempty (FixedCornerColumns S T):=by
  choose f E G fs Es Gs fr Er Gr fv ff using
    fun i:Fin 3=>(nativeRegularFields S T).exists_actualCornerForcing S.μ_pos.ne' i.succ
  exact ⟨⟨f,E,G,fs,Es,Gs,fr,Er,Gr,fv,ff⟩⟩

private theorem trial_eq_of_fields {A B:RegularTrialFields}
    (hr:A.r=B.r)(ha:A.a=B.a)(hb:A.b=B.b)(hw:A.W=B.W):A=B:=by
  cases A
  cases B
  simp_all

namespace JointRegularFamily
variable (F:JointRegularFamily)

theorem rawTrial_eq_native (S:Space)(T:GlobalTwist S){t:ℝ}
    (h:F.AtNative S T t)(hrefl:F.ReflectedFamily):
    F.rawTrial hrefl t=nativeRegularFields S T:=
  trial_eq_of_fields (funext h.r_eq) (funext h.a_eq) (funext h.b_eq) (funext h.W_eq)

theorem fixedCorner_kernel_rates_all (S:Space)(T:GlobalTwist S)(D:FixedCornerColumns S T)
    {t:ℝ}(h:F.AtNative S T t)(hrefl:F.ReflectedFamily)
    (hidx:HorizonIndexAtMostOne S)(hJ:T.J≠0)(β:Fin 3→ℝ)
    (hR:∀p∈Exterior,HasDerivAt (fun s=>F.rawResidual S.μ S.Λ T.J 0 (s,p)) 0 t)
    (hY:∀p∈Exterior,HasDerivAt (fun s=>F.rawResidual S.μ S.Λ T.J 2 (s,p)) 0 t)
    (hE:∀p∈Exterior,HasDerivAt (fun s=>F.rawResidual S.μ S.Λ T.J 1 (s,p))
      (((F.rawTarget S.Λ T.J).slice t).ρ p*cornerPotential D.E β p) t)
    (hG:∀p∈Exterior,HasDerivAt (fun s=>F.rawResidual S.μ S.Λ T.J 3 (s,p)) (cornerPotential D.G β p) t)
    {x₀:ℝ}(hx₀:x₀∈Icc (0:ℝ) Real.pi)
    (hAxis:∀y,y=0∨y=Real.pi→HasDerivAt (F.rawAxisDefect x₀ y) 0 t)
    (hArea:HasDerivAt (F.rawArea 0) 0 t)
    (hNorm:HasDerivAt (F.rawNormalization (nativeRegularFields S T).r) 0 t):
    (∀i,β i=0)∧deriv F.scale t=0∧∀p∈closedOrbitRect2,parameterRate F.r t p=0∧
      parameterRate F.a t p=0∧parameterRate F.b t p=0∧parameterRate F.W t p=0:=by
  have ff:∀(i:Fin 3)(p:OrbitPlane),p∈Exterior→
      (F.rawTrial hrefl t).constraintForcing S.μ (D.E i) (D.G i) p=
        dbarConformal S.μ (fun q=>I*(D.f i q:ℂ)) p:=by
    rw [F.rawTrial_eq_native S T h hrefl]
    exact D.forcing
  obtain ⟨hb,hraw,hC⟩:=F.linearizedCornerAugmentation_of_forcing hrefl S.μ_pos
    S.Λ T.J t h.scale_one (F.rawTarget_atNative_base S T h)
    D.f D.E D.G D.f_smooth D.values ff β hR hY hE hG
  have hc:∀x∈Ioo (0:ℝ) Real.pi,∀y,y=0∨y=Real.pi→
      HasDerivAt (fun s=>((F.rawTrial hrefl s).regularConstraint (S.μ/F.scale s) T.J (x,y)).im) 0 t:=by
    intro x hx y hy
    have Y:y∈Icc (0:ℝ) Real.pi:=by rcases hy with rfl|rfl <;> simp [Real.pi_pos.le]
    have H:=hC (x,y) ⟨Ioo_subset_Icc_self hx,Y⟩
    have d:=Complex.imCLM.hasFDerivAt.comp_hasDerivAt t H
    change HasDerivAt (fun s=>((F.rawTrial hrefl s).regularConstraint (S.μ/F.scale s) T.J (x,y)).im)
      (Complex.imCLM 0) t at d
    rw [map_zero] at d
    exact d
  have H:=RadialLift.nativeHorizonTwist_both_noncritical S T hJ
  exact ⟨hb,F.bordered_kernel_rates_all S T h hrefl hidx H.1 H.2 hraw hc hx₀ hAxis hArea hNorm⟩

theorem fixedCorner_kernel_rates (S:Space)(T:GlobalTwist S)(D:FixedCornerColumns S T)
    {t:ℝ}(h:F.AtNative S T t)(hrefl:F.ReflectedFamily)(hn:¬IsModel S)
    (hidx:HorizonIndexAtMostOne S)(hJ:T.J≠0)(β:Fin 3→ℝ)
    (hR:∀p∈Exterior,HasDerivAt (fun s=>F.rawResidual S.μ S.Λ T.J 0 (s,p)) 0 t)
    (hY:∀p∈Exterior,HasDerivAt (fun s=>F.rawResidual S.μ S.Λ T.J 2 (s,p)) 0 t)
    (hE:∀p∈Exterior,HasDerivAt (fun s=>F.rawResidual S.μ S.Λ T.J 1 (s,p))
      (((F.rawTarget S.Λ T.J).slice t).ρ p*cornerPotential D.E β p) t)
    (hG:∀p∈Exterior,HasDerivAt (fun s=>F.rawResidual S.μ S.Λ T.J 3 (s,p)) (cornerPotential D.G β p) t)
    {x₀:ℝ}(hx₀:x₀∈Icc (0:ℝ) Real.pi)
    (hAxis:∀y,y=0∨y=Real.pi→HasDerivAt (F.rawAxisDefect x₀ y) 0 t)
    (hArea:HasDerivAt (F.rawArea 0) 0 t)
    (hNorm:HasDerivAt (F.rawNormalization (nativeRegularFields S T).r) 0 t):
    (∀i,β i=0)∧deriv F.scale t=0∧∀p∈closedOrbitRect2,parameterRate F.r t p=0∧
      parameterRate F.a t p=0∧parameterRate F.b t p=0∧parameterRate F.W t p=0:=by
  by_cases hm:IsModel S
  · exact (hn hm).elim
  · exact F.fixedCorner_kernel_rates_all S T D h hrefl hidx hJ β hR hY hE hG hx₀ hAxis hArea hNorm

end JointRegularFamily
end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
