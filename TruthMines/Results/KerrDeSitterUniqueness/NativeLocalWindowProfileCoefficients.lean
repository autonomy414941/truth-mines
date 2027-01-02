/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.KerrDeSitterUniqueness.NativeLocalWindowHolderAlgebra
public import TruthMines.Results.KerrDeSitterUniqueness.NativeUnitWindowHigherSourceAlgebra
public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerPhysicalAxialProduct22
import all TruthMines.Results.KerrDeSitterUniqueness.NativeUnitWindowHigherSourceAlgebra
import Mathlib.Tactic

/-! Actual compact coefficient and exponential reconstructions for
the signed local bounded Hölder representatives. The fixed range,
radius and scale assumptions refer to the original chart variables.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric Function
open scoped NNReal Topology ContDiff
open TruthMines.Core.Analysis.HolderSpaces
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
open TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson

namespace TruthMines.Results.KerrDeSitterUniqueness.RadialLift

variable {m:ℕ}{α:ℝ≥0}

/-- Product of actual local representatives, using the same canonical
bounded Hölder norm estimate as the higher source algebra. -/
theorem LocalWindowHolderRep.mul {f g:E₂→ℝ}{r N M:ℝ}
    (H:LocalWindowHolderRep m α f r N)(G:LocalWindowHolderRep m α g r M)(hα:α≤1):
    LocalWindowHolderRep m α (fun x=>f x*g x) r ((4:ℝ)*2^m*N*M):=
  rep_mul (m:=m) (α:=α) (K:=closedBall 0 r) hα H G

theorem LocalWindowHolderRep.smul {f:E₂→ℝ}{r N:ℝ}
    (H:LocalWindowHolderRep m α f r N)(a:ℝ):
    LocalWindowHolderRep m α (fun x=>a*f x) r (|a| * N):=
  rep_smul (m:=m) (α:=α) (K:=closedBall 0 r) a H

private theorem local_rep_value {f:E₂→ℝ}{r N:ℝ}
    (H:LocalWindowHolderRep m α f r N){x:E₂}(hx:x∈closedBall 0 r):|f x|≤N:=by
  obtain ⟨U,hU,hN⟩:=H
  rw [←hU hx,←Real.norm_eq_abs]
  exact (U.norm_apply_le _).trans hN

private theorem exists_local_real_comp_uniform (hm:0<m)(hα:α≤1)
    {a b N:ℝ}(hN:0≤N){V:Set ℝ}(hV:IsOpen V)(hKV:Icc a b⊆V)
    (F:ℝ→ℝ)(hF:ContDiffOn ℝ ∞ F V):
    ∃C≥0,∀(f:E₂→ℝ)(r:ℝ),LocalWindowHolderRep m α f r N→
      (∀x∈closedBall 0 r,f x∈Icc a b)→LocalWindowHolderRep m α (F∘f) r C:=by
  obtain ⟨C,hC,HC⟩:=exists_boundedHolder_smooth_postcomp_on_fixed_range_uniform
    (n:=2) hm hα isCompact_Icc hV hKV F hF hN
  refine ⟨C,hC,?_⟩
  intro f r H hRange
  obtain ⟨U,hU,hUn⟩:=H
  obtain ⟨G,hG,hGn⟩:=HC U hUn (closedBall 0 r) (fun x hx=>by rw [hU hx];exact hRange x hx)
  refine ⟨G,?_,hGn⟩
  intro x hx
  rw [hG hx,Function.comp_apply,Function.comp_apply,hU hx]

private theorem exists_local_exp_pair_uniform (hm:0<m)(hα:α≤1){N:ℝ}(hN:0≤N):
    ∃C≥0,∀(v:E₂→ℝ)(r:ℝ),0≤r→LocalWindowHolderRep m α v r N→
      LocalWindowHolderRep m α (fun x=>Real.exp (v x)) r C∧
      LocalWindowHolderRep m α (fun x=>Real.exp (v 0-v x)) r C:=by
  obtain ⟨A,hA,HA⟩:=exists_local_real_comp_uniform hm hα hN
    (a:= -N) (b:=N) isOpen_univ (subset_univ _) Real.exp Real.contDiff_exp.contDiffOn
  obtain ⟨B,hB,HB⟩:=exists_local_real_comp_uniform hm hα hN
    (a:= -N) (b:=N) isOpen_univ (subset_univ _) (fun s:ℝ=>Real.exp (-s))
    ((contDiff_id.neg).exp.contDiffOn)
  let C:=max A (Real.exp N*B)
  refine ⟨C,by positivity,?_⟩
  intro v r hr Hv
  have hval:∀x∈closedBall (0:E₂) r,v x∈Icc (-N) N:=
    fun x hx=>abs_le.mp (local_rep_value Hv hx)
  have h1:=HA v r Hv hval
  have h2:=HB v r Hv hval
  have hc:Real.exp (v 0)≤Real.exp N:=Real.exp_le_exp.mpr (hval _ (by simpa using hr)).2
  have h3:LocalWindowHolderRep m α (fun x=>Real.exp (v 0-v x)) r (Real.exp N*B):=by
    have h:LocalWindowHolderRep m α (fun x=>Real.exp (v 0)*Real.exp (-v x)) r
        (|Real.exp (v 0)| * B):=h2.smul (Real.exp (v 0))
    have h':LocalWindowHolderRep m α (fun x=>Real.exp (v 0)*Real.exp (-v x)) r (Real.exp N*B):=
      h.mono le_rfl (by rw [abs_of_nonneg (Real.exp_pos _).le];gcongr)
    exact h'.congr (fun x _=>by rw [show v 0-v x=v 0+ -v x by ring,Real.exp_add])
  exact ⟨h1.mono le_rfl (le_max_left _ _),h3.mono le_rfl (le_max_right _ _)⟩

/-- Actual exponentiated regular axial field and the normalized
density times inverse exponential ratio, on the same signed ball. -/
theorem exists_localWindow_density_exp_reconstruction_uniform (hm:0<m)(hα:α≤1){N:ℝ}(hN:0≤N):
    ∃C≥0,∀(q v:E₂→ℝ)(r:ℝ),0≤r→
      LocalWindowHolderRep m α q r N→LocalWindowHolderRep m α v r N→
      LocalWindowHolderRep m α (fun x=>Real.exp (v x)) r C∧
      LocalWindowHolderRep m α (fun x=>q x*Real.exp (v 0-v x)) r C:=by
  obtain ⟨A,hA,HA⟩:=exists_local_exp_pair_uniform hm hα hN
  let C:=max A ((4:ℝ)*2^m*N*A)
  refine ⟨C,by positivity,?_⟩
  intro q v r hr hq hv
  obtain ⟨h1,h2⟩:=HA v r hr hv
  exact ⟨h1.mono le_rfl (le_max_left _ _),(hq.mul h2 hα).mono le_rfl (le_max_right _ _)⟩

/-- A uniformly bounded genuine affine coordinate on the local
unit ball; no global boundedness of the coordinate is assumed. -/
private theorem exists_local_affine_coordinate_uniform (hα:α≤1)(i:Fin 2)
    {B D:ℝ}(hB:0≤B)(hD:0≤D):
    ∃C≥0,∀(d t r:ℝ), |d| ≤ B → |t| ≤ D → r ≤ 1 →
      LocalWindowHolderRep m α (fun x=>d+t*x i) r C:=by
  obtain ⟨A,hA,HA⟩:=coordinate_rep (m:=m) hα i
  refine ⟨B+D*A,by positivity,?_⟩
  intro d t r hd ht hr
  have hX:LocalWindowHolderRep m α (fun x=>x i) r A:=HA (closedBall 0 r) (closedBall_subset_closedBall hr)
  let U:BoundedHolder E₂ ℝ m α:=BoundedHolder.const d
  have hd':LocalWindowHolderRep m α (fun _=>d) r B:=by
    refine ⟨U,?_,?_⟩
    · intro x _;simp [U]
    · change ‖(BoundedHolder.const (E:=E₂) (m:=m) (α:=α) d)‖≤B
      rw [BoundedHolder.norm_const,Real.norm_eq_abs];exact hd
  have hT:LocalWindowHolderRep m α (fun x=>t*x i) r (D*A):=
    (hX.smul t).mono le_rfl (mul_le_mul_of_nonneg_right ht hA)
  exact rep_add (m:=m) (α:=α) (K:=closedBall 0 r) hd' hT

/-- Uniform reciprocal of sine on an actual fixed angular interval,
for the true affine coordinate with bounded scale and translation. -/
theorem exists_localWindow_sinReciprocal_uniform (hm:0<m)(hα:α≤1)(i:Fin 2)
    {B D δ:ℝ}(hB:0≤B)(hD:0≤D)(hδ:0<δ):
    ∃C≥0,∀(d t r:ℝ), |d| ≤ B → |t| ≤ D → r ≤ 1 →
      (∀x∈closedBall (0:E₂) r,d+t*x i∈Icc δ (Real.pi-δ))→
      LocalWindowHolderRep m α (fun x=>(Real.sin (d+t*x i))⁻¹) r C:=by
  obtain ⟨A,hA,HA⟩:=exists_local_affine_coordinate_uniform (m:=m) hα i hB hD
  have hF:ContDiffOn ℝ ∞ (fun s:ℝ=>(Real.sin s)⁻¹) (Ioo 0 Real.pi):=by
    have H:ContDiffOn ℝ ∞ (fun s:ℝ=>1/Real.sin s) (Ioo 0 Real.pi):=
      contDiffOn_const.div Real.contDiff_sin.contDiffOn
        (fun s hs=>(Real.sin_pos_of_pos_of_lt_pi hs.1 hs.2).ne')
    simpa only [one_div] using H
  have hsub:Icc δ (Real.pi-δ)⊆Ioo 0 Real.pi:=fun x hx=>
    ⟨hδ.trans_le hx.1,hx.2.trans_lt (sub_lt_self _ hδ)⟩
  obtain ⟨C,hC,HC⟩:=exists_local_real_comp_uniform hm hα hA isOpen_Ioo hsub _ hF
  refine ⟨C,hC,?_⟩
  intro d t r hd ht hr hRange
  exact HC _ r (HA d t r hd ht hr) hRange

/-- Uniform reciprocal of the true regularized sine ratio at a
bounded scale. The globally smooth positive envelope agrees with
the actual sine ratio precisely on the admitted coordinate interval. -/
theorem exists_localWindow_sineRatioReciprocal_uniform (hm:0<m)(hα:α≤1)(i:Fin 2)
    {D:ℝ}(hD:0≤D):
    ∃C≥0,∀(t r:ℝ), |t| ≤ D → r ≤ 1 →(∀x∈closedBall (0:E₂) r,|t*x i|≤1/4)→
      LocalWindowHolderRep m α (fun x=>(sineRatio (t*x i))⁻¹) r C:=by
  obtain ⟨A,hA,HA⟩:=exists_local_affine_coordinate_uniform (m:=m) hα i
    (B:=0) (by norm_num) hD
  have hF:ContDiff ℝ ∞ (fun s:ℝ=>(cornerPositiveSineRatio s)⁻¹):=by
    have H:ContDiff ℝ ∞ (fun s:ℝ=>1/cornerPositiveSineRatio s):=
      contDiff_const.div cornerPositiveSineRatio_smooth (fun s=>(cornerPositiveSineRatio_pos s).ne')
    simpa only [one_div] using H
  obtain ⟨C,hC,HC⟩:=exists_local_real_comp_uniform hm hα hA (a:= -(1/4)) (b:=1/4)
    isOpen_univ (subset_univ _) _ hF.contDiffOn
  refine ⟨C,hC,?_⟩
  intro t r ht hr hRange
  have H:=HC _ r (HA 0 t r (by simp) ht hr) (fun x hx=>by
    rw [zero_add]
    exact abs_le.mp (hRange x hx))
  exact H.congr (fun x hx=>by simp only [Function.comp_apply,zero_add,cornerPositiveSineRatio_eq (hRange x hx)])

end TruthMines.Results.KerrDeSitterUniqueness.RadialLift
end
