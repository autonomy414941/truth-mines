/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.ColdAreaBranches
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-! # The actual one-dimensional split-cylinder equations

The transverse positive lapse solves the Ermakov--Pinney equation
on the closed polar interval. Its first integral forces its square
to be quadratic. Independently, an everywhere positive real-line
lapse solving the separated linear equation has nonnegative
separation constant. These are the literal ODE deductions in §9
of the split-cylinder classification.
-/
@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory
open scoped ContDiff Interval
namespace TruthMines.Results.KerrDeSitterUniqueness.ColdArea

def splitPolarInterval:Set ℝ:=Icc (-1) 1

private theorem splitPolar_const {g:ℝ→ℝ}
    (hc:ContinuousOn g splitPolarInterval)(hd:DifferentiableOn ℝ g splitPolarInterval)
    (h0:∀z∈splitPolarInterval,deriv g z=0):
    ∀z∈splitPolarInterval,g z=g 0:=by
  have zero: (0:ℝ)∈splitPolarInterval:=by norm_num [splitPolarInterval]
  intro z hz
  rcases lt_trichotomy z 0 with h|h|h
  · have hs:Icc z 0⊆splitPolarInterval:=Icc_subset_Icc hz.1 zero.2
    obtain ⟨p,hp,E⟩:=exists_deriv_eq_slope g h (hc.mono hs)
      (hd.mono (Ioo_subset_Icc_self.trans hs))
    rw [h0 p (hs (Ioo_subset_Icc_self hp))] at E
    exact (sub_eq_zero.mp ((div_eq_zero_iff.mp E.symm).resolve_right (sub_ne_zero.mpr h.ne'))).symm
  · rw [h]
  · have hs:Icc 0 z⊆splitPolarInterval:=Icc_subset_Icc zero.1 hz.2
    obtain ⟨p,hp,E⟩:=exists_deriv_eq_slope g h (hc.mono hs)
      (hd.mono (Ioo_subset_Icc_self.trans hs))
    rw [h0 p (hs (Ioo_subset_Icc_self hp))] at E
    exact sub_eq_zero.mp ((div_eq_zero_iff.mp E.symm).resolve_right (sub_ne_zero.mpr h.ne'))

/-- A positive separated lapse on the entire real line cannot have a
negative separation constant. The proof uses the derivative
monotonicity of a strictly concave positive function and the
ordinary mean value theorem on a sufficiently long interval. -/
theorem positive_entire_second_constant_nonneg {u:ℝ→ℝ}{μ:ℝ}
    (hu:ContDiff ℝ 2 u)(hpos:∀t,0<u t)
    (hEq:∀t,deriv (deriv u) t=μ*u t):0≤μ:=by
  by_contra! hn
  have hd: Differentiable ℝ u:=hu.differentiable (by norm_num)
  have hdd:Differentiable ℝ (deriv u):=hu.differentiable_deriv_two
  have hanti:Antitone (deriv u):=antitone_of_deriv_nonpos hdd
    (fun t=>by rw [hEq];exact mul_nonpos_of_nonpos_of_nonneg hn.le (hpos t).le)
  have hzero(t:ℝ):deriv u t=0:=by
    rcases lt_trichotomy (deriv u t) 0 with h|h|h
    · let b:=t+(u t+1)/(-deriv u t)
      have hb:t<b:=by dsimp [b];linarith [div_pos (show 0<u t+1 by linarith [hpos t]) (neg_pos.mpr h)]
      obtain ⟨s,hs,E⟩:=exists_deriv_eq_slope u hb hd.continuous.continuousOn hd.differentiableOn
      have H:=hanti hs.1.le
      rw [E] at H
      have H':u b-u t≤deriv u t*(b-t):=(div_le_iff₀ (sub_pos.mpr hb)).1 H
      have E':deriv u t*(b-t)= -(u t+1):=by
        dsimp [b]
        field_simp [h.ne]
        ring
      linarith [hpos b]
    · exact h
    · let a:=t-(u t+1)/deriv u t
      have ha:a<t:=by dsimp [a];linarith [div_pos (show 0<u t+1 by linarith [hpos t]) h]
      obtain ⟨s,hs,E⟩:=exists_deriv_eq_slope u ha hd.continuous.continuousOn hd.differentiableOn
      have H:=hanti hs.2.le
      rw [E] at H
      have H':deriv u t*(t-a)≤u t-u a:=(le_div_iff₀ (sub_pos.mpr ha)).1 H
      have E':deriv u t*(t-a)=u t+1:=by
        dsimp [a]
        field_simp [h.ne']
        ring
      linarith [hpos a]
  have E:deriv u=fun _=>0:=funext hzero
  have Z:=hEq 0
  rw [E,deriv_const] at Z
  exact (ne_of_lt (mul_neg_of_neg_of_pos hn (hpos 0))) Z.symm

/-- The exact first integral and quadratic square of the positive
transverse lapse, without choosing any rescaling of its value at zero. -/
theorem splitCylinder_alpha_quadratic {α:ℝ→ℝ}{C:ℝ}(hC:C≠0)
    (hs:∀z∈splitPolarInterval,ContDiffAt ℝ ∞ α z)
    (hp:∀z∈splitPolarInterval,0<α z)
    (hEq:∀z∈splitPolarInterval,deriv (deriv α) z=C^2/(α z)^3):
    ∃A B k:ℝ,0<A∧0<k∧A*k-B^2/4=C^2∧
      (∀z∈splitPolarInterval,α z^2=A+B*z+k*z^2)∧
      (∀z∈splitPolarInterval,deriv (fun x=>α x^2) z=B+2*k*z):=by
  let E:ℝ→ℝ:=fun z=>deriv α z^2+C^2/(α z)^2
  let A:=α 0^2
  let B:=2*α 0*deriv α 0
  let k:=E 0
  have h0:(0:ℝ)∈splitPolarInterval:=by norm_num [splitPolarInterval]
  have hA:0<A:=sq_pos_of_pos (hp 0 h0)
  have hk:0<k:=by
    unfold k E
    have h:=div_pos (sq_pos_of_ne_zero hC) (sq_pos_of_pos (hp 0 h0))
    linarith [sq_nonneg (deriv α 0)]
  have hdet:A*k-B^2/4=C^2:=by
    unfold A k B E
    field_simp [(hp 0 h0).ne']
    ring
  have ha(z:ℝ)(hz:z∈splitPolarInterval):HasDerivAt α (deriv α z) z:=
    ((hs z hz).differentiableAt (by simp)).hasDerivAt
  have hda(z:ℝ)(hz:z∈splitPolarInterval):
      HasDerivAt (deriv α) (deriv (deriv α) z) z:=
    (((hs z hz).derivWithin (m:=∞) (by simp)).differentiableAt (by simp)).hasDerivAt
  have hdE(z:ℝ)(hz:z∈splitPolarInterval):HasDerivAt E 0 z:=by
    have H:=((hda z hz).pow 2).add ((hasDerivAt_const z (C^2)).div ((ha z hz).pow 2)
      (pow_ne_zero _ (hp z hz).ne'))
    convert H using 1
    change 0=2*deriv α z*deriv (deriv α) z+
      (0*(α z)^2-C^2*(2*α z*deriv α z))/((α z)^2)^2
    rw [hEq z hz]
    field_simp [(hp z hz).ne']
    ring
  have hE:∀z∈splitPolarInterval,E z=k:=splitPolar_const
    (fun z hz=>(hdE z hz).continuousAt.continuousWithinAt)
    (fun z hz=>(hdE z hz).differentiableAt.differentiableWithinAt)
    (fun z hz=>(hdE z hz).deriv)
  let G:ℝ→ℝ:=fun z=>2*α z*deriv α z-2*k*z
  have hdG(z:ℝ)(hz:z∈splitPolarInterval):HasDerivAt G 0 z:=by
    have H:=(((ha z hz).const_mul 2).mul (hda z hz)).sub ((hasDerivAt_id z).const_mul (2*k))
    convert H using 1
    · funext x
      rfl
    · rw [hEq z hz,←hE z hz]
      unfold E
      field_simp [(hp z hz).ne']
      ring
  have hG:∀z∈splitPolarInterval,G z=G 0:=splitPolar_const
    (fun z hz=>(hdG z hz).continuousAt.continuousWithinAt)
    (fun z hz=>(hdG z hz).differentiableAt.differentiableWithinAt)
    (fun z hz=>(hdG z hz).deriv)
  have dA(z:ℝ)(hz:z∈splitPolarInterval):HasDerivAt (fun x=>α x^2) (B+2*k*z) z:=by
    have H:=(ha z hz).pow 2
    have K:=hG z hz
    change 2*α z*deriv α z-2*k*z=2*α 0*deriv α 0-2*k*0 at K
    convert H using 1
    simp [B]
    linarith
  let P:ℝ→ℝ:=fun z=>α z^2-(B*z+k*z^2)
  have hdP(z:ℝ)(hz:z∈splitPolarInterval):HasDerivAt P 0 z:=by
    have H:=(dA z hz).sub (((hasDerivAt_id z).const_mul B).add
      (((hasDerivAt_id z).pow 2).const_mul k))
    convert H using 1
    · funext x
      rfl
    · simp
      ring
  have hP:∀z∈splitPolarInterval,P z=P 0:=splitPolar_const
    (fun z hz=>(hdP z hz).continuousAt.continuousWithinAt)
    (fun z hz=>(hdP z hz).differentiableAt.differentiableWithinAt)
    (fun z hz=>(hdP z hz).deriv)
  refine ⟨A,B,k,hA,hk,hdet,?_,fun z hz=>(dA z hz).deriv⟩
  intro z hz
  have H:=hP z hz
  change α z^2-(B*z+k*z^2)=α 0^2-(B*0+k*0^2) at H
  unfold A
  linarith

end TruthMines.Results.KerrDeSitterUniqueness.ColdArea
end
