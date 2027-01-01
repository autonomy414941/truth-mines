/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.YangMills4DMassGap.LogFrequencyFourier
import Mathlib.Tactic

/-! Orthogonality of the actual temporal Fourier vectors under a commuting isometry. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 150000
open Finset
open scoped InnerProductSpace FourierTransform
namespace TruthMines.Results.YangMills4DMassGap.LogFrequency
variable {L:ℕ}[NeZero L]
variable {H:Type*}[NormedAddCommGroup H][InnerProductSpace ℂ H]

theorem timeFourier_shift (τ:H≃ₗᵢ[ℂ]H)(h:ZMod L→H)
    (hτ:∀t,τ (h t)=h (t+1))(n:ZMod L):
    τ (timeFourier h n)=ZMod.stdAddChar n • timeFourier h n:=by
  let χ:ZMod L→ℂ:=fun t=>ZMod.stdAddChar t
  let F:ZMod L→H:=fun t=>χ n • (χ (-(t*n)) • h t)
  have hF(t:ZMod L):F (t+1)=χ (-(t*n)) • h (t+1):=by
    change χ n • (χ (-((t+1)*n)) • h (t+1))=_
    rw [smul_smul]
    dsimp [χ]
    rw [←AddChar.map_add_eq_mul]
    have he:n+-((t+1)*n)=-(t*n):=by ring
    rw [he]
  have hsum:(∑t:ZMod L,F (t+1))=∑t:ZMod L,F t:=Equiv.sum_comp (Equiv.addRight (1:ZMod L)) F
  simp only [timeFourier,ZMod.dft_apply]
  change τ (∑t:ZMod L,χ (-(t*n)) • h t)=χ n • ∑t:ZMod L,χ (-(t*n)) • h t
  calc
    _=∑t:ZMod L,χ (-(t*n)) • h (t+1):=by
      change τ.toLinearMap (∑ t:ZMod L,χ (-(t*n)) • h t)=_
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro t _
      rw [map_smul]
      change χ (-(t*n)) • τ (h t)=_
      rw [hτ t]
    _=∑t:ZMod L,F (t+1):=Finset.sum_congr rfl (fun t _=>(hF t).symm)
    _=∑t:ZMod L,F t:=hsum
    _=_:=by rw [Finset.smul_sum]

theorem char_eigen_orthogonal (τ:H≃ₗᵢ[ℂ]H)(x y:H){i j:ZMod L}(hij:i≠j)
    (hx:τ x=ZMod.stdAddChar i • x)(hy:τ y=ZMod.stdAddChar j • y):
    ⟪x,y⟫_ℂ=0:=by
  let a:=ZMod.stdAddChar i
  let b:=ZMod.stdAddChar j
  have ha:‖a‖=1:=by dsimp [a];rw [←frequencyRoot_eq_char];exact frequencyRoot_norm _ _
  have hab:a≠b:=fun h=>hij (ZMod.injective_stdAddChar h)
  have H:=τ.inner_map_map x y
  rw [hx,hy,inner_smul_left,inner_smul_right] at H
  change starRingEnd ℂ a*(b*⟪x,y⟫_ℂ)=⟪x,y⟫_ℂ at H
  have hunit:starRingEnd ℂ a*a=1:=by
    rw [Complex.conj_mul',ha]
    norm_num
  have H':(b-a)*⟪x,y⟫_ℂ=0:=by
    have Hmul:=congrArg (fun z:ℂ=>a*z) H
    calc
      _=b*⟪x,y⟫_ℂ-a*⟪x,y⟫_ℂ:=by ring
      _=a*(starRingEnd ℂ a*(b*⟪x,y⟫_ℂ))-a*⟪x,y⟫_ℂ:=by
        rw [←mul_assoc a, mul_comm a (starRingEnd ℂ a),hunit,one_mul]
      _=0:=by rw [Hmul];ring
  exact (mul_eq_zero.mp H').resolve_left (sub_ne_zero.mpr hab.symm)

theorem filtered_fourier_norm (R:H→L[ℂ]H)(τ:H≃ₗᵢ[ℂ]H)(h:ZMod L→H)
    (hτ:∀t,τ (h t)=h (t+1))(hcomm:∀x,τ (R x)=R (τ x)):
    ‖R (windowAverage h)‖^2=∑n:ZMod L,‖logBoxcarFourier L n.val‖^2*‖R (timeFourier h n)‖^2:=by
  let V:ZMod L→H:=fun n=>logBoxcarFourier L n.val • R (timeFourier h n)
  have hev:∀n,τ (V n)=ZMod.stdAddChar n • V n:=by
    intro n
    simp only [V,map_smul,hcomm,timeFourier_shift τ h hτ,map_smul,smul_smul]
    rw [mul_comm]
  have he: R (windowAverage h)=∑n,V n:=by
    rw [windowAverage_fourier,map_sum]
    simp [V]
  rw [he]
  have H:⟪∑n,V n,∑n,V n⟫_ℂ=∑n:ZMod L,⟪V n,V n⟫_ℂ:=by
    rw [sum_inner]
    apply Finset.sum_congr rfl
    intro n _
    rw [inner_sum]
    apply Finset.sum_eq_single n
    · intro m _ hmn
      exact char_eigen_orthogonal τ _ _ hmn.symm (hev n) (hev m)
    · simp
  have Hnorm:‖∑n,V n‖^2=∑n:ZMod L,‖V n‖^2:=by
    calc
      _=RCLike.re ⟪∑n,V n,∑n,V n⟫_ℂ:=(inner_self_eq_norm_sq _).symm
      _=RCLike.re (∑n:ZMod L,⟪V n,V n⟫_ℂ):=congrArg (RCLike.re (K:=ℂ)) H
      _=_:=by
        change (∑n:ZMod L,⟪V n,V n⟫_ℂ).re=_
        rw [Complex.re_sum]
        apply Finset.sum_congr rfl
        intro n _
        exact inner_self_eq_norm_sq (𝕜:=ℂ) (V n)
  rw [Hnorm]
  apply Finset.sum_congr rfl
  intro n _
  rw [show V n=logBoxcarFourier L n.val • R (timeFourier h n) from rfl,norm_smul,mul_pow]

end TruthMines.Results.YangMills4DMassGap.LogFrequency
end
