module

public import TruthMines.Results.RingSpinMoments.RealIdentities
public import TruthMines.Results.RingSpinMoments.RealMaps
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.LinearCombination

/-! The diagonal equations as identities of smooth profiles.
The construction works for every parameter in the balanced range. -/
@[expose] public noncomputable section
open Filter Polynomial
open scoped ContDiff Topology
namespace TruthMines.Results.RingSpinMoments

namespace Chart


variable (r : RingData)

def gProfile (v : ℝ) := g r (v-1)
def pProfile (v : ℝ) := P r (v-1) (v-1)

abbrev Profiles := Profile (gProfile r) (pProfile r) (c r)

lemma profiles_exist : Nonempty (Profiles r) := by
  have he : gProfile r 0 = g0 r := by
    rw [gProfile,zero_sub,g_neg_one]
    rfl
  apply make_profile (c_ne r)
  · unfold gProfile g
    fun_prop
  · unfold pProfile P H
    fun_prop
  · rw [he,g0]
    rw [show 1-r.l+r.nu = 1+r.nu-r.l by ring]
    exact mul_pos two_pos (sub_pos.mpr r.upper)
  · rw [he,pProfile,zero_sub]
    exact HP r

lemma G_derivative (x : ℝ) : HasDerivAt (G r) (Gp r x) x := by
  let l := algebraMap ℝ ℝ r.l
  let n := algebraMap ℝ ℝ r.nu
  have h := hasDerivAt_id' x
  have e : G r = fun u : ℝ => (1-u^2)*(1+l*u+n*u^2) := by
    funext u
    unfold G g l n
    ring
  rw [e]
  convert ((h.pow 2).const_sub 1).mul
    (((h.const_mul l).const_add 1).add ((h.pow 2).const_mul n)) using 1
  unfold Gp l n
  simp only [Pi.add_apply,Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub]
  ring

variable {r} (q : Profiles r)

lemma p_diagonal : ∀ᶠ s in 𝓝 0,
    s*q.d s^2 = c r * G r (q.u s-1) := by
  filter_upwards [q.diagonal] with s hs
  rw [hs,quartic,G,gProfile]
  ring

lemma p_gradient (s : ℝ) :
    deriv q.u s = q.d s+s*deriv q.d s-2*s*q.b s-s^2*deriv q.b s := by
  have h := hasDerivAt_id' s
  have hd := (q.d_smooth.differentiable (by simp) s).hasDerivAt
  have hb := (q.b_smooth.differentiable (by simp) s).hasDerivAt
  have e : HasDerivAt q.u _ s := ((h.mul hd).sub ((h.pow 2).mul hb)).congr_of_eventuallyEq
    (Eventually.of_forall q.center)
  rw [e.deriv]
  norm_num
  ring

lemma p_relation : ∀ᶠ s in 𝓝 0,
    q.d s * Gp r (q.u s-1) * (2*s*deriv q.u s) =
      2*G r (q.u s-1) * (q.d s + 2*s*deriv q.d s) := by
  have he : (fun s => s * q.d s ^ 2) =ᶠ[𝓝 0] (fun s => c r * G r (q.u s-1)) :=
    p_diagonal q
  filter_upwards [he.eventuallyEq_nhds] with s h
  have hd := (q.d_smooth.differentiable (by simp) s).hasDerivAt
  have hu := (q.u_smooth.differentiable (by simp) s).hasDerivAt
  have hc := (G_derivative r (q.u s-1)).comp s (hu.sub_const 1)
  have e := (((hasDerivAt_id' s).mul (hd.pow 2)).congr_of_eventuallyEq h.symm).unique
    (hc.const_mul (c r))
  norm_num at e
  apply mul_left_cancel₀ (c_ne r)
  linear_combination -2*s*q.d s * e + 2*(q.d s+2*s*deriv q.d s)*h.self_of_nhds

end Chart

end TruthMines.Results.RingSpinMoments
