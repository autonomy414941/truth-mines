module

public import TruthMines.Results.WeylBlackLens.Flatness
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The limiting angular equation and its exact transport
-/

@[expose] public section

namespace TruthMines.Results.WeylBlackLens

noncomputable section

open Set Filter Topology
open scoped Matrix Matrix.Norms.Frobenius
open TruthMines.Results.VacuumLens

set_option backward.isDefEq.respectTransparency false

section

theorem dilate_mul (P : Mat) (h : P*P = P) (d e : ℝ) :
    dilate P d * dilate P e = dilate P (d*e) := by
  simp only [dilate,add_mul,mul_add,mul_one,one_mul,smul_mul_assoc,mul_smul_comm,h]
  module

theorem dilate_inv (P : Mat) (h : P*P = P) {r : ℝ} (hr : 0 < r) :
    dilate P r * dilate P r⁻¹ = 1 := by
  rw [dilate_mul P h,mul_inv_cancel₀ hr.ne']
  simp [dilate]

def speed (s : ℝ) := 4*(1-s)*halfTan s/(1+halfTan s^2)
def magnify (P : Mat) (s : ℝ) := dilate P (2/(1+halfTan s^2))

@[simp] theorem magnify_start (P : Mat) : magnify P 0 = 1 := by
  norm_num [magnify,dilate,halfTan]

@[simp] theorem magnify_finish (P : Mat) : magnify P 1 = 1 + P := by
  norm_num [magnify,dilate,halfTan]

theorem magnify_rate {P : Mat} (h : P * P = P) (s : ℝ) :
    HasDerivAt (magnify P) ((speed s • P) * magnify P s) s := by
  have denom := (denominator (halfTan s)).ne'
  have hh : HasDerivAt (fun x => 2/(1+halfTan x^2))
      (speed s * (2/(1+halfTan s^2))) s := by
    convert (hasDerivAt_const s (2:ℝ)).div (((halfTan_rate s).pow 2).const_add 1) denom using 1
    simp [speed]
    field_simp
    ring
  have he : (speed s • P) * magnify P s = (speed s * (2/(1+halfTan s^2))) • P := by
    simp only [magnify,dilate,mul_add,mul_one,smul_mul_assoc,mul_smul_comm,h]
    module
  rw [he]
  exact ((hh.sub_const 1).smul_const P).const_add 1

theorem magnify_along {P Q : Mat} (hp : P * P = P) (hq : Q * Q = Q) (H : Mat) :
    Flow.Along (fun s => pair (speed s • P) (speed s • Q)) 0 1
      (fun s => magnify P s * H * (magnify Q s)ᵀ) := by
  have h := fun s => pair_solution (magnify_rate hp s) (magnify_rate hq s) H
  exact ⟨fun s _ => (h s).continuousAt.continuousWithinAt,fun s _ => (h s).hasDerivWithinAt⟩

theorem transformed {L R : ℝ → Mat} {u : ℝ → Mat}
    (h : Flow.Along (fun s => pair (L s) (R s)) 0 1 u)
    {P Q Pinv Qinv : Mat} (hp : Pinv * P = 1) (hq : Qinv * Q = 1) :
    Flow.Along (fun s => pair (P * L s * Pinv) (Q * R s * Qinv)) 0 1
      (fun s => P * u s * Qᵀ) := by
  refine ⟨(continuousOn_const.mul h.cont).mul continuousOn_const,fun t ht => ?_⟩
  have hh := ((h.rate t ht).const_mul P).mul_const Qᵀ
  have hq' : Qᵀ * Qinvᵀ = 1 := by rw [← Matrix.transpose_mul,hq,Matrix.transpose_one]
  simp only [pair_apply,Matrix.transpose_mul,mul_add,add_mul,mul_assoc,← mul_assoc Pinv P,
    hp,one_mul,← mul_assoc Qᵀ Qinvᵀ,hq'] at hh ⊢
  exact hh

end

/-! ## Pairing limits in a rescaled frame -/

namespace Weyl

variable {k σ : ℝ} {w : Weyl} {l : Filter ℝ} {P Q : Mat}

def target (w : Weyl) (k σ : ℝ) (l : Filter ℝ) (P Q : Mat) : Prop :=
  ∀ s ∈ Icc (0:ℝ) 1,
    Tendsto (fun q : Plane => scaled P q.1 (w.a k σ q.1 q.2))
      (l ×ˢ 𝓝[Icc 0 1] s) (𝓝 (speed s • Q))

theorem target_of_leading {U₀ V₀ : ℝ → Mat}
    (h : w.leading k σ l P U₀ V₀)
    (he : ∀ t : ℝ, t • U₀ t + σ • V₀ t = (2*t) • Q) :
    w.target k σ l P Q := by
  intro s hs
  have hs' : Tendsto Prod.snd (l ×ˢ 𝓝[Icc 0 1] s) (𝓝 s) :=
    tendsto_snd.mono_right nhdsWithin_le_nhds
  have ht := (halfTan_cont.tendsto _).comp hs'
  have hh := ((hs'.const_sub 1).const_mul 2).div ((ht.pow 2).const_add 1)
    (denominator _).ne'
  have hlim := hh.smul ((ht.smul (h s hs).1).add
    ((tendsto_const_nhds (x := σ)).smul (h s hs).2))
  rw [he,smul_smul,show 2*(1-s)/(1+halfTan s^2)*(2*halfTan s) = speed s by
    unfold speed; ring] at hlim
  apply hlim.congr'
  filter_upwards with q
  simp only [a,scaled,angular,mul_smul_comm,smul_mul_assoc,mul_add,add_mul,
    Function.comp_apply,Pi.div_apply]

/-- Compare the paired terminal matrix with the unique limiting solution. -/
theorem terminal {L R : Mat} {u : ℝ → ℝ → Mat} {H : Mat}
    (hu : ∀ᶠ r in l, Flow.Along (w.A k r) 0 1 (u r))
    (hi : ∀ r > 0, u r 0 = w.g (r,k))
    (hl : ∀ᶠ r in l, 0 < r)
    (hP : P*P=P) (hQ : Q*Q=Q) (hL : L*L=L) (hR : R*R=R)
    (h₁ : w.target k (-1) l P L) (h₂ : w.target k 1 l Q R)
    (h₃ : Tendsto (fun r => dilate P r⁻¹ * w.g (r,k) * (dilate Q r⁻¹)ᵀ) l (𝓝 H)) :
    Tendsto (fun r => dilate P r⁻¹ * u r 1 * (dilate Q r⁻¹)ᵀ) l
      (𝓝 ((1+L)*H*(1+R)ᵀ)) := by
  let f (r t : ℝ) := dilate P r⁻¹ * u r t * (dilate Q r⁻¹)ᵀ
  let C (r t : ℝ) := pair (scaled P r (w.a k (-1) r t)) (scaled Q r (w.a k 1 r t))
  let v (s : ℝ) := magnify L s * H * (magnify R s)ᵀ
  have he : v 1 = (1+L)*H*(1+R)ᵀ := by simp only [v,magnify_finish]
  rw [← he]
  refine Flow.stability (u := f) (v := v) (A := C) zero_le_one ?_ ?_ ?_
    (magnify_along hL hR H) ?_
  · intro t _
    have ht : ContinuousAt speed t := by
      unfold speed
      exact ContinuousAt.div (by fun_prop) (by fun_prop) (denominator _).ne'
    exact pair_limit ((ht.tendsto.smul_const L).mono_left nhdsWithin_le_nhds)
      ((ht.tendsto.smul_const R).mono_left nhdsWithin_le_nhds)
  · exact fun t ht => pair_limit (h₁ t ht) (h₂ t ht)
  · filter_upwards [hl,hu] with r hr ha
    exact transformed (L := w.a k (-1) r) (R := w.a k 1 r) ha
      (dilate_inv P hP hr) (dilate_inv Q hQ hr)
  · simp only [v,magnify_start,Matrix.transpose_one,one_mul,mul_one]
    exact h₃.congr' (hl.mono fun r hr => by simp only [f,hi r hr])

end Weyl

end

end TruthMines.Results.WeylBlackLens
