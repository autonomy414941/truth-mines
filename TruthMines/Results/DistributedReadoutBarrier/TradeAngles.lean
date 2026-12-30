module
public import TruthMines.Results.DistributedReadoutBarrier.TradeTarget
public import TruthMines.Results.DistributedReadoutBarrier.TradePath
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

import Mathlib.Tactic.FieldSimp
/-! Continuity supplies the required angle sum, including coincident polynomial roots. -/

open scoped Matrix
open Finset
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev

namespace TruthMines.Results.DistributedReadoutBarrier
noncomputable section


namespace Trade

open Real Corner

variable {n : ℕ} {A B x y s p q : ℝ}

public theorem solve (n : ℕ) (r : Roots A B p q) :
    ∃ x ∈ Set.uIcc p q, ∃ s : ℝ, 0 < s ∧ s ≤ x ∧ angleSum n A B x s = π ∧
      2*B*(1-x^2) = A*(2*x^3+(1-2*x^2)*s) := by
  have pos (x s : ℝ) (hs : 0 ≤ s) (he : angleSum n A B x s = π) : 0 < s := by
    rcases hs.eq_or_lt with h|h
    · rw [← h,start] at he
      exact (pi_pos.ne he).elim
    exact h
  by_cases hn : p = q
  · subst q
    obtain ⟨s,hs,hs',he,hl⟩ := constant_angle n r
    exact ⟨p,Set.left_mem_uIcc,s,pos p s hs he,hs',he,hl⟩
  obtain ⟨hc,hp,hq,hl⟩ := path r hn
  let F x := angleSum n A B x (interpolant A B x)
  have hcont : ContinuousOn F (Set.uIcc p q) := by
    unfold F angleSum
    fun_prop
  have ht : π ∈ Set.uIcc (F p) (F q) := by
    apply Set.mem_uIcc.mpr
    left
    unfold F
    rw [hp,hq,start]
    exact ⟨pi_pos.le,target n r⟩
  obtain ⟨x,hx,he⟩ := intermediate_value_uIcc hcont ht
  obtain ⟨h1,h2,h3⟩ := hl x hx
  exact ⟨x,hx,_,pos x _ h1 he,h2,he,h3⟩

private theorem angle_identity {φ ψ : ℝ} (hp : 0 < A) (hb : 0 < B)
    (hx : 0 < x) (hφ : 0 < φ ∧ φ < π) (hψ : 0 < ψ ∧ ψ < π)
    (h1 : cos φ = 1-x*s) (h2 : B*(1-cos ψ) = A*(1-x^2)*s)
    (hl : 2*B*(1-x^2) = A*(2*x^3+(1-2*x^2)*s)) :
    B*sin ψ = A*x*sin φ := by
  have h3 : 1-cos ψ = A*(1-x^2)*s/B := (eq_div_iff hb.ne').mpr (by linarith)
  have h4 : cos ψ = 1-A*(1-x^2)*s/B := by linarith
  have h5 := sin_pos_of_pos_of_lt_pi hφ.1 hφ.2
  have h6 := sin_pos_of_pos_of_lt_pi hψ.1 hψ.2
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow,mul_pow (A*x), sin_sq, sin_sq, h1,h4]
  field_simp
  linarith only [congrArg (fun z : ℝ => A*s*z) hl]

public theorem construct (r : Roots A B p q) (hx : x ∈ Set.uIcc p q)
    (hs : 0 < s) (hs' : s ≤ x) (he : angleSum n A B x s = π)
    (hl : 2*B*(1-x^2) = A*(2*x^3+(1-2*x^2)*s)) :
    ∃ θ φ ψ G, Balanced n A B x θ φ ψ G := by
  obtain ⟨hx0,hx1⟩ := r.inside hx
  have ha := r.ap
  have hb := r.bp
  let θ := arccos (1-s)
  let φ := arccos (1-x*s)
  let ψ := arccos (1-A*(1-x^2)*s/B)
  have hθ : 0 < θ ∧ θ < π :=
    ⟨arccos_pos.mpr (by linarith),arccos_lt_pi.mpr (by linarith)⟩
  have hxs : x*s < 1 := (mul_lt_mul_of_pos_right hx1 hs).trans_le
    (by linarith)
  have hφ : 0 < φ ∧ φ < π :=
    ⟨arccos_pos.mpr (by linarith [mul_pos hx0 hs]),arccos_lt_pi.mpr (by linarith)⟩
  have he' : n*θ + 2*φ + ψ = π := he
  have hp : 0 < 1-x^2 := by nlinarith
  have hψ : 0 < ψ ∧ ψ < π := by
    refine ⟨arccos_pos.mpr (by linarith [show 0 < A*(1-x^2)*s/B by positivity]),?_⟩
    linarith only [he',hφ.1,mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) hθ.1.le]
  have h1 : cos θ = 1-s := cos_arccos (by linarith) (by linarith)
  have h2 : cos φ = 1-x*s := cos_arccos (by linarith) (by linarith [mul_pos hx0 hs])
  have h3 : B*(1-cos ψ) = A*(1-x^2)*s := by
    rw [show cos ψ = _ from cos_arccos (arccos_lt_pi.mp hψ.2).le (arccos_pos.mp hψ.1).le]
    field_simp
    ring
  refine ⟨θ,φ,ψ,A*x*sin φ / sin θ,ha,hb,hx0,hx1,hθ,hφ,hψ,he',?_,?_,
    angle_identity ha hb hx0 hφ hψ h2 h3 hl,?_⟩
  · rw [h1,h2]
    ring
  · rw [h1,sub_sub_cancel,h3]
  · exact div_mul_cancel₀ _ (sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).ne'

end Trade

end
end TruthMines.Results.DistributedReadoutBarrier
