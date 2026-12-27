module

public import TruthMines.Results.KerrDeSitterContact.Jets
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

public noncomputable section
open Set Filter Topology

namespace TruthMines.Results.KerrDeSitterContact.Model

variable {k : Model} {r x : ℝ}

/-- A turning point can be simple or multiple. In either case the angular
quadratic jet stays on the allowed side. -/
private theorem turning {f : ℝ → ℝ} (hd : DifferentiableAt ℝ f x) (hz : f x = 0) :
    ∀ᶠ t : ℝ in 𝓝 0, 0 ≤ f (x + t^2 / 4 * deriv f x) := by
  by_cases e : deriv f x = 0
  · simp [e,hz]
  have h := (hd.hasDerivAt.tendsto_slope.mul_const (deriv f x)).eventually
    (eventually_gt_nhds (mul_self_pos.mpr e))
  rw [eventually_nhdsWithin_iff] at h
  have c : Tendsto (fun t : ℝ => x + t^2 / 4 * deriv f x) (𝓝 0) (𝓝 x) := by
    simpa using (show ContinuousAt (fun t : ℝ => x + t^2 / 4 * deriv f x) 0 by fun_prop).tendsto
  filter_upwards [c.eventually h] with t ht
  let y := x + t^2 / 4 * deriv f x
  by_cases hy : y = x
  · change 0 ≤ f y
    rw [hy,hz]
  have p : 0 < slope f x y * deriv f x := ht hy
  have e' : slope f x y * (y-x) = f y := by
    rw [slope_def_field, div_mul_cancel₀ _ (sub_ne_zero.mpr hy),hz,sub_zero]
  change 0 ≤ f y
  rw [← e',show y-x = t^2/4 * deriv f x by unfold y; ring, mul_left_comm]
  exact mul_nonneg (by positivity) p.le

private theorem second_nonneg {f : ℝ → ℝ} (hm : IsLocalMin f 0) (hc : ContinuousAt f 0) :
    0 ≤ deriv (deriv f) 0 := by
  by_contra! hh
  have hM := isLocalMax_of_deriv_deriv_neg hh hm.deriv_eq_zero hc
  have e : f =ᶠ[𝓝 0] fun _ => f 0 := by
    filter_upwards [hm, hM] with t ht hT
    exact le_antisymm hT ht
  simp only [e.deriv.deriv_eq, deriv_const', lt_self_iff_false] at hh

private theorem inside (h : k.Shell) (hr : r ∈ Ioo k.b k.c)
    (hz : deriv k.R r = 0) {q : Event} (hq : q ∈ k.wall r) :
    ∀ᶠ t : ℝ in 𝓝 0, k.jet q (k.witness q) t ∈ k.wall r := by
  obtain ⟨⟨_,hx⟩,rfl,hn⟩ := hq
  have hb := (h.normSign hr).mp hn
  have hj := (h.angular hx).ne'
  let γ := k.jet q (k.witness q)
  have ra (t : ℝ) : (γ t).1 = q.1 := by
    unfold γ
    rw [jet_radial (h.positive _ hr).ne' hj
      (show (k.witness q).1 = 0 from rfl), hz]
    simp
  have xt : Tendsto (fun t => (γ t).2.1) (𝓝 0) (𝓝 q.2.1) := by
    simpa [γ] using (jet_cont k q (k.witness q)).snd.fst.continuousAt.tendsto (x := 0)
  have pos : ∀ᶠ t in 𝓝 0, 0 ≤ k.B q.1 (γ t).2.1 := by
    rcases hb.eq_or_lt with e | a
    · filter_upwards [turning (diffB k q.1 q.2.1) e.symm] with t ht
      simpa only [γ, jet_latitude hj hb, ← e,Real.sqrt_zero,mul_zero,add_zero] using ht
    · exact ((diffB k q.1 q.2.1).continuousAt.tendsto.comp xt).eventually
        (eventually_ge_nhds a)
  filter_upwards [pos,xt.eventually (isOpen_Ioo.eventually_mem hx)] with t hp tx
  exact ⟨⟨(ra t).symm ▸ hr,tx⟩,ra t,(h.normSign hr).mpr hp⟩

theorem Shell.obstruction (h : k.Shell) (hr : r ∈ Ioo k.b k.c) (hz : deriv k.R r = 0)
    (ex : ∃ x ∈ Ioo (-1) 1, 0 ≤ k.B r x) : k.blocked (k.wall r) := by
  obtain ⟨x,hx,hb⟩ := ex
  have pt : (r,x,0,0) ∈ k.wall r := ⟨⟨hr,hx⟩,rfl,(h.normSign hr).mpr hb⟩
  refine ⟨⟨_,pt⟩,fun _ e => e.1,?_,?_⟩
  · have : Prod.fst '' k.wall r = {r} :=
      Set.Subset.antisymm (by rintro _ ⟨q,hq,rfl⟩; exact hq.2.1)
        (singleton_subset_iff.mpr ⟨_,pt,rfl⟩)
    rw [this]
    exact isCompact_singleton
  · rintro q hq ⟨F,hF,_,hf,side,strict⟩
    have hn : 0 ≤ k.B q.1 q.2.1 := by
      rw [hq.2.1]
      exact (h.normSign hr).mp hq.2.2
    let p := k.witness q
    have ne : p ≠ 0 := fun he => one_ne_zero (congrArg (fun u : Momentum => u.2.2) he)
    have ht : Tendsto (k.jet q p) (𝓝 0) (𝓝 q) := by
      simpa using (jet_cont k q p).continuousAt.tendsto (x := 0)
    have hm : IsLocalMin (F ∘ k.jet q p) 0 := by
      filter_upwards [ht.eventually side,inside h hr hz hq] with t hs hi
      simpa only [Function.comp_apply,jet_zero,hf] using hs hi
    have neg := strict p ne (null_witness (h.angular hq.1.2).ne' hn) hm.deriv_eq_zero
    exact neg.not_ge (second_nonneg hm (by
      refine ContinuousAt.comp ?_ (jet_cont k q p).continuousAt
      rw [jet_zero]
      exact hF.continuousAt))

end TruthMines.Results.KerrDeSitterContact.Model
