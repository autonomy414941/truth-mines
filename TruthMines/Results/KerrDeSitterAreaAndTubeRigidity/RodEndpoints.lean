module

public import TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.SpatialRouthianSlice
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic

/-! # Equality cases and the horizon normalization

A vanishing initial supporting-plane defect does more than make the
first variation zero. Integrating the null Jacobi velocities gives equality
of the twist endpoints and a spatially constant log-area offset. A single
horizon collar excludes the remaining simultaneous scale. -/
@[expose] public section
noncomputable section
open Set
namespace TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.Routhian

private theorem secant {f : ℝ → ℝ} {m : ℝ}
    (h : ∀ s ∈ Icc (0:ℝ) 1, DifferentiableAt ℝ f s)
    (v : ∀ s ∈ Ioo (0:ℝ) 1, deriv f s = m) : f 1 - f 0 = m := by
  obtain ⟨s,i,e⟩ := exists_hasDerivAt_eq_slope f (fun _ => m) (show (0:ℝ)<1 by norm_num)
    (fun x hx => (h x hx).continuousAt.continuousWithinAt)
    (fun x hx => (h x (Ioo_subset_Icc_self hx)).hasDerivAt.congr_deriv (v x hx))
  simpa using e.symm

/-- The endpoints and the first spatial logarithmic derivative agree modulo
the simultaneous scale. No endpoint field equality is assumed. -/
theorem rod_endpoints {Λ μ b b' k₀ δk : ℝ} (hl : 0<Λ) (hm : μ≠0)
    {u Y : ℝ→ℝ} {X Z : Slice}
    (smooth : ∀s∈Icc (0:ℝ) 1, DifferentiableAt ℝ u s ∧ DifferentiableAt ℝ Y s ∧
      HasDerivAt (deriv u) (-wt u s*(deriv Y s)^2) s ∧ X.Regular u (deriv u) (deriv Y) s ∧
      Z.Regular u (deriv u) (deriv Y) s)
    (ends : constraint Λ μ b b' (fun s => k₀+δk*s) u X Z 0 =
      constraint Λ μ b b' (fun s => k₀+δk*s) u X Z 1)
    (vanish : rate Λ μ b' (fun s => k₀+δk*s) u X Z 0=0) :
    u 1-u 0=2*δk ∧ Y 1=Y 0 ∧ X.V 1=X.V 0 ∧ Z.V 1=Z.V 0 := by
  let k := fun s : ℝ => k₀+δk*s
  have dk (s : ℝ) : HasDerivAt k δk s := by
    simpa [k] using ((hasDerivAt_id s).const_mul δk).const_add k₀
  have d : deriv k = fun _ => δk := funext fun s => (dk s).deriv
  have ds (s : ℝ) (i : s∈Icc (0:ℝ) 1) := smooth s i
  obtain ⟨_,null⟩:=segment_rigidity hl hm (k:=k) (u:=u) (Y:=Y) (X:=X) (Z:=Z)
    (fun s i => ⟨(dk s).differentiableAt,(ds s i).1, by rw [d]; exact hasDerivAt_const s δk,
      (ds s i).2.2⟩) ends
  have vel:=null vanish
  refine ⟨secant (fun s i => (ds s i).1) (fun s i => ?_),?_,?_⟩
  · rw [←(vel s i).1, (dk s).deriv]
  · exact sub_eq_zero.mp (secant (fun s i => (ds s i).2.1) (fun s i => (vel s i).2.1))
  · constructor
    · exact sub_eq_zero.mp (secant (fun s i => (ds s i).2.2.2.1.dV.differentiableAt)
        (fun s i => ((ds s (Ioo_subset_Icc_self i)).2.2.2.1.dV.deriv).trans (vel s i).2.2.1))
    · exact sub_eq_zero.mp (secant (fun s i => (ds s i).2.2.2.2.dV.differentiableAt)
        (fun s i => ((ds s (Ioo_subset_Icc_self i)).2.2.2.2.dV.deriv).trans (vel s i).2.2.2))

/-- A zero spatial derivative makes the logarithmic scale constant along
each whole transverse line. A linear approach to zero at one rod therefore
annihilates that scale without assuming a boundary value of a logarithm. -/
theorem zero_of_horizon_normalization {a b M : ℝ} (hm : 0≤M) {f : ℝ→ℝ}
    (v : ∀x∈Ioo a b, HasDerivAt f 0 x)
    (bound : ∀x∈Ioo a b, |f x|≤M*(x-a)) : ∀ x∈Ioo a b, f x=0 := by
  have on_segment {x y : ℝ} (hx : x∈Ioo a b) (hy : y∈Ioo a b) (h : x<y) : f x=f y := by
    have inside : Icc x y ⊆ Ioo a b := fun z hz => ⟨hx.1.trans_le hz.1,hz.2.trans_lt hy.2⟩
    obtain ⟨_,_,e⟩:=exists_hasDerivAt_eq_slope f (fun _ => (0:ℝ)) h
      (fun z i => (v z (inside i)).continuousAt.continuousWithinAt)
      (fun z i => v z (inside (Ioo_subset_Icc_self i)))
    exact (sub_eq_zero.mp ((div_eq_zero_iff.mp e.symm).resolve_right (sub_ne_zero.mpr h.ne'))).symm
  intro x hx
  by_contra ne
  let t := min ((x-a)/2) (|f x|/(2*(M+1)))
  have pos : 0<t := lt_min (by linarith [hx.1]) (div_pos (abs_pos.mpr ne) (by linarith))
  have t₁ : t≤(x-a)/2 := min_le_left _ _
  have t₂ : t≤|f x|/(2*(M+1)) := min_le_right _ _
  have small : a+t<x := by linarith [hx.1]
  have iy : a+t∈Ioo a b := ⟨by linarith,small.trans hx.2⟩
  have B:=bound _ iy
  rw [on_segment iy hx small] at B
  have e:=(le_div_iff₀ (show 0<2*(M+1) by linarith)).mp t₂
  nlinarith [mul_nonneg hm pos.le]

end TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.Routhian
