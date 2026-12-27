module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.Selmer.Unramified
public import TruthMines.Core.NumberTheory.EllipticArithmetic.MordellWeil.Invariants
public import Mathlib.AlgebraicGeometry.EllipticCurve.LFunction
public import Mathlib.Analysis.Meromorphic.Order
public import Mathlib.Analysis.Meromorphic.TrailingCoefficient
public import Mathlib.Tactic.FieldSimp

public section

set_option autoImplicit false
noncomputable section
open Filter Topology Set
open TruthMines.Core.NumberTheory.EllipticArithmetic.Selmer
open scoped Classical

namespace Projection.Germ

def RightBranch {F : Type} [Field F] [NumberField F] (W : WeierstrassCurve F)
    (L : ℂ → ℂ) : Prop :=
  (∀ s : ℂ, 3/2 < s.re → L s = W.LSeries s) ∧
  ∀ s : ℂ, 1 < s.re → AnalyticAt ℂ L s ∧ L s ≠ 0

def FromRight (L : ℂ → ℂ) (r : ℕ) : Prop :=
  Tendsto (fun u : ℝ => (u : ℂ) * logDeriv L (1 + (u : ℂ))) (𝓝[>] 0) (𝓝 (r : ℂ))

def RadialRank {F : Type} [Field F] [NumberField F] (W : WeierstrassCurve F)
    [W.IsElliptic] : Prop :=
  ∃ L : ℂ → ℂ, RightBranch W L ∧ FromRight L (Module.finrank ℤ W.toAffine.Point)

theorem path : Tendsto (fun u : ℝ => (1:ℂ) + u) (𝓝[>] 0) (𝓝[≠] 1) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · have h : ContinuousAt (fun u : ℝ => (1:ℂ)+u) 0 := by fun_prop
    simpa using h.continuousWithinAt (s := Ioi 0) |>.tendsto
  · filter_upwards [self_mem_nhdsWithin] with u hu
    have ne : u ≠ 0 := (show 0 < u from hu).ne'
    simpa using ne

theorem residue {L : ℂ → ℂ} (hm : MeromorphicAt L 1) {n : ℤ}
    (hn : meromorphicOrderAt L 1 = n) :
    Tendsto (fun s : ℂ => (s-1)*logDeriv L s) (𝓝[≠] 1) (𝓝 (n:ℂ)) := by
  obtain ⟨f,hf,hf1,hg⟩ := (meromorphicOrderAt_eq_int_iff hm).mp hn
  have hh : ContinuousAt (logDeriv f) 1 :=
    hf.deriv.continuousAt.div hf.continuousAt hf1
  have ha : ContinuousAt (fun z : ℂ => (n : ℂ)+(z-1)*logDeriv f z) 1 := by fun_prop
  have ht : Tendsto (fun z : ℂ => (n : ℂ)+(z-1)*logDeriv f z) (𝓝[≠] 1) (𝓝 (n:ℂ)) := by
    simpa using ha.continuousWithinAt (s:={1}ᶜ) |>.tendsto
  refine ht.congr' ?_
  have h' : L =ᶠ[𝓝[≠] 1] (fun z => (z-1)^n*f z) := hg
  filter_upwards [logDeriv_congr_nhdsNE h', self_mem_nhdsWithin,
    hf.eventually_analyticAt.filter_mono nhdsWithin_le_nhds,
    (hf.continuousAt.eventually_ne hf1).filter_mono nhdsWithin_le_nhds] with z he hz hfz hnz
  have hZ : z - 1 ≠ 0 := sub_ne_zero.mpr hz
  have hd : DifferentiableAt ℂ (fun z : ℂ => z-1) z := by fun_prop
  rw [he, logDeriv_fun_mul (f:=fun z : ℂ => (z-1)^n) (g:=f) z (zpow_ne_zero _ hZ)
    hnz (hd.zpow (.inl hZ)) hfz.differentiableAt, logDeriv_fun_zpow hd]
  simp only [logDeriv_apply, deriv_sub_const, deriv_id'']
  field_simp

theorem identify {L : ℂ → ℂ} (hm : MeromorphicAt L 1)
    (hn : ∀ s : ℂ, 1 < s.re → L s ≠ 0) {r : ℕ} (hr : FromRight L r) :
    meromorphicOrderAt L 1 = (r : ℤ) ∧
    ∃ f : ℂ → ℂ, AnalyticAt ℂ f 1 ∧ f 1 ≠ 0 ∧
      (∀ᶠ z in 𝓝[≠] (1:ℂ), L z = (z-1)^r*f z) ∧
      Tendsto (fun u : ℝ => L (1+u)/(u:ℂ)^r) (𝓝[>] 0) (𝓝 (f 1)) := by
  have h : meromorphicOrderAt L 1 = (r : ℤ) := by
    cases hx : meromorphicOrderAt L 1 with
    | top =>
      obtain ⟨u,hu,ho⟩ := ((show ∀ᶠ u : ℝ in 𝓝[>] 0, 0 < u from self_mem_nhdsWithin).and
        (path.eventually (meromorphicOrderAt_eq_top_iff.mp hx))).exists
      exact (hn (1 + (u:ℂ)) (by simpa using (show 0 < u from hu)) ho).elim
    | coe n =>
      have hlim := (residue hm hx).comp path
      have he : (n : ℂ) = (r : ℂ) := by
        apply tendsto_nhds_unique _ hr
        simpa [Function.comp_def] using hlim
      have he' : n = r := by exact_mod_cast he
      rw [he']
  obtain ⟨f,hf,hf1,hg⟩ := (meromorphicOrderAt_eq_int_iff hm).mp h
  simp only [zpow_natCast, smul_eq_mul] at hg
  refine ⟨h,f,hf,hf1,hg, (hf.continuousAt.tendsto.comp (path.mono_right
    nhdsWithin_le_nhds)).congr' ?_⟩
  filter_upwards [path.eventually hg, self_mem_nhdsWithin] with u hu hp
  have hne : (u:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (show 0 < u from hp).ne'
  simp [Function.comp_apply, hu, hne]

end Projection.Germ
