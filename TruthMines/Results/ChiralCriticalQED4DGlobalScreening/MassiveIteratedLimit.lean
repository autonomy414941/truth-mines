/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.RegularizedBrillouinLimit
public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.SteinScalarODE

/-! # The ordered limits in the massive Cramér–Rao and Stein inequalities -/

@[expose] public section
noncomputable section
namespace TruthMines.Results.ChiralCriticalQED4DGlobalScreening

open Filter Topology

private theorem eventual_lower_iterated (a : ℕ→ℕ→ℝ) (A Y : ℕ→ℝ) (x : ℝ)
    (hA : Tendsto A atTop (𝓝 x)) (ha : ∀ m,Tendsto (a m) atTop (𝓝 (A m)))
    (h : ∀ m,∀ᶠ n in atTop,a m n≤Y n) (ε : ℝ) (hε : 0<ε) :
    ∀ᶠ n in atTop,x-ε≤Y n := by
  have hm : ∀ᶠ m in atTop,x-ε/2<A m := hA.eventually_const_lt (by linarith)
  obtain ⟨m,hm⟩ := hm.exists
  have hn := (ha m).eventually_const_lt (show x-ε<A m by linarith)
  exact (hn.and (h m)).mono fun n hn ↦ hn.1.le.trans hn.2

private theorem eventual_upper_iterated (a : ℕ→ℕ→ℝ) (A Y : ℕ→ℝ) (x : ℝ)
    (hA : Tendsto A atTop (𝓝 x)) (ha : ∀ m,Tendsto (a m) atTop (𝓝 (A m)))
    (h : ∀ m,∀ᶠ n in atTop,Y n≤a m n) (ε : ℝ) (hε : 0<ε) :
    ∀ᶠ n in atTop,Y n≤x+ε := by
  have hm : ∀ᶠ m in atTop,A m<x+ε/2 := hA.eventually_lt_const (by linarith)
  obtain ⟨m,hm⟩ := hm.exists
  have hn := (ha m).eventually_lt_const (show A m<x+ε by linarith)
  exact ((h m).and hn).mono fun n hn ↦ hn.1.trans hn.2.le

/-- Fixed regulator first, continuum momentum integral second, and
zero regulator last. This lemma only takes finite inequalities as
inputs; no interchange of volume and regulator limits is made. -/
theorem massive_iterated_comparison (Q b : ℝ) (hb : 0≤b)
    (a : ℕ→ℕ→ℝ) (A V err : ℕ→ℝ) (Ycos Yexp Ysq : ℕ→ℝ)
    (ha : ∀ m,Tendsto (a m) atTop (𝓝 (A m)))
    (hA : Tendsto A atTop (𝓝 Q)) (hV : Tendsto V atTop (𝓝 Q))
    (herr : Tendsto err atTop (𝓝 0))
    (hFinite : ∀ m,∀ᶠ n in atTop,
      a m n/(1+b+err n/regulatorSequence m)≤Ysq n ∧
      |Ycos n-Real.exp (-(1/2:ℝ)*a m n)|≤
        Real.sqrt (V n-a m n)+Real.sqrt ((b+err n/regulatorSequence m)*a m n) ∧
      Real.exp ((1/2:ℝ)*a m n)-Real.exp (V n)*
        (Real.sqrt (V n-a m n)+Real.sqrt ((b+err n/regulatorSequence m)*a m n))≤Yexp n)
    (ε : ℝ) (hε : 0<ε) :
    ∀ᶠ n in atTop,
      Q/(1+b)-ε≤Ysq n ∧
      |Ycos n-Real.exp (-(1/2:ℝ)*Q)|≤Real.sqrt (b*Q)+ε ∧
      Real.exp ((1/2:ℝ)*Q)-Real.exp Q*Real.sqrt (b*Q)-ε≤Yexp n := by
  have hden : 1+b≠0 := by linarith
  let E (m n : ℕ) := b+err n/regulatorSequence m
  have hE (m : ℕ) : Tendsto (E m) atTop (𝓝 b) := by
    have h := (tendsto_const_nhds (x := b)).add (herr.div_const (regulatorSequence m))
    simpa [E] using h
  let F (m n : ℕ) := Real.sqrt (V n-a m n)+Real.sqrt (E m n*a m n)
  let Flim (m : ℕ) := Real.sqrt (Q-A m)+Real.sqrt (b*A m)
  have hF (m : ℕ) : Tendsto (F m) atTop (𝓝 (Flim m)) :=
    (Real.continuous_sqrt.continuousAt.tendsto.comp (hV.sub (ha m))).add
      (Real.continuous_sqrt.continuousAt.tendsto.comp ((hE m).mul (ha m)))
  have hFlim : Tendsto Flim atTop (𝓝 (Real.sqrt (b*Q))) := by
    have h := (Real.continuous_sqrt.continuousAt.tendsto.comp
      ((tendsto_const_nhds (x := Q)).sub hA)).add
      (Real.continuous_sqrt.continuousAt.tendsto.comp ((tendsto_const_nhds (x := b)).mul hA))
    simpa [Flim] using h
  have hsq : ∀ᶠ n in atTop,Q/(1+b)-ε≤Ysq n :=
    eventual_lower_iterated (fun m n ↦ a m n/(1+E m n)) (fun m ↦ A m/(1+b)) Ysq (Q/(1+b))
      (hA.div_const _) (fun m ↦ (ha m).div ((tendsto_const_nhds (x := (1:ℝ))).add (hE m)) hden)
      (fun m ↦ (hFinite m).mono fun n h ↦ by simpa [E,add_assoc] using h.1) ε hε
  let D (m n : ℕ) := F m n+|Real.exp (-(1/2:ℝ)*a m n)-Real.exp (-(1/2:ℝ)*Q)|
  let Dlim (m : ℕ) := Flim m+|Real.exp (-(1/2:ℝ)*A m)-Real.exp (-(1/2:ℝ)*Q)|
  have hD (m : ℕ) : Tendsto (D m) atTop (𝓝 (Dlim m)) :=
    (hF m).add (((Real.continuous_exp.continuousAt.tendsto.comp
      ((tendsto_const_nhds (x := (-(1/2:ℝ)))).mul (ha m))).sub tendsto_const_nhds).abs)
  have hDlim : Tendsto Dlim atTop (𝓝 (Real.sqrt (b*Q))) := by
    have h := hFlim.add (((Real.continuous_exp.continuousAt.tendsto.comp
      ((tendsto_const_nhds (x := (-(1/2:ℝ)))).mul hA)).sub
        (tendsto_const_nhds (x := Real.exp (-(1/2:ℝ)*Q)))).abs)
    simpa [Dlim] using h
  have hcos : ∀ᶠ n in atTop,
      |Ycos n-Real.exp (-(1/2:ℝ)*Q)|≤Real.sqrt (b*Q)+ε := by
    apply eventual_upper_iterated D Dlim _ _ hDlim hD _ ε hε
    intro m
    filter_upwards [hFinite m] with n hn
    unfold D F E
    exact (abs_sub_le _ (Real.exp (-(1/2:ℝ)*a m n)) _).trans (add_le_add_left hn.2.1 _)
  let G (m n : ℕ) := Real.exp ((1/2:ℝ)*a m n)-Real.exp (V n)*F m n
  let Glim (m : ℕ) := Real.exp ((1/2:ℝ)*A m)-Real.exp Q*Flim m
  have hG (m : ℕ) : Tendsto (G m) atTop (𝓝 (Glim m)) :=
    (Real.continuous_exp.continuousAt.tendsto.comp ((tendsto_const_nhds (x := (1/2:ℝ))).mul (ha m))).sub
      ((Real.continuous_exp.continuousAt.tendsto.comp hV).mul (hF m))
  have hGlim : Tendsto Glim atTop (𝓝 (Real.exp ((1/2:ℝ)*Q)-Real.exp Q*Real.sqrt (b*Q))) :=
    (Real.continuous_exp.continuousAt.tendsto.comp ((tendsto_const_nhds (x := (1/2:ℝ))).mul hA)).sub
      (tendsto_const_nhds.mul hFlim)
  have hexp := eventual_lower_iterated G Glim Yexp _ hGlim hG
    (fun m ↦ (hFinite m).mono fun n h ↦ h.2.2) ε hε
  exact hsq.and (hcos.and hexp)

end TruthMines.Results.ChiralCriticalQED4DGlobalScreening
