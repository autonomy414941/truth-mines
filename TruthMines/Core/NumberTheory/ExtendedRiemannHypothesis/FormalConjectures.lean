-- SPDX-License-Identifier: Apache-2.0
-- Adapted from openai/math (commit 0a7d702b) for TruthMines.Core.
-- Modified for Truth Mines. Select the Dedekind zeta statements and adapt imports and proofs to Lean 4.35.0.
/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.

This file was modified.
-/
module

import TruthMines.Core.NumberTheory.Arith.RingOfIntegers
public import TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Main
public import TruthMines.Core.NumberTheory.Arith.Place.QBot
public import TruthMines.Core.NumberTheory.Arith.Thesis.Mero

/-!
# The extended Riemann hypothesis in the formulation of Formal Conjectures

We use uniqueness of analytic continuation to pass from the pole-removed
Dedekind zeta function to the statement for every continuation.
-/

@[expose] public noncomputable section

namespace TruthMines.Core.NumberTheory

open ExtendedRiemannHypothesis Arith
open NumberField Filter
open scoped Topology Classical

namespace ERH

/-- `Z` is a Dedekind zeta function of the number field `K`: it is holomorphic away from $s = 1$
and agrees with the Dedekind zeta series of `K` on $\operatorname{Re} s > 1$, where that series
converges. Such a `Z` is uniquely determined on $\mathbb{C} \setminus \{1\}$.

Mathlib's `NumberField.dedekindZeta` is only the Dirichlet series. Outside
$\operatorname{Re} s > 1$ it takes the junk value $0$, so we quantify over continuations
instead. -/
def IsDedekindZeta (K : Type*) [Field K] [NumberField K] (Z : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ Z {1}ᶜ ∧ ∀ s : ℂ, 1 < s.re → Z s = NumberField.dedekindZeta K s

/-- The **Extended Riemann Hypothesis** for a number field $K$: every zero of (the analytic
continuation of) the Dedekind zeta function $\zeta_K$ in the critical strip
$0 < \operatorname{Re} s < 1$ has real part $\frac{1}{2}$. -/
def ExtendedRiemannHypothesis (K : Type*) [Field K] [NumberField K] : Prop :=
  ∀ Z : ℂ → ℂ, IsDedekindZeta K Z → ∀ s : ℂ, 0 < s.re → s.re < 1 → Z s = 0 → s.re = 1 / 2

-- The same ideal correspondence as Artin.Dedekind.transport, allowing K in any universe.
private theorem dedekindZeta_eq {K : Type*} [Field K] [NumberField K]
    {F : Type} [Field F] [NumberField F] (e : K ≃+* F) :
    dedekindZeta K = dedekindZeta F := by
  let f := RingOfIntegers.mapRingEquiv e
  let r := f.symm.idealComapOrderIso.toEquiv
  have he (I) : I.absNorm = (r I).absNorm := by
    rw [Ideal.absNorm_apply, Ideal.absNorm_apply]
    exact Nat.card_congr (Ideal.quotientEquiv I (r I) f (Ideal.map_comap_of_equiv f).symm).toEquiv
  exact congrArg LSeries (funext fun n => congrArg Nat.cast
    (Nat.card_congr (r.subtypeEquiv (fun I => by rw [he]))))

private theorem isDedekindZeta_of_equiv {K : Type*} [Field K] [NumberField K]
    {F : Type} [Field F] [NumberField F] (e : K ≃+* F) {g : ℂ → ℂ}
    (hc : IsContinuation F g) : IsDedekindZeta K (meromorphicZeta g) := by
  refine ⟨fun s hs => (hc.analyticAt hs).differentiableAt.differentiableWithinAt, fun s hs => ?_⟩
  rw [dedekindZeta_eq e, hc.meromorphicZeta_eq hs]

/-- Every number field, in any universe, has a continuation in the formulation of ERH. -/
theorem exists_isDedekindZeta (K : Type*) [Field K] [NumberField K] :
    ∃ Z, IsDedekindZeta K Z := by
  let ι : K →ₐ[ℚ] ℂ := IsAlgClosed.lift
  let e := ι.equivFieldRange.toRingEquiv
  let := NumberField.of_ringEquiv _ _ e
  obtain ⟨g, hg, hg1, heq, _⟩ := dedekindZeta_criticalLine ι.fieldRange
  exact ⟨meromorphicZeta g, isDedekindZeta_of_equiv e ⟨hg, hg1, heq⟩⟩

/-- The value at the pole is unconstrained. Everywhere else the continuation is unique. -/
theorem IsDedekindZeta.eqOn {K : Type*} [Field K] [NumberField K] {Z W : ℂ → ℂ}
    (hZ : IsDedekindZeta K Z) (hW : IsDedekindZeta K W) : Set.EqOn Z W {1}ᶜ := by
  refine AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
    (hZ.1.analyticOnNhd isOpen_compl_singleton) (hW.1.analyticOnNhd isOpen_compl_singleton)
    (isConnected_compl_singleton_of_one_lt_rank (by rw [Complex.rank_real_complex]; norm_num)
      (1 : ℂ)).isPreconnected (z₀ := 2) (by norm_num) ?_
  filter_upwards [eventually_one_lt_re] with z hz
  rw [hZ.2 z hz, hW.2 z hz]

/-- The **Extended Riemann Hypothesis**: for every number field $K$, all zeros of the Dedekind
zeta function $\zeta_K$ in the critical strip $0 < \operatorname{Re} s < 1$ have real part
$\frac{1}{2}$. -/
theorem extended_riemann_hypothesis (K : Type*) [Field K] [NumberField K] :
    ExtendedRiemannHypothesis K := by
  intro Z hZ s h0 h1 hs
  -- Realize K in ℂ so that we can apply the critical-line theorem in universe zero.
  let ι : K →ₐ[ℚ] ℂ := IsAlgClosed.lift
  let e := ι.equivFieldRange.toRingEquiv
  let := NumberField.of_ringEquiv _ _ e
  obtain ⟨g, hg, hg1, heq, hline⟩ := dedekindZeta_criticalLine ι.fieldRange
  have hc : IsContinuation ι.fieldRange g := ⟨hg, hg1, heq⟩
  have hEq := hZ.eqOn (isDedekindZeta_of_equiv e hc)
  have hne : s ≠ 1 := by rintro rfl; simp at h1
  exact hline s h0 h1 ((meromorphicZeta_zero_iff hne).mp ((hEq hne).symm.trans hs))

end ERH

end TruthMines.Core.NumberTheory
