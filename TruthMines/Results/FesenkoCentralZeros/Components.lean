module

public import TruthMines.Results.FesenkoCentralZeros.Statement.Integral

/-!
# Removing the split-fibre poles exactly
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.FesenkoCentralZeros

open Filter Finset
open scoped Classical Topology

open Complex

theorem analytic_pow {z : ℂ} (hz : z ≠ 0) {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (x : ℂ) : AnalyticAt ℂ (fun s ↦ z ^ f s) x :=
  (hf.const_cpow (.inl hz)).analyticAt x

private theorem simple_component (q : ℕ) (hq : 1 < q) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g 1 ∧ g 1 ≠ 0 ∧
      ∀ᶠ s in 𝓝 (1 : ℂ), 1 - (q : ℂ)^(1-s) = (s-1) * g s := by
  have hn : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.zero_lt_of_lt hq))
  let f := fun s : ℂ ↦ 1 - (q : ℂ)^(1-s)
  have ha : AnalyticAt ℂ f 1 :=
    analyticAt_const.sub (analytic_pow hn (differentiable_const _ |>.sub differentiable_id) _)
  have he : HasDerivAt f (log q) 1 := by
    have h := (((hasDerivAt_id' (1 : ℂ)).const_sub (1 : ℂ)).const_cpow
      (c := (q : ℂ)) (.inl hn)).const_sub (1 : ℂ)
    simpa using h
  have hne : log (q : ℂ) ≠ 0 := by
    rw [← ofReal_natCast, ← ofReal_log (by positivity), ofReal_ne_zero]
    exact (Real.log_pos (by exact_mod_cast hq)).ne'
  have h1 : f 1 = 0 := by simp [f]
  have ho := ha.analyticOrderAt_sub_eq_one_of_deriv_ne_zero (he.deriv ▸ hne)
  simp only [h1, sub_zero] at ho
  obtain ⟨g, hg, hn, heq⟩ := (ha.analyticOrderAt_eq_natCast (n := 1)).mp (by simpa)
  refine ⟨g, hg, hn, ?_⟩
  simpa only [f, pow_one, smul_eq_mul] using heq

theorem component_order {J : ℕ} {q : Fin J → ℕ} (hq : ∀ i, 1 < q i) :
    ∃ G : ℂ → ℂ, AnalyticAt ℂ G 1 ∧ G 1 ≠ 0 ∧
      ∀ᶠ s in 𝓝 (1 : ℂ), components q s = (s-1)^J * G s := by
  choose g ha hn he using fun i ↦ simple_component (q i) (hq i)
  refine ⟨∏ i, g i, Finset.analyticAt_prod _ (fun i _ ↦ ha i), ?_, ?_⟩
  · rw [prod_apply]
    exact prod_ne_zero_iff.mpr fun i _ ↦ hn i
  · filter_upwards [eventually_all.mpr he] with s hs
    simp only [components, hs, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, prod_apply]

end TruthMines.Results.FesenkoCentralZeros
