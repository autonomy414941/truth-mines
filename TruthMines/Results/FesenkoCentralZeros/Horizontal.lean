module

public import TruthMines.Results.FesenkoCentralZeros.Epsilon
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Complex.Basic

/-!
# Vanishing from sign-minus constituents of the horizontal factors
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.FesenkoCentralZeros

open Filter Finset
open scoped Classical Topology

open TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis

theorem pole_cleared_spec (K : Type) [Field K] [NumberField K] :
    IsContinuation K (poleCleared K) :=
  (existsContinuation K).choose_spec.1

private theorem factors {K : Type} [Field K] [NumberField K] {D : ℕ}
    (hp : TwistFactors K D) :
    ∃ (G : ℂ → ℂ) (φ : Fin D → ℂ → ℂ),
    AnalyticAt ℂ G (1/2) ∧ (∀ i, AnalyticAt ℂ (φ i) (1/2) ∧ φ i (1/2) = 0) ∧
    ∀ t, poleCleared K t = G t * ∏ i, (φ i t)^2 := by
  obtain ⟨ξ, η, n, χ, f, G, hξ, hη, ht, hg, he⟩ := hp
  have hf i : Differentiable ℂ (f i) := (ht i).2.2.2.2.1
  refine ⟨G, f, hg.analyticAt _, fun i ↦ ⟨(hf i).analyticAt _, central_twist hξ hη (ht i)⟩, ?_⟩
  have hp := Differentiable.finsetProd (u := univ) (f := fun i ↦ (f i)^2)
    (fun i _ ↦ (hf i).pow 2)
  have hd : Differentiable ℂ (fun t ↦ G t * ∏ i, f i t ^ 2) := by
    simpa only [Pi.mul_def, Pi.pow_def, Finset.prod_apply] using hg.mul hp
  refine congrFun ((pole_cleared_spec K).eq_of_agrees hd ?_)
  intro s hs
  rw [he s hs]
  have htprod (i) := ((ht i).2.2.2.2.2.1 s hs).tprod_eq
  simp only [htprod]

private theorem sign_factor {φ : ℂ → ℂ} (ha : AnalyticAt ℂ φ (1/2))
    (he : φ (1/2) = 0) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g 1 ∧ ∀ᶠ s in 𝓝 (1 : ℂ), φ (s/2) = (s - 1) * g s := by
  let f : ℂ → ℂ := fun s ↦ φ (s/2)
  have hf : AnalyticAt ℂ f 1 := ha.comp (f := fun s ↦ s/2) analyticAt_id.div_const
  have hz : f 1 = 0 := he
  have ho : (↑(1 : ℕ) : ℕ∞) ≤ analyticOrderAt f 1 := by
    rw [Nat.cast_one, Order.one_le_iff_ne_zero, hf.analyticOrderAt_ne_zero]
    exact hz
  obtain ⟨g, hg, heq⟩ := (natCast_le_analyticOrderAt hf).mp ho
  exact ⟨g, hg, by simpa only [f, pow_one, smul_eq_mul] using heq⟩

theorem horizontal_order {K : Type} [Field K] [NumberField K] {D : ℕ}
    (hp : TwistFactors K D) :
    ∃ R : ℂ → ℂ, AnalyticAt ℂ R 1 ∧
      ∀ᶠ s in 𝓝 (1 : ℂ), poleCleared K (s/2) = (s - 1)^(2*D) * R s := by
  obtain ⟨G, φ, hg, hφ, he⟩ := factors hp
  choose g ha heq using fun i ↦ sign_factor (hφ i).1 (hφ i).2
  let R := fun s : ℂ ↦ G (s/2) * ∏ i, (g i s)^2
  refine ⟨R, ?_, ?_⟩
  · have hga : AnalyticAt ℂ (fun s ↦ G (s/2)) 1 :=
      hg.comp (f := fun s ↦ s/2) analyticAt_id.div_const
    have hprod := Finset.analyticAt_prod (𝕜 := ℂ) (f := fun i ↦ g i ^ 2)
      univ (fun i _ ↦ (ha i).pow 2)
    simpa only [R, Pi.mul_def, Pi.pow_def, Finset.prod_apply] using hga.mul hprod
  · filter_upwards [eventually_all.mpr heq] with s hs'
    rw [he]
    simp only [R, hs', mul_pow, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin,
      ← pow_mul]
    ring

end TruthMines.Results.FesenkoCentralZeros
