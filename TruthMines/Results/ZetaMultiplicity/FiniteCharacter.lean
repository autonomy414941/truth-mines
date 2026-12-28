module

public import TruthMines.Results.ZetaMultiplicity.Fourier
import all TruthMines.Results.ZetaMultiplicity.FixedAction
import TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.LFunction.ClassFieldTheory
import TruthMines.Core.NumberTheory.Arith.Thesis.LTheory
import TruthMines.Core.NumberTheory.Arith.Artin.AnalyticContinuation

/-!
# The local character on a finite group of automorphisms

All fixed-field orders are averages of one class function. We also
retain nonnegativity and integrality for every linear character of
every subgroup.
-/

@[expose] public noncomputable section

open TruthMines.Core.NumberTheory TruthMines.Core.NumberTheory.Transcendence Arith Artin CFT NumberField
open TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis
open scoped Classical

open TruthMines.Core.NumberTheory.Arith.CosetFixedPoints

namespace TruthMines.ZetaMultiplicity.Heilbronn

variable {G M : Type} [Group G] [Field M] [NumberField M]

structure Local (ρ : G →* Gal(M/ℚ)) (s : ℂ) (v : G → qbar) : Prop where
  invariant : ∀ ⦃x y⦄, IsConj x y → v x = v y
  positive : Positive v
  fixed : ∀ {H : Type} [Group H] [Fintype H] (i : H →* G), Function.Injective i →
    coeff (v ∘ i) 1 = (multiplicity (subfield ρ i.range) s : qbar)

private theorem descend {K L : IntermediateField ℚ ℂ} [NumberField K] [NumberField L]
    [ComplexTheory] (π : GK K →* G) (hπ : Function.Surjective π) (hk : GKrel K L = π.ker)
    (s : ℂ) : ∃ v : G → qbar, (∀ g, v (π g) = theta K L s g) ∧
      ∀ ⦃x y⦄, IsConj x y → v x = v y := by
  let := normal π hk
  let v : G → qbar := fun x => theta K L s (Function.surjInv hπ x)
  have he (g : GK K) : v (π g) = theta K L s g := by
    apply Finset.sum_congr rfl
    intro i hi
    let x := Function.surjInv hπ (π g)
    have hx : g⁻¹ * x ∈ GKrel K L := by
      rw [hk, MonoidHom.mem_ker, map_mul, map_inv, Function.surjInv_eq hπ, inv_mul_cancel]
    have h := (mem_spectrum _).mp hi hx
    have hh : i.rep.ρ x = i.rep.ρ g := by
      rw [← mul_inv_cancel_left g x, map_mul, MonoidHom.mem_ker.mp h, mul_one]
    rw [← Irr.character_rep, character_apply, character_apply, hh]
  refine ⟨v, he, ?_⟩
  intro x y h
  obtain ⟨g, hg⟩ := isConj_iff.mp h
  obtain rfl : y = g*x*g⁻¹ := hg.symm
  obtain ⟨a, rfl⟩ := hπ g
  obtain ⟨b, rfl⟩ := hπ x
  rw [← map_inv, ← map_mul, ← map_mul, he, he]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Irr.character_rep, character_conj]

private theorem lift_subgroup {K E L : IntermediateField ℚ ℂ}
    (π : GK K →* G) (hπ : Function.Surjective π) (hk : GKrel K L = π.ker)
    (e : K ≤ E) {H : Type} [Group H] (i : H →* G) (hi : Function.Injective i)
    (he : GKrel K E = i.range.comap π) :
    ∃ f : GK E →* H, Function.Surjective f ∧ GKrel E L = f.ker ∧
      ∀ x, i (f x) = π (inclusion_GK e x) := by
  let g := (π.comp (inclusion_GK e)).codRestrict i.range (fun x => by
    change inclusion_GK e x ∈ i.range.comap π
    rw [← he]
    exact x.property)
  let f := (MonoidHom.ofInjective hi).symm.toMonoidHom.comp g
  have hf (x : GK E) : i (f x) = π (inclusion_GK e x) :=
    MonoidHom.apply_ofInjective_symm hi (g x)
  refine ⟨f, ?_, ?_, hf⟩
  · intro y
    obtain ⟨x, hx⟩ := hπ (i y)
    have hh : x ∈ GKrel K E := by rw [he, Subgroup.mem_comap, hx]; exact ⟨y, rfl⟩
    exact ⟨⟨x.val, hh⟩, hi ((hf _).trans hx)⟩
  · ext x
    change inclusion_GK e x ∈ GKrel K L ↔ f x = 1
    rw [hk, MonoidHom.mem_ker, ← hf, ← map_one i, hi.eq_iff]

theorem local_exists [Finite G] (ρ : G →* Gal(M/ℚ)) (hρ : Function.Injective ρ)
    (s : ℂ) : ∃ v, Local ρ s v := by
  by_cases hs : 0 < s.re ∧ s.re < 1
  · let := classFieldTheory
    let := Thesis.assemblyStepLTheory.{0}
    let := Artin.Euler.theory
    obtain ⟨K, iK, π, hπ, he⟩ := simultaneous ρ hρ
    obtain ⟨L, iL, eL, hL, zL⟩ := he ⊥
    have hk : GKrel K L = π.ker := hL
    let := normal π hk
    obtain ⟨v, hv, hc⟩ := descend π hπ hk s
    have h {H : Type} [Group H] [Fintype H] (i : H →* G) (hi : Function.Injective i)
        (χ : H →* qbar) : (∃ n : ℕ, coeff (v ∘ i) χ = n) ∧
        (χ = 1 → coeff (v ∘ i) χ = (multiplicity (subfield ρ i.range) s : qbar)) := by
      obtain ⟨E, iE, eE, hE, zE⟩ := he i.range
      have e : E ≤ L := by
        apply (GKrel_le_iff eL).mp
        rw [hL, hE]
        exact Subgroup.comap_mono bot_le
      obtain ⟨f, hf, hk', hh⟩ := lift_subgroup π hπ hk eE i hi hE
      let := normal f hk'
      simp only [multiplicity, ite_eq_left hs, ← zE]
      apply quotient_coeff f hf hk' (fun h => by simpa [h] using hs.2)
      intro x
      rw [Function.comp_apply, hh, hv, restriction eE e]
    exact ⟨v, hc, fun i hi χ => (h i hi χ).1, fun i hi => (h i hi 1).2 rfl⟩
  · refine ⟨0, fun _ _ _ => rfl, ?_, ?_⟩
    · intro H _ _ i _ χ
      exact ⟨0, by simp [coeff]⟩
    · intro H _ _ i _
      simp [coeff, multiplicity, hs]

end TruthMines.ZetaMultiplicity.Heilbronn
