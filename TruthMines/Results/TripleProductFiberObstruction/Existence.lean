/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductFiberObstruction.Residue

/-!
# Nonemptiness of the inducing data

The Teichmüller group has order 360. Identify it with the complex roots of
unity of order dividing 360, raise to the 72nd power and extend trivially
across 19 and the principal units. Raising a primitive fifth root to that
power preserves primitivity.
-/

noncomputable section

namespace TruthMines.Results.TripleProductFiberObstruction

open TruthMines.Results.SelfDualConverseSharpness
open TruthMines.Core.NumberTheory.Arith.Local

variable (E : Extension) [FiniteDimensional ℚ_[19] E]

private abbrev Teich := ↥(teichmullerSubgroup E)

/-- Project a multiplicative element to its Teichmüller part in the
splitting with the specified uniformizer. -/
private def angularPart (h : E ≤ unram 19) : Eˣ →* Teich E :=
  (MonoidHom.fst _ _).comp ((MonoidHom.snd _ _).comp
    (splitUnitsEquiv E (uniformizer19 E) (order_prime h)).symm.toMonoidHom)

private lemma angular_split (h : E ≤ unram 19) (n : ℤ)
    (u : Teich E) (v : proPUnits E) :
    angularPart E h (uniformizer19 E ^ n * u.val * v.val) = u := by
  let e := splitUnitsEquiv E (uniformizer19 E) (order_prime h)
  exact congrArg (fun a => a.2.1) (e.symm_apply_apply (Multiplicative.ofAdd n,u,v))

private lemma angular_one (h : E ≤ unram 19) {u : Eˣ} (hu : u ∈ proPUnits E) :
    angularPart E h u = 1 := by
  simpa using angular_split E h 0 1 ⟨u,hu⟩

private def induce (h : E ≤ unram 19) (χ : Teich E →* ℂˣ) : SmoothChar E where
  toHom := χ.comp (angularPart E h)
  smooth' := by
    refine ⟨1,le_rfl,?_⟩
    intro u hu
    rw [MonoidHom.comp_apply, angular_one E h ((mem_idealPow_one_iff E).mp hu), map_one]

private lemma induce_on_prime (h : E ≤ unram 19) (χ : Teich E →* ℂˣ) :
    (induce E h χ).toHom (uniformizer19 E) = 1 := by
  change χ (angularPart E h (uniformizer19 E)) = 1
  have ha : angularPart E h (uniformizer19 E) = 1 := by
    simpa using angular_split E h 1 1 1
  rw [ha, map_one]

private lemma fifth_character (h : E ≤ unram 19) (hd : Module.finrank ℚ_[19] E = 2) :
    ∃ (χ : Teich E →* ℂˣ) (u : Teich E), (∀ a, χ a ^ 5 = 1) ∧
      u ^ 5 = 1 ∧ IsPrimitiveRoot (χ u : ℂ) 5 := by
  have hp := Complex.isPrimitiveRoot_exp 360 (by decide)
  have hc : Nat.card (res E)ˣ = Nat.card ↥(rootsOfUnity 360 ℂ) := by
    rw [hp.card_rootsOfUnity, unit_count h, hd]
    norm_num
  let e := (teichResEquiv E).trans (mulEquivOfCyclicCardEq hc)
  let χ : Teich E →* ℂˣ :=
    (powMonoidHom 72).comp ((rootsOfUnity 360 ℂ).subtype.comp e.toMonoidHom)
  let g := hp.toRootsOfUnity
  let u := e.symm (g ^ 72)
  have he (a : Teich E) : χ a = (e a).val ^ 72 := rfl
  refine ⟨χ,u,?_,?_,?_⟩
  · intro a
    rw [he, ← pow_mul]
    exact (mem_rootsOfUnity _ _).mp (e a).property
  · apply e.injective
    rw [map_pow, map_one, show e u = g ^ 72 from e.apply_symm_apply _, ← pow_mul]
    exact Subtype.ext ((mem_rootsOfUnity _ _).mp g.property)
  · rw [he, show e u = g ^ 72 from e.apply_symm_apply _, Units.val_pow_eq_pow_val,
      rootsOfUnity.coe_pow]
    exact (hp.pow (by decide) (show 360 = 72 * 5 by decide)).pow_of_coprime 72 (by decide)

public theorem inducing_exists : Nonempty InducingData := by
  obtain ⟨E,hfin,hd,h⟩ := quadratic_exists
  obtain ⟨χ,u,hχ,hu,hp⟩ := fifth_character E h hd
  obtain ⟨ψ,hψ⟩ := exists_levelOneChar ground
  refine ⟨⟨E,hd,h,induce E h χ,induce_on_prime E h χ,?_,?_,u.val,?_,?_,ψ,hψ⟩⟩
  · intro v hv
    change χ (angularPart E h v) = 1
    rw [angular_one E h hv, map_one]
  · intro t
    exact hχ (angularPart E h t)
  · exact congrArg Subtype.val hu
  · have hθ : angularPart E h u.val = u := by simpa using angular_split E h 0 u 1
    change IsPrimitiveRoot (χ (angularPart E h u.val) : ℂ) 5
    rw [hθ]
    exact hp

end TruthMines.Results.TripleProductFiberObstruction
