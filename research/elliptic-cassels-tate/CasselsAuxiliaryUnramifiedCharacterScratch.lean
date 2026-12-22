import CasselsReciprocityCharacterNormalizationScratch
import TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.LFunction.ClassFieldTheory
import TruthMines.Core.NumberTheory.Arith.CFT.Twisting

set_option autoImplicit false
noncomputable section

namespace CasselsAuxiliaryUnramifiedCharacterScratch

open TruthMines.Core.NumberTheory.Arith TruthMines.Core.NumberTheory.Arith.CFT
open TruthMines.Core.NumberTheory.Arith.Local TruthMines.Core.NumberTheory.Transcendence
open TruthMines.Core.NumberTheory.Arith.CFT.Descent

variable (K : IntermediateField ℚ ℂ) [NumberField K]

/-- An auxiliary global cyclotomic character unramified at the selected
finite place can take any prescribed root-of-unity value on arithmetic
Frobenius, and hence on every actual local uniformizer. -/
theorem exists_auxiliary_unramified_character {p : ℕ} [Fact p.Prime]
    (ι : qbar →+* Qpbar p) (d : ℕ) (hd : 0 < d) {z : qbar} (hz : z ^ d = 1) :
    ∃ η : GalChar K, η.hecke.Unramified (finPlace K ι) ∧
      ∀ x : (Place.fin (finPlace K ι)).Completionˣ, (finPlace K ι).ord x = 1 →
        η.hecke.component (Place.fin (finPlace K ι)) x = z := by
  let : Full := TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.classFieldTheory
  obtain ⟨σ,hσ⟩ := exists_geoFrobK K ι
  let g : GK K := σ⁻¹
  have hg : IsGeoFrobK K ι g⁻¹ := by simpa only [g,inv_inv] using hσ
  obtain ⟨m,_,φ,hm,hφ⟩ := exists_cycChar_value_on_frob hg d hd hz
  let η := cycChar K φ
  have hU : η.hecke.Unramified (finPlace K ι) :=
    (η.match_hecke.unramified_iff ι).2 fun s hs => by
      change φ (modCyc m (resQ ι (s : GQp p))) = 1
      rw [modCyc_inertia ι hs hm,map_one]
  refine ⟨η,hU,fun x hx => ?_⟩
  rw [hU.component_eq,hx,zpow_one]
  exact (η.match_hecke.euler ι hU hg).trans hφ

/-- At the actual finite completion the canonical primitive root
generates every possible value of the cyclic character. -/
theorem compare_by_auxiliary_character (v : FinPlace K) (d : ℕ) [NeZero d]
    (α β η : (Place.fin v).Completionˣ →* qbarˣ)
    (hα : ∀ x, (α x).val ^ d = 1)
    (hη : ∀ x, v.ord x = 1 → (η x).val = tateRoot d)
    (hKernel : ∀ (k : ℤ) (x : (Place.fin v).Completionˣ),
      α x / η x ^ k = 1 ↔ β x / η x ^ k = 1) :
    α = β := by
  apply CasselsReciprocityCharacterNormalizationScratch.match_on_all_of_mixed_kernels
    v.ordHom v.uniformizer _ α β η _ hKernel
  · exact Multiplicative.toAdd.injective v.ord_uniformizer
  · intro x hx
    have hx' : v.ord x = 1 := congrArg Multiplicative.toAdd hx
    obtain ⟨a,ha⟩ := exists_tateChar (hα x)
    obtain ⟨k,rfl⟩ := ZMod.intCast_surjective a
    refine ⟨k,Units.ext ?_⟩
    rw [Units.val_zpow_eq_zpow_val,hη x hx',← tateChar_intCast,ha]

#print axioms exists_cycChar_value_on_frob
#print axioms compare_by_auxiliary_character
#print axioms exists_auxiliary_unramified_character

end CasselsAuxiliaryUnramifiedCharacterScratch
