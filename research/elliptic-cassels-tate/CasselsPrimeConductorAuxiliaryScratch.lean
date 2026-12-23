import CasselsUnramifiedSimultaneousModulusScratch
import CasselsNativeLocalAuxiliaryCharacterScratch

set_option autoImplicit false
noncomputable section

namespace CasselsPrimeConductorAuxiliaryScratch

open TruthMines.Core.NumberTheory.Arith TruthMines.Core.NumberTheory.Arith.Local
open TruthMines.Core.NumberTheory.Arith.CFT TruthMines.Core.NumberTheory.Transcendence
open CasselsUnramifiedSimultaneousModulusScratch
open scoped Classical

variable (K : IntermediateField ℚ ℂ) [NumberField K]
variable {p : ℕ} [Fact p.Prime] (ι : qbar →+* Qpbar p)

/-- A cyclotomic character with prescribed high prime-power order
at one arithmetic Frobenius and unramified at every finite
place whose residue characteristic is in the specified bound. -/
theorem exists_unramified_auxiliary_avoiding_bound (ℓ n B : ℕ)
    (hℓ : ℓ.Prime) (hpB : p ≤ B) (hB : B < ℓ^(n+2)) :
    ∃ r, r.Prime ∧ B < r ∧ ∃ η : GalChar K,
      (∀ (p' : ℕ) (hp' : Fact p'.Prime), letI := hp'
        ∀ (ι' : qbar →+* Qpbar p'), p' ≤ B →
          ∀ g : localGal K ι', g.val ∈ inertia p' → η (resK K ι' g) = 1) ∧
      ∀ g : GK K, IsGeoFrobK K ι g⁻¹ → η g = tateRoot (ℓ^(n+2)) := by
  let q := resCard K ι
  let m := ℓ^(n+2)
  have hq : 1 < q := one_lt_resCard K ι
  letI : NeZero m := ⟨pow_ne_zero _ hℓ.ne_zero⟩
  obtain ⟨r,hr,hBr,u,hU,hOrd⟩ :=
    exists_prime_modulus_with_prime_power_order q ℓ n B hq hℓ hB
  letI : NeZero r := ⟨hr.ne_zero⟩
  obtain ⟨φ,hφ⟩ := exists_char_eq u (z := tateRoot m)
    (by rw [hOrd]; exact (isPrimitiveRoot_tateRoot m).pow_eq_one)
  have hAvoid (p' : ℕ) (hp' : p'.Prime) (hp'B : p' ≤ B) : ¬ p' ∣ r := by
    intro hd
    exact ((Nat.dvd_prime hr).1 hd).elim hp'.ne_one (fun e => (not_le_of_gt hBr) (e ▸ hp'B))
  refine ⟨r,hr,hBr,Descent.cycChar K φ,?_,?_⟩
  · intro p' hp'
    letI := hp'
    intro ι' hp'B g hg
    rw [Descent.cycChar_apply]
    change φ (modCyc r (resQ ι' g.val)) = 1
    rw [modCyc_inertia ι' hg (hAvoid p' hp'.out hp'B),map_one]
  · intro g hg
    rw [Descent.cycChar_apply]
    have hG := hg.modCyc_inv (n := r) (hAvoid p Fact.out hpB)
    have hU' : modCyc r (g : GQ) = u := by
      apply Units.ext
      rw [hU]
      simpa only [Subgroup.coe_inv,inv_inv] using hG
    rw [hU',hφ]

#print axioms exists_unramified_auxiliary_avoiding_bound

end CasselsPrimeConductorAuxiliaryScratch
