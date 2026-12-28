module

public import TruthMines.Results.ZetaMultiplicity.OrbitDensity
public import TruthMines.Results.ZetaMultiplicity.PrincipalBound
import all TruthMines.Results.ZetaMultiplicity.SplitTorus
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Orbits of the split torus under ambient conjugacy

For exponents realized by conjugacy on the split torus, each orbit of
nontrivial linear characters contributes at the corresponding multiple
of the principal-series degree, with a factor two for inversion.
-/

@[expose] public noncomputable section

open TruthMines.Core.NumberTheory TruthMines.Core.NumberTheory.Transcendence
open Finset
open scoped MatrixGroups Classical

namespace TruthMines.ZetaMultiplicity.Split

open Heilbronn

variable {A : Type} {X : Type} [Group X] [Fintype X]

def free (X : Type) [Group X] [Fintype X] (e : A → ℕ) : Finset X :=
  univ.filter (fun x => Function.Injective (fun a => x ^ e a) ∧ ∀ a, x ^ e a ≠ 1)

theorem mem_free {e : A → ℕ} {x : X} :
    x ∈ free X e ↔ Function.Injective (fun a => x ^ e a) ∧ ∀ a, x ^ e a ≠ 1 := by
  simp [free]

theorem free_stable (e : A → ℕ) (x : X) (hx : x ∈ free X e)
    (y : X) (hy : Subgroup.zpowers y = Subgroup.zpowers x) : y ∈ free X e := by
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp
    (show x ∈ Subgroup.zpowers y by rw [hy]; exact Subgroup.mem_zpowers _)
  obtain ⟨hi, hn⟩ := (mem_filter.mp hx).2
  refine mem_filter.mpr ⟨mem_univ _, fun a b he => hi ?_, fun a ha => hn a ?_⟩
  · dsimp only at he
    simp only [← zpow_natCast, ← zpow_mul]
    rw [mul_comm k, mul_comm k, zpow_mul, zpow_mul, zpow_natCast, zpow_natCast, he]
  · rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, ha, one_zpow]

theorem free_lower [IsCyclic X] {e : A → ℕ} (hi : Function.Injective e)
    (he : ∀ a, 0 < e a ∧ e a < Nat.card X) :
    Nat.totient (Nat.card X) ≤ (free X e).card := by
  have hc := IsCyclic.card_orderOf_eq_totient (α := X) (d := Nat.card X)
    (by rw [Nat.card_eq_fintype_card])
  rw [← hc]
  apply card_le_card
  intro x hx
  have ho : orderOf x = Nat.card X := (mem_filter.mp hx).2
  have hl (a : A) : e a < orderOf x := ho.symm ▸ (he a).2
  exact mem_filter.mpr ⟨mem_univ _, fun a b h =>
    hi (pow_injOn_Iio_orderOf (hl a) (hl b) h),
    fun a ha => (hl a).not_ge (orderOf_le_of_pow_eq_one (he a).1 ha)⟩

variable {F M : Type} [Field F] [Fintype F] [CharP F 2] [Field M] [NumberField M]
    (ρ : SL(2,F) →* Gal(M/ℚ)) (hρ : Function.Injective ρ)

omit [Fintype F] [CharP F 2] in
include hρ in
theorem power_injective {n : ℕ} (h : ∀ a : Fˣ,
    IsConj (ρ (upper a 0)) (ρ (upper (a ^ n) 0))) :
    Function.Injective (fun a : Fˣ => a ^ n) := by
  intro a b he
  have ht := h (a/b)
  dsimp only at he
  rw [div_pow, he, div_self', upper_one, map_one] at ht
  obtain ⟨g, hg⟩ := isConj_iff.mp ht
  rw [mul_inv_eq_iff_eq_mul, one_mul, mul_eq_left] at hg
  have hs := hρ (hg.trans (map_one ρ).symm)
  exact div_eq_one.mp (upper_inj (hs.trans upper_one.symm)).1

include hρ in
theorem weight_power {n : ℕ} (h : ∀ a : Fˣ,
    IsConj (ρ (upper a 0)) (ρ (upper (a ^ n) 0)))
    {s : ℂ} {v : Gal(M/ℚ) → qbar} (hv : Local (MonoidHom.id _) s v) (χ : Dual Fˣ) :
    Heilbronn.weight (v ∘ (ρ.comp (borel F).subtype)) (lift F (χ ^ n)) =
      Heilbronn.weight (v ∘ (ρ.comp (borel F).subtype)) (lift F χ) := by
  have he := power_injective ρ hρ h
  have hv' := Local.comp hv hρ
  apply Int.cast_injective (α := qbar)
  apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.card_pos (α := borel F)).ne')
  change (Nat.card (borel F) : qbar) *
    (Heilbronn.weight ((v ∘ ρ) ∘ (borel F).subtype) (lift F (χ^n)) : qbar) =
    _ * (Heilbronn.weight ((v ∘ ρ) ∘ (borel F).subtype) (lift F χ) : qbar)
  rw [weight_cast hv'.positive (borel F).subtype_injective,
    weight_cast hv'.positive (borel F).subtype_injective]
  rw [← principal, ← principal, principal_sum, principal_sum]
  apply Fintype.sum_bijective (fun a : Fˣ => a^n) ⟨he, Finite.surjective_of_injective he⟩
  intro a
  apply sum_congr rfl
  intro b _
  have hx : (v ∘ ρ) (upper a b) = (v ∘ ρ) (upper (a^n) b) := by
    by_cases ha : a = 1
    · simp [ha]
    have hn : a^n ≠ 1 := fun ht => ha (he (ht.trans (one_pow n).symm))
    have hc (x : Fˣ) (hu : x ≠ 1) : (v ∘ ρ) (upper x b) = (v ∘ ρ) (upper x 0) :=
      hv'.invariant (conj_upper x hu
        (by rw [show -(1:Fˣ) = 1 from Units.ext (CharTwo.neg_eq _)]; exact hu) b)
    exact (hc a ha).trans ((hv.invariant (h a)).trans (hc _ hn).symm)
  rw [hx, MonoidHom.pow_apply, ← map_pow, inv_pow]

include hρ in
theorem power_certificate [Fintype A] [Nonempty A] (e : A → ℕ)
    (he : ∀ i, ∀ a : Fˣ, IsConj (ρ (upper a 0)) (ρ (upper (a ^ e i) 0)))
    {n : ℕ} (hn : 2*n ≤ (Fintype.card F + 1)*Fintype.card A) :
    ((Fintype.card F : ℝ)+1) * (free (Dual Fˣ) e).card /
      (2 * ((Fintype.card Fˣ : ℝ)*Fintype.card F)) ≤ certifiedDensity M n := by
  have hs : free (Dual Fˣ) e ⊆ univ.erase 1 := by
    intro x hx
    obtain ⟨a⟩ := ‹Nonempty A›
    exact mem_erase.mpr ⟨fun h => (mem_free.mp hx).2 a (by subst x; exact @one_pow (Dual Fˣ) _ (e a)), mem_univ _⟩
  have hb : Nat.card (borel F) = _ := card_borel F
  have hc := orbit_certificate (A := A) (MonoidHom.id (Gal(M/ℚ))) (fun _ _ h => h)
    (ρ.comp (borel F).subtype) (hρ.comp (borel F).subtype_injective) (lift F)
    hs (free_stable e) (by decide : 0 < 2) hn
  rw [hb] at hc
  push_cast at hc
  apply hc
  · intro s v hv
    have hv' := Local.comp hv hρ
    simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] using!
      principal_bound (v ∘ ρ) hv'.invariant hv'.positive hv'.one
  · intro s v hv χ hχ
    obtain ⟨hi, ho⟩ := mem_free.mp hχ
    exact ⟨_, hi, fun a => ⟨mem_erase.mpr ⟨ho a, mem_univ _⟩, weight_power ρ hρ (he a) hv χ⟩⟩

end TruthMines.ZetaMultiplicity.Split
