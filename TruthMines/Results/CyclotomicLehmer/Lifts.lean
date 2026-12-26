module

public import TruthMines.Results.CyclotomicLehmer.Fields
public import TruthMines.Core.NumberTheory.Arith.Local.Unramified
public import TruthMines.Core.NumberTheory.Arith.Local.ModCyc

/-!
# Global Frobenius and inertia lifts

Choose one p-adic embedding to lift the automorphisms. Their restrictions
to the coefficient fields have prescribed actions at *every* embedding.
-/

@[expose] public noncomputable section

namespace TruthMines.Results.CyclotomicLehmer

open Core.NumberTheory.TotallyPadic Core.NumberTheory.Arith Polynomial Finset Local
open scoped Classical
attribute [local instance] primes_fact

variable {p : Nat.Primes} {x y : A}

abbrev Place (p : Nat.Primes) := A →+* Qpbar p.val

private lemma lift_local (ι : Place p) (g : GQp p.val) :
    ∃ θ : Aut, ∀ a, ι (θ a) = g (ι a) :=
  letI := ι.toAlgebra
  ⟨(g.restrictScalars ℚ).restrictNormal A,
    (g.restrictScalars ℚ).restrictNormal_commutes A⟩

lemma base_unram (σ : Place p) {a : A} (ha : a ∈ base p) : σ a ∈ unram p.val := by
  suffices h : base p ≤ (unram p.val).toSubfield.comap σ from h ha
  refine sup_le ?_ (Subfield.closure_le.mpr ?_)
  · intro b hb
    obtain ⟨u,hu⟩ := mem_totallyPadic.mp hb σ
    change σ b ∈ unram p.val
    rw [← hu]
    exact (unram p.val).algebraMap_mem u
  · rintro b ⟨n,hn,hb⟩
    exact root_mem_unram hn (show (σ b)^n = 1 by rw [← map_pow,hb,map_one])

private lemma fix_local (σ : Place p) (g : GQp p.val) {a : A} (ha : a ∈ totallyPadic p) :
    g (σ a) = σ a := by
  obtain ⟨u,hu⟩ := mem_totallyPadic.mp ha σ
  rw [← hu,g.commutes]

theorem lift_frobenius (p : Nat.Primes) :
    ∃ (θ : Aut) (g : GQp p.val), IsGeoFrob g p.val ∧
      ∀ (σ : Place p) (a : A), a ∈ base p → σ (θ a) = g⁻¹ (σ a) := by
  let ι : Place p := (IsAlgClosed.lift (R := ℚ)).toRingHom
  obtain ⟨g,hg⟩ := exists_geoFrob p.val
  obtain ⟨θ,hθ⟩ := lift_local ι g⁻¹
  refine ⟨θ,g,hg,fun σ ↦ ?_⟩
  let E := (σ.comp θ.toRingHom).eqLocusField (g⁻¹.toRingHom.comp σ)
  suffices h : base p ≤ E from fun _ ha ↦ h ha
  refine sup_le ?_ (Subfield.closure_le.mpr ?_)
  · intro b hb
    have he := ι.injective ((hθ b).trans (fix_local ι _ hb))
    change σ (θ b) = g⁻¹ (σ b)
    rw [he,fix_local σ _ hb]
  · rintro b ⟨n,hn,hb⟩
    have he : θ b = b^p.val := by
      apply ι.injective
      rw [hθ,map_pow,hg.root hn (show (ι b)^n = 1 by rw [← map_pow,hb,map_one])]
    change σ (θ b) = g⁻¹ (σ b)
    rw [he,map_pow,hg.root hn (show (σ b)^n = 1 by rw [← map_pow,hb,map_one])]

lemma lift_inertia {t : ℕ} (hx : IsPrimitiveRoot x (p.val^t))
    (hy : IsPrimitiveRoot y (p.val^t)) : ∃ θ : Aut, Fixes (base p) θ ∧ θ x = y := by
  let ι : Place p := (IsAlgClosed.lift (R := ℚ)).toRingHom
  obtain ⟨g,hg,he⟩ := exists_inertia_of_primitive (hx.map_of_injective ι.injective)
    (hy.map_of_injective ι.injective)
  obtain ⟨θ,hθ⟩ := lift_local ι g
  refine ⟨θ,fun a ha ↦ ι.injective ?_,ι.injective ((hθ x).trans he)⟩
  rw [hθ]
  exact (mem_unram p.val).mp (base_unram ι ha) _ hg

lemma local_inertia {t : ℕ} (σ τ : Place p)
    (h : ∀ a ∈ base p, σ a = τ a) (hx : IsPrimitiveRoot x (p.val^t)) :
    ∃ g ∈ inertia p.val, ∀ a ∈ level p t, τ a = g (σ a) := by
  obtain ⟨g,hg,he⟩ := exists_inertia_of_primitive (hx.map_of_injective σ.injective)
    (hx.map_of_injective τ.injective)
  refine ⟨g,hg,eq_on_level τ (g.toRingHom.comp σ) (fun a ha ↦ ?_) hx he.symm⟩
  exact (h a ha).symm.trans ((mem_unram p.val).mp (base_unram σ ha) _ hg).symm

end TruthMines.Results.CyclotomicLehmer
