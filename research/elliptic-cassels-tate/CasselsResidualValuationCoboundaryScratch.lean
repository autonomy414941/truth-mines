import CasselsNativeScalarLiftScratch
import CasselsScalarBrauerFiniteSupportScratch

set_option autoImplicit false
noncomputable section

namespace CasselsResidualValuationCoboundaryScratch

open CategoryTheory Rep groupCohomology
open TruthMines.Core.NumberTheory.Arith
open CasselsNativeScalarLiftScratch CasselsScalarObstructionLiftScratch
open CasselsUnitInflationScratch CasselsScalarBrauerFiniteSupportScratch

section Cochains

variable {G : Type} [Group G] {A B : Rep ℤ G}

/-- When a rational lift has valuation zero, the valuation of its
scalar residual is the negative coboundary of the local primitive. -/
theorem residual_valuation_is_coboundary
    (i : A ⟶ B) (ν : A →+ ℤ) (μ : B →+ ℤ)
    (hi : ∀ x, μ (i.hom x) = ν x) (hμ : ∀ g x, μ (B.ρ g x) = μ x)
    (z : cocycles₂ A) (f : cocycles₂ B) (l : G → B)
    (hVal : ∀ g h, μ (f (g,h)) = 0)
    (hz : ∀ g h, i.hom (z (g,h)) = f (g,h) - d₁ (action B) l g h) :
    ∀ g h, ν (z (g,h)) = -(μ (l h)) - (-(μ (l (g*h)))) + (-(μ (l g))) := by
  intro g h
  rw [← hi,hz,map_sub,hVal]
  simp only [d₁,action_apply,map_add,map_sub,hμ]
  abel

/-- A cocycle whose valuation is a coboundary can be replaced by one
with valuation-zero values, without changing its genuine H² class. -/
theorem exists_valuation_zero_representative
    (ν : A →+ ℤ) (j : ℤ →+ A) (hj : ∀ n, ν (j n) = n)
    (hν : ∀ g x, ν (A.ρ g x) = ν x)
    (z : cocycles₂ A) (b : G → ℤ)
    (hb : ∀ g h, ν (z (g,h)) = b h - b (g*h) + b g) :
    ∃ z₀ : cocycles₂ A, H2π A z₀ = H2π A z ∧ ∀ g h, ν (z₀ (g,h)) = 0 := by
  let l (g : G) := j (b g)
  let f (p : G × G) : A := z p - d₁ (action A) l p.1 p.2
  have hD : f ∈ cocycles₂ A := (native_cocycle_iff_d2 A f).2 (by
    intro s t u
    change d₂ (action A) (fun g h => z (g,h) - d₁ (action A) l g h) s t u = 0
    rw [d₂_sub,d₂_d₁,(native_cocycle_iff_d2 A z).1 z.prop s t u,sub_zero])
  let z₀ : cocycles₂ A := ⟨f,hD⟩
  refine ⟨z₀,?_,?_⟩
  · apply (H2π_eq_iff z₀ z).2
    refine ⟨fun g => -l g, funext (fun ⟨g,h⟩ => ?_)⟩
    change d₁ (action A) (fun g => -l g) g h =
      z (g,h) - d₁ (action A) l g h - z (g,h)
    simp only [d₁,map_neg]
    abel
  · intro g h
    change ν (z (g,h) - d₁ (action A) l g h) = 0
    simp only [map_sub,d₁,action_apply,map_add,hν,l,hj,hb,sub_self]

end Cochains

section Completion

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
variable [Algebra K L] [IsGalois K L]

private abbrev v (w : FinPlace L) := w.comap (algebraMap K L)
private abbrev isOver (w : FinPlace L) :=
  FinPlace.over (i := algebraMap K L) (w := w) rfl

/-- At an actual unramified completion, valuation-coboundary is enough
to make the scalar class vanish. In the geometric application the
coboundary is given by the valuation of the actual line primitive. -/
theorem unramified_relative_zero_of_valuation_coboundary (w : FinPlace L)
    (he : w.relE (algebraMap K L) = 1)
    (z : cocycles₂ (localRep (isOver (K := K) w)))
    (b : letI := Place.mapAlgebra (algebraMap K L) (isOver (K := K) w)
      Gal((Place.fin w).Completion/(Place.fin (v (K := K) w)).Completion) → ℤ)
    (hb : ∀ g h, w.ord (show Additive (Place.fin w).Completionˣ from z (g,h)).toMul =
      b h - b (g*h) + b g) :
    H2π (localRep (isOver (K := K) w)) z = 0 := by
  let h := isOver (K := K) w
  let := Place.mapAlgebra (algebraMap K L) h
  let A := localRep h
  let ν : A →+ ℤ := w.ordHom.toAdditive
  let j : ℤ →+ A :=
    { toFun := fun a => Additive.ofMul (w.uniformizer ^ a)
      map_zero' := by change Additive.ofMul (w.uniformizer ^ (0 : ℤ)) = _; rw [zpow_zero]; rfl
      map_add' := fun a c => congrArg Additive.ofMul (zpow_add w.uniformizer a c) }
  have hj (n : ℤ) : ν (j n) = n := by
    change w.ord (w.uniformizer ^ n) = n
    rw [FinPlace.ord_zpow,FinPlace.ord_uniformizer,mul_one]
  have hν (g : Gal((Place.fin w).Completion/(Place.fin (v (K := K) w)).Completion)) (x : A) :
      ν (A.ρ g x) = ν x :=
    ord_galois_action h g (show Additive (Place.fin w).Completionˣ from x).toMul
  obtain ⟨z₀,hz₀,hv⟩ := exists_valuation_zero_representative ν j hj hν z b hb
  exact hz₀.symm.trans (unramified_class_zero_of_unit_cocycle w he z₀ hv)

end Completion

#print axioms residual_valuation_is_coboundary
#print axioms exists_valuation_zero_representative
#print axioms unramified_relative_zero_of_valuation_coboundary

end CasselsResidualValuationCoboundaryScratch
