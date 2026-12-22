import CasselsNativeCyclicBaseChangeScratch
import CasselsUnramifiedRelativeInvariantScratch

open CategoryTheory Rep groupCohomology
open TruthMines.Core.NumberTheory.Arith.Local
open CasselsRelativeLocalCharacterScratch CasselsPadicCyclicH2SizeScratch
open CasselsNativeCyclicBaseChangeScratch CasselsUnramifiedRelativeInvariantScratch

noncomputable section
set_option autoImplicit false

namespace CasselsUnramifiedBaseClassNormZeroScratch

theorem rangeIndex_eq_of_card_mul {G H : Type} [Group G] [Group H] [Finite H]
    (f : H →* G) (hf : Function.Injective f) (d : ℕ)
    (hd : Nat.card H * d = Nat.card G) : f.range.index = d := by
  have he : Nat.card f.range = Nat.card H := (Nat.card_congr (MonoidHom.ofInjective hf).toEquiv).symm
  have hi := f.range.index_mul_card
  rw [he,Nat.mul_comm] at hi
  exact Nat.eq_of_mul_eq_mul_left Nat.card_pos (hi.trans hd.symm)

open IsLocalRing

/-- The native relative H² restriction vanishes on the base-unit class
if the unit acquires a normalized valuation divisible by the target degree. -/
theorem native_cyclic_base_class_zero_of_target_order_mul (p : ℕ) [Fact p.Prime]
    {B T V W : Type} [Field B] [Field T] [Algebra B T] [FiniteDimensional B T]
    [IsGalois B T] [IsCyclic Gal(T/B)]
    [NontriviallyNormedField V] [NontriviallyNormedField W] [NormedAlgebra V W]
    [NormedAlgebra ℚ_[p] V] [NormedAlgebra ℚ_[p] W] [IsScalarTower ℚ_[p] V W]
    [FiniteDimensional ℚ_[p] V] [FiniteDimensional V W] [IsGalois V W] [IsCyclic Gal(W/V)]
    [IsUltrametricDist V] [IsUltrametricDist W]
    (f : Gal(W/V) →* Gal(T/B)) (hf : Function.Injective f)
    (ι : T →+* W) (β : B →+* V)
    (hι : ∀ s a, ι (f s a) = s (ι a))
    (hβ : ∀ b, ι (algebraMap B T b) = algebraMap V W (β b))
    (g : Gal(T/B)) (hg : ∀ s, s ∈ Subgroup.zpowers g)
    (g' : Gal(W/V)) (hg' : ∀ s, s ∈ Subgroup.zpowers g')
    (hpow : f g' = g ^ f.range.index)
    (hm : (maximalIdeal (integers V)).map (algebraMap (integers V) (integers W)) =
      maximalIdeal (integers W))
    (τ : integers V) (hτ : Irreducible τ) (a : Bˣ) (j : ℤ)
    (hNorm : ‖β (a : B)‖ = ‖(τ : V)‖ ^ ((Module.finrank V W : ℤ)*j)) :
    (groupCohomology.map f (coefficientUnitMap f ι hι) 2)
      ((relativeClassMul B T g hg a).toAdd) = 0 := by
  let : FiniteDimensional ℚ_[p] W := FiniteDimensional.trans ℚ_[p] V W
  let : CompleteSpace V := FiniteDimensional.complete ℚ_[p] V
  let : ProperSpace V := FiniteDimensional.proper ℚ_[p] V
  let : ProperSpace W := FiniteDimensional.proper ℚ_[p] W
  let x := Units.map β.toMonoidHom a
  have hv : normalizedOrder τ hτ x = (Module.finrank V W : ℤ)*j :=
    normalizedOrder_eq_of_norm τ hτ x _ hNorm
  have hsize := (cyclic_padic_H2_size p V W).2
  have hx : x ∈ (Units.map (Algebra.norm V (S := W))).range :=
    (unramified_norm_iff_order_dvd τ hτ hm g' hg' hsize x).2 ⟨j,hv⟩
  have hker := (relativeClassMul_ker V W g' hg').symm ▸ hx
  have he : relativeClassMul V W g' hg' x = 1 := hker
  apply Multiplicative.ofAdd.injective
  exact (native_cyclic_class_map_indexPower f hf ι β hι hβ g hg g' hg' hpow a).trans he

/-- The native relative H² restriction vanishes on the base-unit class
if the unit acquires a normalized valuation equal to the target degree. -/
theorem native_cyclic_base_class_zero_of_target_norm (p : ℕ) [Fact p.Prime]
    {B T V W : Type} [Field B] [Field T] [Algebra B T] [FiniteDimensional B T]
    [IsGalois B T] [IsCyclic Gal(T/B)]
    [NontriviallyNormedField V] [NontriviallyNormedField W] [NormedAlgebra V W]
    [NormedAlgebra ℚ_[p] V] [NormedAlgebra ℚ_[p] W] [IsScalarTower ℚ_[p] V W]
    [FiniteDimensional ℚ_[p] V] [FiniteDimensional V W] [IsGalois V W] [IsCyclic Gal(W/V)]
    [IsUltrametricDist V] [IsUltrametricDist W]
    (f : Gal(W/V) →* Gal(T/B)) (hf : Function.Injective f)
    (ι : T →+* W) (β : B →+* V)
    (hι : ∀ s a, ι (f s a) = s (ι a))
    (hβ : ∀ b, ι (algebraMap B T b) = algebraMap V W (β b))
    (g : Gal(T/B)) (hg : ∀ s, s ∈ Subgroup.zpowers g)
    (g' : Gal(W/V)) (hg' : ∀ s, s ∈ Subgroup.zpowers g')
    (hpow : f g' = g ^ f.range.index)
    (hm : (maximalIdeal (integers V)).map (algebraMap (integers V) (integers W)) =
      maximalIdeal (integers W))
    (τ : integers V) (hτ : Irreducible τ) (a : Bˣ)
    (hNorm : ‖β (a : B)‖ = ‖(τ : V)‖ ^ Module.finrank V W) :
    (groupCohomology.map f (coefficientUnitMap f ι hι) 2)
      ((relativeClassMul B T g hg a).toAdd) = 0 := by
  exact native_cyclic_base_class_zero_of_target_order_mul p f hf ι β hι hβ
    g hg g' hg' hpow hm τ hτ a 1 (by simpa only [mul_one,zpow_natCast] using hNorm)

#print axioms native_cyclic_base_class_zero_of_target_order_mul
#print axioms native_cyclic_base_class_zero_of_target_norm

end CasselsUnramifiedBaseClassNormZeroScratch
