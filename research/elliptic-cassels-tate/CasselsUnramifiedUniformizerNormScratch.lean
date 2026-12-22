import CasselsPadicCyclicH2SizeScratch
import TruthMines.Core.NumberTheory.Arith.Local.Adic

open TruthMines.Core.NumberTheory.Arith.Local
open IsLocalRing IsDiscreteValuationRing CasselsRelativeLocalCharacterScratch
open CasselsPadicCyclicH2SizeScratch

set_option autoImplicit false
noncomputable section

namespace CasselsUnramifiedUniformizerNormScratch

variable {K L : Type} [NontriviallyNormedField K] [CompleteSpace K]
variable [NormedField L] [NormedAlgebra K L] [FiniteDimensional K L] [IsGalois K L]
variable [IsUltrametricDist K] [IsUltrametricDist L]

omit [IsUltrametricDist L] in
theorem norm_fieldNorm_eq_pow (x : L) :
    ‖Algebra.norm K x‖ = ‖x‖ ^ Module.finrank K L := by
  rw [← norm_algebraMap' L, Algebra.norm_eq_prod_automorphisms, norm_prod]
  have h (s : Gal(L/K)) : ‖s x‖ = ‖x‖ :=
    norm_algHom_of_isAlgebraic s.toAlgHom (Algebra.IsAlgebraic.isAlgebraic x)
  simp only [h,Finset.prod_const,Finset.card_univ,← Nat.card_eq_fintype_card,
    IsGalois.card_aut_eq_finrank]

variable [IsDiscreteValuationRing (integers K)] [IsDiscreteValuationRing (integers L)]

/-- A power of a uniformizer can be a norm from this actual unramified
extension only if its exponent is divisible by the extension degree. -/
theorem divides_of_unramified_uniformizer_power_norm
    (hm : (maximalIdeal (integers K)).map (algebraMap (integers K) (integers L)) =
      maximalIdeal (integers L))
    (π : integers K) (hπ : Irreducible π) (u : Lˣ) (i : ℤ)
    (hi : Algebra.norm K (u : L) = (π : K)^i) :
    (Module.finrank K L : ℤ) ∣ i := by
  let π' := algebraMap (integers K) (integers L) π
  have hπM := (irreducible_iff_uniformizer π).1 hπ
  have hπ' : Irreducible π' := (irreducible_iff_uniformizer π').2 (by
    rw [← hm,hπM,Ideal.map_span,Set.image_singleton])
  obtain ⟨j,hj⟩ := exists_norm_zpow hπ' u.ne_zero
  have hsame : ‖π'‖ = ‖π‖ := by
    change ‖algebraMap K L (π : K)‖ = ‖(π : K)‖
    exact norm_algebraMap' L _
  have hgood : 0 < ‖π‖ := norm_pos_iff.2 hπ.ne_zero
  have hnot : ‖π‖ ≠ 1 := fun h => hπ.not_isUnit (isUnit_iff_norm.2 h)
  have h0 : ‖π‖ ^ i = ‖π‖ ^ (j * (Module.finrank K L : ℤ)) := by
    calc
      _ = ‖Algebra.norm K (u : L)‖ := by rw [hi,norm_zpow]; rfl
      _ = ‖(u : L)‖ ^ Module.finrank K L := norm_fieldNorm_eq_pow _
      _ = _ := by rw [hj,hsame,zpow_mul,zpow_natCast]
  exact ⟨j,((zpow_right_inj₀ hgood hnot).1 h0).trans (mul_comm _ _)⟩

variable [IsCyclic Gal(L/K)]

/-- In the genuine relative cyclic H², the class of a uniformizer
has additive order the extension degree, in multiplicative notation. -/
theorem unramified_uniformizer_class_order
    (g : Gal(L/K)) (hg : ∀ s, s ∈ Subgroup.zpowers g)
    (hsize : Nat.card (relativeH2 K L) = Module.finrank K L)
    (hm : (maximalIdeal (integers K)).map (algebraMap (integers K) (integers L)) =
      maximalIdeal (integers L))
    (π : integers K) (hπ : Irreducible π) :
    orderOf (relativeClassMul K L g hg (Units.mk0 (π : K) (fun h => hπ.ne_zero (Subtype.ext h)))) = Module.finrank K L := by
  let a : Kˣ := Units.mk0 (π : K) (fun h => hπ.ne_zero (Subtype.ext h))
  let m := relativeClassMul K L g hg
  let d := orderOf (m a)
  have hD : d ∣ Module.finrank K L := hsize ▸ orderOf_dvd_natCard (m a)
  have hnorm : a^d ∈ (Units.map (Algebra.norm K (S := L))).range := by
    rw [← relativeClassMul_ker K L g hg]
    change m (a^d) = 1
    rw [map_pow]
    exact pow_orderOf_eq_one _
  obtain ⟨u,hu⟩ := hnorm
  have hv : Algebra.norm K (u : L) = (π : K)^(d : ℤ) := by
    have h : Algebra.norm K (u : L) = (π : K)^d :=
      congrArg (fun x : Kˣ => (x : K)) hu
    simpa only [zpow_natCast] using h
  have hd : (Module.finrank K L : ℤ) ∣ (d : ℤ) :=
    divides_of_unramified_uniformizer_power_norm hm π hπ u (d : ℤ) hv
  exact Nat.dvd_antisymm hD (Int.natCast_dvd_natCast.1 hd)

section Padic

/-- The order formula requires no assumed H² size for finite cyclic
p-adic towers: the genuine norm-index theorem supplies it. -/
theorem unramified_padic_uniformizer_class_order (p : ℕ) [Fact p.Prime]
    (B T : Type) [NontriviallyNormedField B] [NontriviallyNormedField T]
    [NormedAlgebra ℚ_[p] B] [NormedAlgebra ℚ_[p] T] [NormedAlgebra B T]
    [IsScalarTower ℚ_[p] B T] [FiniteDimensional ℚ_[p] B] [FiniteDimensional B T]
    [IsGalois B T] [IsCyclic Gal(T/B)] [IsUltrametricDist B] [IsUltrametricDist T]
    (g : Gal(T/B)) (hg : ∀ s, s ∈ Subgroup.zpowers g)
    (hm : (maximalIdeal (integers B)).map (algebraMap (integers B) (integers T)) =
      maximalIdeal (integers T))
    (π : integers B) (hπ : Irreducible π) :
    orderOf (relativeClassMul B T g hg
      (Units.mk0 (π : B) (fun h => hπ.ne_zero (Subtype.ext h)))) = Module.finrank B T := by
  let : FiniteDimensional ℚ_[p] T := FiniteDimensional.trans ℚ_[p] B T
  let : CompleteSpace B := FiniteDimensional.complete ℚ_[p] B
  let : ProperSpace B := FiniteDimensional.proper ℚ_[p] B
  let : ProperSpace T := FiniteDimensional.proper ℚ_[p] T
  have hsize : Nat.card (relativeH2 B T) = Module.finrank B T :=
    (cyclic_padic_H2_size p B T).2
  exact unramified_uniformizer_class_order (K := B) (L := T) g hg hsize hm π hπ

#print axioms unramified_padic_uniformizer_class_order

end Padic

#print axioms norm_fieldNorm_eq_pow
#print axioms divides_of_unramified_uniformizer_power_norm
#print axioms unramified_uniformizer_class_order

end CasselsUnramifiedUniformizerNormScratch
