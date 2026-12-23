import CasselsUnramifiedPrereq
import TruthMines.Core.NumberTheory.Arith.Local.Adic

set_option autoImplicit false
noncomputable section

namespace CasselsFiniteCompletionVerticalBaseScratch

open TruthMines.Core.NumberTheory.Arith TruthMines.Core.NumberTheory.Arith.Local
open CasselsUnitInflationScratch Place IsLocalRing

variable {L : Type} [Field L] [NumberField L]
variable (w : FinPlace L)
local notation "F" => Place.Completion (Place.fin w)
local notation "R" => integers F

/-- The coefficient uniformizer belongs to the actual integer ring
of the place completion. -/
def liftCompletionUniformizer (u : Fˣ) (h : w.ord u = 1) : R :=
  ⟨u.val,by
    have hu := w.norm_eq u
    rw [h] at hu
    change ‖(u : F)‖ ≤ 1
    rw [hu,zpow_neg_one]
    exact (inv_lt_one_of_one_lt₀ w.one_lt_step).le⟩

theorem liftCompletionUniformizer_ne_zero (u : Fˣ) (h : w.ord u = 1) :
    liftCompletionUniformizer w u h ≠ 0 := fun he =>
  u.ne_zero (congrArg (fun t : R => (t : F)) he)

theorem completion_maximalIdeal_eq_span (u : Fˣ) (h : w.ord u = 1) :
    maximalIdeal R = Ideal.span {liftCompletionUniformizer w u h} := by
  have hπ : ‖(liftCompletionUniformizer w u h : R)‖ = w.step ^ (-1 : ℤ) := by
    change ‖(u : F)‖ = _
    rw [w.norm_eq,h]
  apply le_antisymm
  · intro x hx
    rw [mem_maximalIdeal_iff_norm] at hx
    rw [mem_span_iff_norm_le,hπ]
    by_cases h0 : (x : F) = 0
    · change ‖(x : F)‖ ≤ _
      rw [h0,norm_zero]
      exact (zpow_pos w.step_pos _).le
    · obtain ⟨n,hn⟩ := w.norm_eq_step h0
      change ‖(x : F)‖ < 1 at hx
      rw [hn,← zpow_zero w.step,(zpow_right_strictMono₀ w.one_lt_step).lt_iff_lt] at hx
      change ‖(x : F)‖ ≤ _
      rw [hn,(zpow_right_strictMono₀ w.one_lt_step).le_iff_le]
      omega
  · apply (Ideal.span_singleton_le_iff_mem _).2
    rw [mem_maximalIdeal_iff_norm,hπ,zpow_neg_one]
    exact inv_lt_one_of_one_lt₀ w.one_lt_step

theorem completion_residue_ker (u : Fˣ) (h : w.ord u = 1) :
    RingHom.ker (residue R) = Ideal.span {liftCompletionUniformizer w u h} := by
  rw [ker_residue,completion_maximalIdeal_eq_span w u h]

theorem completionIntegers_isDVR :
    IsDiscreteValuationRing R :=
  dvr_of_maximalIdeal (liftCompletionUniformizer_ne_zero w w.uniformizer w.ord_uniformizer)
    (completion_maximalIdeal_eq_span w w.uniformizer w.ord_uniformizer)

variable {E : Type} [Field E] [Algebra E (Place.Completion (Place.fin w))]

/-- A norm-preserving automorphism of the completed field restricts
to its real integer ring. -/
def integerAction (σ : F ≃ₐ[E] F) (hn : ∀ x : F, ‖σ x‖ = ‖x‖) : R →+* R where
  toFun x := ⟨σ x.val,by
    change ‖σ x.val‖ ≤ 1
    rw [hn]
    exact norm_le_one x⟩
  map_one' := Subtype.ext (map_one σ)
  map_mul' a b := Subtype.ext (map_mul σ a.val b.val)
  map_zero' := Subtype.ext (map_zero σ)
  map_add' a b := Subtype.ext (map_add σ a.val b.val)

theorem integerAction_residue_eq_zero (σ : F ≃ₐ[E] F) (hn : ∀ x : F, ‖σ x‖ = ‖x‖)
    (x : R) : residue R (integerAction w σ hn x) = 0 ↔ residue R x = 0 := by
  rw [Local.residue_eq_zero_iff_norm,Local.residue_eq_zero_iff_norm]
  change ‖σ x.val‖ < 1 ↔ ‖x.val‖ < 1
  rw [hn]

theorem integerAction_fixed_of_algebraMap (σ : F ≃ₐ[E] F) (hn : ∀ x : F, ‖σ x‖ = ‖x‖)
    (x : R) (a : E) (h : (x : F) = algebraMap E F a) :
    integerAction w σ hn x = x := by
  apply Subtype.ext
  change σ x.val = x.val
  rw [h,AlgEquiv.commutes]

section ActualGalois

variable {K : Type} [Field K] [NumberField K] [Algebra K L] [IsGalois K L]
variable (v : FinPlace K) (h : (Place.fin w).comap (algebraMap K L) = Place.fin v)

/-- The completed decomposition action preserves the actual norm. -/
theorem completionGalois_norm :
    letI := Place.mapAlgebra (algebraMap K L) h
    ∀ (σ : Gal(F/(Place.fin v).Completion)) (x : F), ‖σ x‖ = ‖x‖ := by
  letI := Place.mapAlgebra (algebraMap K L) h
  intro σ x
  by_cases hx : x = 0
  · rw [hx,map_zero]
  let a : Fˣ := Units.mk0 x hx
  let b : Fˣ := Units.map σ.toRingHom.toMonoidHom a
  have ho : w.ord b = w.ord a := ord_galois_action h σ a
  change ‖b.val‖ = ‖a.val‖
  rw [w.norm_eq,w.norm_eq,ho]

end ActualGalois

#print axioms completion_maximalIdeal_eq_span
#print axioms completionGalois_norm
#print axioms integerAction_residue_eq_zero

end CasselsFiniteCompletionVerticalBaseScratch
