import CasselsCyclicBrauerMixedNormKernelsScratch

set_option autoImplicit false
noncomputable section

namespace CasselsFiniteBrauerCharacterReciprocityScratch

open TruthMines.Core.NumberTheory.Arith TruthMines.Core.NumberTheory.Arith.Local
open TruthMines.Core.NumberTheory.Arith.CFT TruthMines.Core.NumberTheory.Transcendence
open CasselsCyclicLocalScalarHomScratch CasselsRationalRootNormalizationScratch
open CasselsRationalHeckeReciprocityScratch CasselsPointedUnramifiedCyclicValueScratch
open CasselsPointedCyclicBrauerKernelScratch CasselsAuxiliaryUnramifiedCharacterScratch
open CasselsCyclicBrauerMixedNormKernelsScratch

private theorem equal_of_agree_on_degree_one {A D : Type} [CommGroup A] [CommGroup D]
    (degree : A →* Multiplicative ℤ) (π : A) (h : degree π = Multiplicative.ofAdd 1)
    (α β : A →* D) (h1 : ∀ x : A, degree x = Multiplicative.ofAdd 1 → α x = β x) :
    α = β := by
  have hπ := h1 π h
  have hu (u : A) (hu : degree u = 1) : α u = β u := by
    have ha : degree (u*π) = Multiplicative.ofAdd 1 := by rw [map_mul,hu,one_mul,h]
    have he := h1 (u*π) ha
    rw [map_mul,map_mul,hπ] at he
    exact mul_right_cancel he
  apply MonoidHom.ext
  intro x
  let n := (degree x).toAdd
  have hn : degree (x / π ^ n) = 1 := by
    rw [map_div,map_zpow,h,div_eq_one]
    apply Multiplicative.toAdd.injective
    change n = (Multiplicative.ofAdd (1 : ℤ) ^ n).toAdd
    simp
  have hx := hu (x / π ^ n) hn
  rw [map_div,map_div,map_zpow,map_zpow,hπ] at hx
  exact div_left_inj.mp hx

variable {K : IntermediateField ℚ ℂ} [NumberField K]
variable {p : ℕ} [Fact p.Prime] (ι : qbar →+* Qpbar p)

local notation "v" => finPlace K ι
local notation "B" => Place.Completion (Place.fin v)

private theorem brauerScalarHom_eq_hecke_of_unramified (η : GalChar K)
    (h : η.hecke.Unramified v) :
    brauerScalarHom η ι = heckeScalarHom η ι := by
  apply equal_of_agree_on_degree_one (v).ordHom (v).uniformizer
  · exact Multiplicative.toAdd.injective (v).ord_uniformizer
  · intro a ha
    change (v).ord a = 1 at ha
    calc
      _ = (rationalRoot (pointedCyclicScalarValue η ι a)).toMul := brauerScalarHom_apply η ι a
      _ = _ := congrArg (fun x => (rationalRoot x).toMul)
        (pointedCyclicScalarValue_unramified_uniformizer η ι h a ha)

/-- The arithmetic-positive Brauer invariant of a finite cyclic scalar
equals its matched local analytic component at every finite place.
The primitive unramified auxiliary fixes the sign; the mixed norm
kernels then cover ramified as well as unramified characters. -/
theorem brauerScalarHom_eq_hecke (χ : GalChar K) :
    brauerScalarHom χ ι = heckeScalarHom χ ι := by
  let d := pointedCyclicDegree χ ι
  have hd : 0 < d := pointedCyclicDegree_pos χ ι
  letI : NeZero d := ⟨hd.ne'⟩
  obtain ⟨η,hη,hFrob⟩ := exists_auxiliary_unramified_character K ι d hd (tateRoot_pow d)
  have hηeq := brauerScalarHom_eq_hecke_of_unramified ι η hη
  apply compare_by_auxiliary_character K v d (brauerScalarHom χ ι) (heckeScalarHom χ ι)
    (brauerScalarHom η ι)
  · exact brauerScalarHom_pow_degree χ ι
  · intro a ha
    exact (congrArg (fun f : Bˣ →* qbarˣ => (f a).val) hηeq).trans
      ((heckeScalarHom_val η ι a).trans (hFrob a ha))
  · intro k a
    have hm := brauer_hecke_mixed_kernels ι χ η k a
    rwa [← hηeq] at hm

theorem pointedCyclicScalarValue_eq_matched (χ : GalChar K) (a : Bˣ) :
    pointedCyclicScalarValue χ ι a =
      (rationalComponent χ.hecke (Place.fin v) a).toAdd := by
  apply rationalRoot_injective
  apply Additive.toMul.injective
  exact (brauerScalarHom_apply χ ι a).symm.trans
    (congrArg (fun f : Bˣ →* qbarˣ => f a) (brauerScalarHom_eq_hecke ι χ))

#print axioms pointedCyclicScalarValue_eq_matched

end CasselsFiniteBrauerCharacterReciprocityScratch
