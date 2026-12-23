module

public import TruthMines.Core.NumberTheory.Automorphic.Shintani.Congruence.CoefficientRings
public import TruthMines.Core.NumberTheory.Arith.Place.IntegerUniformizer
public import TruthMines.Core.NumberTheory.Arith.Place.Unramified
public import TruthMines.Core.NumberTheory.Automorphic.Shintani.FinitePlaceCompatibility
public import Mathlib.FieldTheory.Galois.NormalBasis
public import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.RingTheory.Ideal.Quotient.Index

/-!
# Unramified finite-place congruence rings

Use the existing completion of the place automorphism. Its integral
and residual actions yield a normal basis at every congruence depth.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open IsLocalRing Module NumberField MulAction
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Arith.Local

namespace TruthMines.Core.NumberTheory.Automorphic.Shintani.Congruence

section

variable {K L : Type*} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
variable {v : FinPlace K} {w : FinPlace L}

theorem actual_residue_finrank (hw : (Place.fin w).comap (algebraMap K L) = Place.fin v) :
    letI := Place.mapAlgebra (algebraMap K L) hw
    Module.finrank (res v.place.Completion) (res w.place.Completion) = w.relF (algebraMap K L) := by
  let := Place.mapAlgebra (algebraMap K L) hw
  let k := res v.place.Completion
  let l := res w.place.Completion
  let : Fintype k := Fintype.ofFinite _
  let : Fintype l := Fintype.ofFinite _
  have h := Module.card_eq_pow_finrank (K := k) (V := l)
  have hcard : Nat.card l = Nat.card k ^ w.relF (algebraMap K L) := by
    change Nat.card (res w.place.Completion) =
      Nat.card (res v.place.Completion) ^ w.relF (algebraMap K L)
    rw [w.card_res, v.card_res, FinPlace.absNorm_relF (Place.fin.inj hw)]
  have hh : Fintype.card l = Fintype.card k ^ w.relF (algebraMap K L) := by
    simpa only [Nat.card_eq_fintype_card] using hcard
  exact (Nat.pow_right_injective Fintype.one_lt_card) (h.symm.trans hh)

theorem actual_unramified_full_residue_degree
    (hw : (Place.fin w).comap (algebraMap K L) = Place.fin v)
    (he : w.relE (algebraMap K L) = 1) :
    letI := Place.mapAlgebra (algebraMap K L) hw
    Module.finrank (res v.place.Completion) (res w.place.Completion) =
      Module.finrank v.place.Completion w.place.Completion := by
  let := Place.mapAlgebra (algebraMap K L) hw
  rw [actual_residue_finrank hw, Place.finrank_eq hw, FinPlace.relDeg_fin, he, one_mul]

theorem actual_finite_congruence_ring (v : FinPlace K) (m : ℕ) :
    Finite (integers v.place.Completion ⧸ maximalIdeal (integers v.place.Completion) ^ m) := by
  let M := maximalIdeal (integers v.place.Completion)
  let : Finite (integers v.place.Completion ⧸ M) :=
    inferInstanceAs (Finite (res v.place.Completion))
  exact Ideal.finite_quotient_pow (IsNoetherian.noetherian M) m

end

section

variable {K L : Type*} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
variable {v : FinPlace K} {w : FinPlace L}

/-- Act on the integral ring by the honest completion of the
decomposition-group automorphism. -/
def actualIntegerFrob (g : stabilizer Gal(L/K) (Place.fin w)) :
    integers w.place.Completion →+* integers w.place.Completion :=
  Local.mapInt (Place.map (g.val : L →+* L) (Place.stabilizer_comap g))
    (Place.map_isometry (g.val : L →+* L) (Place.stabilizer_comap g))

omit [NumberField K] in
theorem actualIntegerFrob_intHom (g : stabilizer Gal(L/K) (Place.fin w)) (x : 𝓞 L) :
    actualIntegerFrob g (w.intHom x) = w.intHom (g.val • x) := by
  apply Subtype.ext
  rw [w.coe_intHom, actualIntegerFrob, Local.coe_mapInt, w.coe_intHom]
  change Place.map (g.val : L →+* L) (Place.stabilizer_comap g)
    (algebraMap L (Place.fin w).Completion (x : L)) =
    algebraMap L (Place.fin w).Completion ((g.val • x : 𝓞 L) : L)
  exact Place.map_algebraMap (g.val : L →+* L) (Place.stabilizer_comap g) (x : L)

/-- The arithmetic Frobenius specified by the genuine prime of the
number field reduces on the completed ring to the q-th power. -/
theorem actualIntegerFrob_residue
    (hw : (Place.fin w).comap (algebraMap K L) = Place.fin v)
    {g : Gal(L/K)} (hg : IsArithFrobAt (𝓞 K) g w.asIdeal)
    (x : integers w.place.Completion) :
    residue _ (actualIntegerFrob ⟨g, FinPlace.mem_stabilizer_of_isArithFrobAt hg⟩ x) =
      (residue _ x) ^ Nat.card (res v.place.Completion) := by
  let G : stabilizer Gal(L/K) (Place.fin w) := ⟨g, FinPlace.mem_stabilizer_of_isArithFrobAt hg⟩
  let f := Place.map (G.val : L →+* L) (Place.stabilizer_comap G)
  let hf := Place.map_isometry (G.val : L →+* L) (Place.stabilizer_comap G)
  obtain ⟨y, hy⟩ := w.red_surjective (residue _ x)
  have he : residue _ (w.intHom y) = residue _ x := hy
  have hm : (w.asIdeal.under (𝓞 K)) = v.asIdeal := by
    change (w.comap (algebraMap K L)).asIdeal = v.asIdeal
    rw [Place.fin.inj hw]
  have hq : Nat.card (𝓞 K ⧸ w.asIdeal.under (𝓞 K)) = Nat.card (res v.place.Completion) := by
    rw [hm]
    exact Nat.card_congr v.residueEquiv.toEquiv
  change residue _ (Local.mapInt f hf x) = _
  rw [← Local.mapRes_residue f hf x, ← he, Local.mapRes_residue]
  change residue _ (actualIntegerFrob G (w.intHom y)) = (w.red y) ^ _
  rw [actualIntegerFrob_intHom]
  change w.red (g • y) = (w.red y) ^ _
  have hfrob := congrArg w.residueEquiv (hg.mk_apply y)
  rw [map_pow, w.residueEquiv_mk, w.residueEquiv_mk, hq] at hfrob
  exact hfrob

end

section

variable {K L : Type*} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
variable {v : FinPlace K} {w : FinPlace L}

/-- The completion automorphism restricts to an integral-ring equivalence. -/
def actualIntegerFrobRingEquiv (g : stabilizer Gal(L/K) (Place.fin w)) :
    integers w.place.Completion ≃+* integers w.place.Completion :=
  RingEquiv.ofBijective (actualIntegerFrob g) (by
    let f := Place.map (g.val : L →+* L) (Place.stabilizer_comap g)
    let hh := Place.map_isometry (g.val : L →+* L) (Place.stabilizer_comap g)
    refine ⟨(Local.mapInt_isometry f hh).injective, ?_⟩
    intro y
    let F := Place.mapEquiv g.val.toRingEquiv (Place.stabilizer_comap g)
    obtain ⟨x, hx⟩ := F.surjective (y : w.place.Completion)
    have hfx : f x = (y : w.place.Completion) := hx
    have hn : ‖x‖ ≤ 1 := by
      rw [← Place.norm_map (g.val : L →+* L) (Place.stabilizer_comap g) x, hfx]
      exact y.prop
    exact ⟨⟨x, hn⟩, Subtype.ext hfx⟩)

/-- The genuine arithmetic action on integers fixes the base completed integers. -/
def actualIntegerFrobAlgEquiv (hw : (Place.fin w).comap (algebraMap K L) = Place.fin v)
    (g : stabilizer Gal(L/K) (Place.fin w)) :
    letI := Place.mapAlgebra (algebraMap K L) hw
    integers w.place.Completion ≃ₐ[integers v.place.Completion] integers w.place.Completion :=
  letI := Place.mapAlgebra (algebraMap K L) hw
  { actualIntegerFrobRingEquiv g with
    commutes' x := Subtype.ext ((Place.stabilizerAlgEquiv hw g).commutes (x : v.place.Completion)) }

/-- Completion on integral points is a genuine action homomorphism. -/
def actualIntegerFrobHom (hw : (Place.fin w).comap (algebraMap K L) = Place.fin v) :
    letI := Place.mapAlgebra (algebraMap K L) hw
    stabilizer Gal(L/K) (Place.fin w) →*
      (integers w.place.Completion ≃ₐ[integers v.place.Completion] integers w.place.Completion) :=
  letI := Place.mapAlgebra (algebraMap K L) hw
  { toFun := actualIntegerFrobAlgEquiv hw
    map_one' := AlgEquiv.ext fun x ↦ Subtype.ext
      (DFunLike.congr_fun ((Place.stabilizerHom hw).map_one) (x : w.place.Completion))
    map_mul' g h := AlgEquiv.ext fun x ↦ Subtype.ext
      (DFunLike.congr_fun ((Place.stabilizerHom hw).map_mul g h) (x : w.place.Completion)) }

end

section

variable {K L : Type*} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
variable {v : FinPlace K} {w : FinPlace L}

/-- The honest decomposition-group action on the actual residue field. -/
def actualResidueFrobHom (hw : (Place.fin w).comap (algebraMap K L) = Place.fin v) :
    letI := Place.mapAlgebra (algebraMap K L) hw
    stabilizer Gal(L/K) (Place.fin w) →* Gal(res w.place.Completion / res v.place.Completion) :=
  letI := Place.mapAlgebra (algebraMap K L) hw
  { toFun := fun g ↦ ResidueField.mapAlgEquiv' (actualIntegerFrobAlgEquiv hw g)
    map_one' := AlgEquiv.ext fun x ↦ by
      obtain ⟨z, rfl⟩ := residue_surjective x
      exact congrArg (residue _) (DFunLike.congr_fun ((actualIntegerFrobHom hw).map_one) z)
    map_mul' g h := AlgEquiv.ext fun x ↦ by
      obtain ⟨z, rfl⟩ := residue_surjective x
      exact congrArg (residue _) (DFunLike.congr_fun ((actualIntegerFrobHom hw).map_mul g h) z) }

/-- The given arithmetic Frobenius induces the finite-field q-power
automorphism, on the actual completion's residue fields. -/
theorem actualResidueFrobHom_arithmetic
    (hw : (Place.fin w).comap (algebraMap K L) = Place.fin v)
    {g : Gal(L/K)} (hg : IsArithFrobAt (𝓞 K) g w.asIdeal) :
    letI := Place.mapAlgebra (algebraMap K L) hw
    letI : Fintype (res v.place.Completion) := Fintype.ofFinite _
    letI : Module.Finite (res v.place.Completion) (res w.place.Completion) := Module.Finite.of_finite
    letI : Algebra.IsAlgebraic (res v.place.Completion) (res w.place.Completion) :=
      Algebra.IsAlgebraic.of_finite _ _
    actualResidueFrobHom hw ⟨g, FinPlace.mem_stabilizer_of_isArithFrobAt hg⟩ =
      FiniteField.frobeniusAlgEquivOfAlgebraic (res v.place.Completion) (res w.place.Completion) := by
  let := Place.mapAlgebra (algebraMap K L) hw
  let : Fintype (res v.place.Completion) := Fintype.ofFinite _
  let : Module.Finite (res v.place.Completion) (res w.place.Completion) := Module.Finite.of_finite
  let : Algebra.IsAlgebraic (res v.place.Completion) (res w.place.Completion) :=
    Algebra.IsAlgebraic.of_finite _ _
  apply AlgEquiv.ext
  intro x
  obtain ⟨z, rfl⟩ := residue_surjective x
  have h := actualIntegerFrob_residue hw hg z
  rw [Nat.card_eq_fintype_card] at h
  exact h

variable [IsGalois K L]

theorem actualResidueFrobHom_bijective
    (hw : (Place.fin w).comap (algebraMap K L) = Place.fin v)
    (he : w.relE (algebraMap K L) = 1) :
    letI := Place.mapAlgebra (algebraMap K L) hw
    Function.Bijective (actualResidueFrobHom hw) := by
  let := Place.mapAlgebra (algebraMap K L) hw
  let k := res v.place.Completion
  let l := res w.place.Completion
  let : Fintype k := Fintype.ofFinite _
  let : Finite l := inferInstanceAs (Finite (res w.place.Completion))
  let : Module.Finite k l := Module.Finite.of_finite
  let : Algebra.IsAlgebraic k l := Algebra.IsAlgebraic.of_finite k l
  let : IsGalois k l := inferInstance
  obtain ⟨g, hg⟩ := FinPlace.exists_isArithFrobAt K w
  let g₀ : stabilizer Gal(L/K) (Place.fin w) := ⟨g, FinPlace.mem_stabilizer_of_isArithFrobAt hg⟩
  have hF : actualResidueFrobHom hw g₀ = FiniteField.frobeniusAlgEquivOfAlgebraic k l :=
    actualResidueFrobHom_arithmetic hw hg
  have hs : Function.Surjective (actualResidueFrobHom hw) := by
    intro σ
    obtain ⟨t, ht⟩ := (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow k l).2 σ
    exact ⟨g₀ ^ t.val, by rw [map_pow, hF]; exact ht⟩
  have hc : Nat.card (stabilizer Gal(L/K) (Place.fin w)) = Nat.card (Gal(l / k)) := by
    rw [Place.card_stabilizer, FinPlace.relDeg_fin, he, one_mul, IsGalois.card_aut_eq_finrank]
    exact (actual_residue_finrank hw).symm
  exact hs.bijective_of_nat_card_le hc.le

end

section

variable {K L : Type*} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
  [IsGalois K L]
variable {v : FinPlace K} {w : FinPlace L}

/-- Lift a residue normal basis to a normal basis for the actual
completed integer ring at an unramified finite place. -/
theorem exists_actual_integral_normal_basis
    (hw : (Place.fin w).comap (algebraMap K L) = Place.fin v)
    (he : w.relE (algebraMap K L) = 1) :
    letI := Place.mapAlgebra (algebraMap K L) hw
    ∃ b : Basis (stabilizer Gal(L/K) (Place.fin w)) (integers v.place.Completion)
      (integers w.place.Completion),
      ∀ g h, actualIntegerFrobHom hw g (b h) = b (g * h) := by
  let := Place.mapAlgebra (algebraMap K L) hw
  let G := stabilizer Gal(L/K) (Place.fin w)
  let k := res v.place.Completion
  let l := res w.place.Completion
  let : Fintype G := Fintype.ofFinite _
  let : Finite l := inferInstanceAs (Finite (res w.place.Completion))
  let : Module.Finite k l := Module.Finite.of_finite
  let : IsGalois k l := inferInstance
  let : FiniteDimensional v.place.Completion w.place.Completion := Place.mapAlgebra_finite _ hw
  let e : G ≃* Gal(l/k) := MulEquiv.ofBijective (actualResidueFrobHom hw)
    (actualResidueFrobHom_bijective hw he)
  let b := (IsGalois.normalBasis k l).reindex e.toEquiv.symm
  obtain ⟨z, hz⟩ := residue_surjective (IsGalois.normalBasis k l 1)
  let x : G → integers w.place.Completion := fun g ↦ actualIntegerFrobHom hw g z
  have hx (g : G) : residue _ (x g) = b g := by
    change e g (residue _ z) = _
    rw [hz]
    change e g (IsGalois.normalBasis k l 1) =
      (IsGalois.normalBasis k l).reindex e.toEquiv.symm g
    rw [Basis.reindex_apply, Equiv.symm_symm]
    exact (IsGalois.normalBasis_apply (e g)).symm
  obtain ⟨c, hc⟩ := exists_integer_basis_with_coe b x hx (actual_unramified_full_residue_degree hw he)
  refine ⟨c, fun g h ↦ ?_⟩
  simp only [hc]
  exact DFunLike.congr_fun ((actualIntegerFrobHom hw).map_mul g h).symm z

/-- The same normal basis descends to the actual principal congruence
quotient at any depth. -/
theorem exists_actual_congruence_normal_basis
    (hw : (Place.fin w).comap (algebraMap K L) = Place.fin v)
    (he : w.relE (algebraMap K L) = 1) (m : ℕ) :
    letI := Place.mapAlgebra (algebraMap K L) hw
    let I := maximalIdeal (integers v.place.Completion) ^ m
    ∃ b : Basis (stabilizer Gal(L/K) (Place.fin w)) (integers v.place.Completion ⧸ I)
      (integers w.place.Completion ⧸ I.map
        (algebraMap (integers v.place.Completion) (integers w.place.Completion))),
      ∀ g h, quotientFrob I (actualIntegerFrobHom hw g) (b h) = b (g * h) := by
  let := Place.mapAlgebra (algebraMap K L) hw
  let I := maximalIdeal (integers v.place.Completion) ^ m
  obtain ⟨c, hc⟩ := exists_actual_integral_normal_basis hw he
  exact ⟨mappedIdealBasis I c, fun g h ↦ by rw [mappedIdealBasis_apply, quotientFrob_mk, hc,
    mappedIdealBasis_apply]⟩

end

end TruthMines.Core.NumberTheory.Automorphic.Shintani.Congruence
