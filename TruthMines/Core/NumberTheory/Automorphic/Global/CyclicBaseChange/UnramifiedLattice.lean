/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Shintani.Congruence.IntegralDescent
public import TruthMines.Core.NumberTheory.Automorphic.IntegralLattice
public import TruthMines.Core.NumberTheory.Automorphic.Shintani.Congruence.FinitePlaces

/-!
Unramified cyclic descent of invariant integral right cosets and the Galois hull of a lattice.
-/

@[expose] public section
set_option autoImplicit false

noncomputable section
open Matrix NumberField Set Function MulAction IsLocalRing
open scoped Classical
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Arith.Local
namespace TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.UnramifiedLattice
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.Shintani
open TruthMines.Core.NumberTheory.Automorphic.Shintani.Congruence
open TruthMines.Core.NumberTheory.Automorphic.Shintani.Congruence.IntegralDescent TruthMines.Core.NumberTheory.Automorphic.IntegralLattice
variable {K L : Type*} [Field K] [Field L] [NumberField K] [NumberField L]
    [Algebra K L] [IsGalois K L] {v : FinPlace K} {w : FinPlace L}
variable (hw : (Place.fin w).comap (algebraMap K L) = Place.fin v)
local notation "D" => MulAction.stabilizer Gal(L/K) (Place.fin w)
local notation "F" => v.place.Completion
local notation "E" => w.place.Completion
local notation "R" => integers F
local notation "W" => integers E
variable {n : ℕ}
local notation "G" => GeneralLinearGroup (Fin n) E
local notation "B" => GeneralLinearGroup (Fin n) F
local notation "V" => Fin n → E

def localGLAction (s : D) (g : G) : G :=
  letI := Place.mapAlgebra (algebraMap K L) hw
  GeneralLinearGroup.map (Place.stabilizerEquiv hw s).toRingHom g

theorem localVector_mem_lattice_iff (s : D) (g : G) (x : V) :
    localVectorAction hw n s x ∈ matrixLattice (localGLAction hw s g) ↔ x ∈ matrixLattice g := by
  let := Place.mapAlgebra (algebraMap K L) hw
  rw [mem_matrixLattice_iff,mem_matrixLattice_iff]
  let ρ := Place.stabilizerEquiv hw s
  have heq : (localGLAction hw s g).inv *ᵥ localVectorAction hw n s x =
      fun i => ρ ((g.inv *ᵥ x) i) := by
    funext i
    exact (RingHom.map_mulVec ρ.toRingHom g.inv x i).symm
  rw [heq]
  apply forall_congr'
  intro i
  change ρ ((g.inv *ᵥ x) i) ∈ W ↔ (g.inv *ᵥ x) i ∈ W
  rw [mem_integers,mem_integers]
  change ‖Place.map s.val.toRingHom (Place.stabilizer_comap s) ((g.inv *ᵥ x) i)‖ ≤ 1 ↔ _
  rw [show ‖Place.map s.val.toRingHom (Place.stabilizer_comap s) ((g.inv *ᵥ x) i)‖ =
      ‖(g.inv *ᵥ x) i‖ from (Place.map_isometry s.val.toRingHom _).norm_map_of_map_zero (map_zero _) _]

/-- Genuine fixed right cosets for the integral hyperspecial subgroup all
come from the base completion. -/
theorem exists_base_of_fixed_coset (he : w.relE (algebraMap K L) = 1) (g : G)
    (h : ∀ s : D, g⁻¹ * localGLAction hw s g ∈ integralSubgroup n (integers E).toSubring) :
    ∃ a : B, g⁻¹ * GeneralLinearGroup.map (Place.map (algebraMap K L) hw) a ∈
      integralSubgroup n (integers E).toSubring := by
  have hstable (s : D) (x : V) (hx : x∈matrixLattice g) :
      localVectorAction hw n s x ∈ matrixLattice g := by
    rw [(matrixLattice_eq_iff g (localGLAction hw s g)).mpr (h s)]
    exact (localVector_mem_lattice_iff hw s g x).mpr hx
  obtain ⟨a,ha⟩ := exists_descended_GL hw he n (matrixLattice g)
    (matrixLattice_fg g) (matrixLattice_full g) hstable
  refine ⟨a,(matrixLattice_eq_iff _ _).mp ?_⟩
  exact ha.symm

@[simp] theorem localGLAction_one (g : G) : localGLAction hw (1:D) g = g := by
  let := Place.mapAlgebra (algebraMap K L) hw
  change glCoefficients n (Place.stabilizerEquiv hw (1:D)) g = _
  rw [map_one,map_one,MulAut.one_apply]

theorem localGLAction_comp (s t : D) (g : G) :
    localGLAction hw (s*t) g = localGLAction hw s (localGLAction hw t g) := by
  let := Place.mapAlgebra (algebraMap K L) hw
  change glCoefficients n (Place.stabilizerEquiv hw (s*t)) g = _
  rw [map_mul,map_mul,MulAut.mul_apply]
  rfl

theorem localGLAction_mul (s : D) (g h : G) :
    localGLAction hw s (g*h) = localGLAction hw s g * localGLAction hw s h := by
  let := Place.mapAlgebra (algebraMap K L) hw
  exact map_mul (GeneralLinearGroup.map (Place.stabilizerEquiv hw s).toRingHom) g h

theorem localGLAction_inv (s : D) (g : G) :
    localGLAction hw s g⁻¹ = (localGLAction hw s g)⁻¹ := by
  let := Place.mapAlgebra (algebraMap K L) hw
  exact map_inv (GeneralLinearGroup.map (Place.stabilizerEquiv hw s).toRingHom) g

local notation "H" => integralSubgroup n (ValuationSubring.toSubring (integers E))

theorem localGLAction_integral_iff (s : D) (g : G) :
    localGLAction hw s g ∈ H ↔ g ∈ H := by
  let := Place.mapAlgebra (algebraMap K L) hw
  let ρ := Place.stabilizerEquiv hw s
  have hρ (x : E) : ρ x ∈ W ↔ x ∈ W := by
    rw [mem_integers,mem_integers]
    change ‖Place.map s.val.toRingHom (Place.stabilizer_comap s) x‖ ≤ 1 ↔ _
    rw [show ‖Place.map s.val.toRingHom (Place.stabilizer_comap s) x‖ = ‖x‖ from
      (Place.map_isometry s.val.toRingHom _).norm_map_of_map_zero (map_zero _) x]
  simp only [integralSubgroup_eq_matrix_units,Submonoid.mem_units_iff]
  change ((∀ i j,ρ (g.val i j)∈W) ∧ (∀ i j,ρ (g.inv i j)∈W)) ↔ _
  simp only [hρ]
  rfl

theorem fixed_coset_all_of_generator (s : D) (hs : Subgroup.zpowers s=⊤) (g : G)
    (hg : g⁻¹*localGLAction hw s g ∈ H) (t : D) :
    g⁻¹*localGLAction hw t g ∈ H := by
  let J : Subgroup D :=
    { carrier := {r | g⁻¹ * localGLAction hw r g ∈ H}
      one_mem' := by simp
      mul_mem' := by
        intro r q hr hq
        change g⁻¹ * localGLAction hw (r*q) g ∈ H
        have he : g⁻¹ * localGLAction hw (r*q) g =
          (g⁻¹ * localGLAction hw r g) * localGLAction hw r (g⁻¹ * localGLAction hw q g) := by
          rw [localGLAction_comp,localGLAction_mul,localGLAction_inv]
          group
        rw [he]
        exact (H).mul_mem hr ((localGLAction_integral_iff hw r _).mpr hq)
      inv_mem' := by
        intro r hr
        change g⁻¹ * localGLAction hw r⁻¹ g ∈ H
        have he : localGLAction hw r⁻¹ ((g⁻¹ * localGLAction hw r g)⁻¹) =
            g⁻¹ * localGLAction hw r⁻¹ g := by
          rw [localGLAction_inv,localGLAction_mul,localGLAction_inv,← localGLAction_comp,
            inv_mul_cancel,localGLAction_one]
          group
        rw [←he]
        exact (localGLAction_integral_iff hw r⁻¹ _).mpr ((H).inv_mem hr) }
  have hJ : Subgroup.zpowers s ≤ J := Subgroup.zpowers_le.mpr hg
  rw [hs] at hJ
  exact hJ (Subgroup.mem_top t)

theorem arithmeticFrob_generator (he : w.relE (algebraMap K L) = 1)
    {s : Gal(L/K)} (hs : IsArithFrobAt (𝓞 K) s w.asIdeal) :
    Subgroup.zpowers (⟨s,FinPlace.mem_stabilizer_of_isArithFrobAt hs⟩ : D)=⊤ := by
  apply top_unique
  intro t _
  have ht : t.val ∈ Subgroup.zpowers s := by
    rw [← FinPlace.stabilizer_of_isArithFrobAt he hs]
    exact t.prop
  obtain ⟨k,hk⟩ := Subgroup.mem_zpowers_iff.mp ht
  exact Subgroup.mem_zpowers_iff.mpr ⟨k,Subtype.ext hk⟩

theorem localNorm_integral (s : D) (g : G) (hg : g ∈ H) (k : ℕ) :
    letI := Place.mapAlgebra (algebraMap K L) hw
    twistedNorm (glCoefficients n (Place.stabilizerEquiv hw s)) k g ∈ H := by
  let := Place.mapAlgebra (algebraMap K L) hw
  induction k with
  | zero => exact (H).one_mem
  | succ k ih =>
    rw [twistedNorm]
    apply (H).mul_mem ih
    have hpow : (glCoefficients n (Place.stabilizerEquiv hw s) ^ k) g =
        localGLAction hw (s^k) g := by
      change _ = glCoefficients n (Place.stabilizerEquiv hw (s^k)) g
      rw [map_pow,map_pow]
    rw [hpow]
    exact (localGLAction_integral_iff hw (s^k) g).mpr hg

theorem norm_support_integral (s : D) (δ g : G)
    (hg : g⁻¹ * δ * localGLAction hw s g ∈ H) :
    letI := Place.mapAlgebra (algebraMap K L) hw
    let σ := Place.stabilizerEquiv hw s
    g⁻¹ * twistedNorm (glCoefficients n σ) (orderOf σ) δ * g ∈ H := by
  let := Place.mapAlgebra (algebraMap K L) hw
  let σ := Place.stabilizerEquiv hw s
  have hN := localNorm_integral hw s _ hg (orderOf σ)
  change twistedNorm (glCoefficients n σ) (orderOf σ) (g⁻¹*δ*glCoefficients n σ g) ∈ H at hN
  rw [orderedNorm_twisted_conjugate,←map_pow,pow_orderOf_eq_one,map_one,MulAut.one_apply] at hN
  exact hN

theorem baseGLAction_fixed (s : D) (u : B) :
    localGLAction hw s (GeneralLinearGroup.map (Place.map (algebraMap K L) hw) u) =
      GeneralLinearGroup.map (Place.map (algebraMap K L) hw) u := by
  let := Place.mapAlgebra (algebraMap K L) hw
  apply Units.ext
  apply Matrix.ext
  intro i j
  change Place.stabilizerEquiv hw s (algebraMap F E (u.val i j)) = _
  exact (Place.stabilizerEquiv hw s).commutes _

/-- The existence of an invariant integral lattice over an unramified
extension already implies existence of an invariant integral lattice
over the base completion. Take the finite Galois hull, then descend. -/
theorem exists_integral_conjugate_of_extension (he : w.relE (algebraMap K L) = 1)
    (u : B) (g : G)
    (hg : g⁻¹ * GeneralLinearGroup.map (Place.map (algebraMap K L) hw) u * g ∈ H) :
    ∃ a : B, a⁻¹*u*a ∈ integralSubgroup n (integers F).toSubring := by
  let := Place.mapAlgebra (algebraMap K L) hw
  let : Fintype D := Fintype.ofFinite _
  let φ : B →* G := GeneralLinearGroup.map (algebraMap F E)
  let U := φ u
  have hg' : g⁻¹ * U * g ∈ H := hg
  have hU (s : D) : localGLAction hw s U = U := baseGLAction_fixed hw s u
  let a (p : D × Fin n) : V := (localGLAction hw p.1 g).val.col p.2
  let Λ : Submodule W V := Submodule.span W (range a)
  have hfg : Λ.FG := Submodule.fg_span (Set.finite_range _)
  have hslots (s : D) : matrixLattice (localGLAction hw s g) ≤ Λ := by
    rw [matrixLattice,Submodule.span_le]
    rintro _ ⟨j,rfl⟩
    exact Submodule.subset_span ⟨(s,j),rfl⟩
  have hfull : Submodule.span E (Λ : Set V) = ⊤ := by
    apply top_unique
    rw [← matrixLattice_full g]
    apply Submodule.span_mono
    have hh : matrixLattice g ≤ Λ := by simpa only [localGLAction_one] using hslots (1:D)
    exact hh
  have hσ (s : D) (x : V) (hx : x∈Λ) : localVectorAction hw n s x ∈ Λ := by
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨⟨t,j⟩,rfl⟩ := hx
      apply Submodule.subset_span
      refine ⟨(s*t,j),?_⟩
      dsimp only [a]
      rw [localGLAction_comp]
      rfl
    | zero =>
      have hz : localVectorAction hw n s (0:V)=0 := by
        funext i
        exact map_zero (Place.stabilizerEquiv hw s)
      rw [hz]
      exact Λ.zero_mem
    | add x y _ _ hx hy =>
      have ha : localVectorAction hw n s (x+y) =
          localVectorAction hw n s x + localVectorAction hw n s y := by
        funext i
        exact map_add (Place.stabilizerEquiv hw s) _ _
      rw [ha]
      exact Λ.add_mem hx hy
    | smul c x _ hx =>
      rw [localVectorAction_smul]
      exact Λ.smul_mem _ hx
  obtain ⟨b,hb⟩ := exists_descended_GL hw he n Λ hfg hfull hσ
  have hL : matrixLattice (φ b) = Λ := hb
  have hPres (s : D) : (localGLAction hw s g)⁻¹ * U * localGLAction hw s g ∈ H := by
    have h := (localGLAction_integral_iff hw s _).mpr hg'
    rwa [localGLAction_mul,localGLAction_mul,localGLAction_inv,hU] at h
  have hBoth (s : D) := (matrixLattice_preserves_iff (localGLAction hw s g) U).mp (hPres s)
  have hpos (x : V) (hx : x ∈ Λ) : U.val *ᵥ x ∈ Λ := by
    let ℓ : V →ₗ[W] V := U.val.mulVecLin.restrictScalars W
    have hle : Λ ≤ Λ.comap ℓ := by
      apply Submodule.span_le.mpr
      rintro _ ⟨⟨s,j⟩,rfl⟩
      change U.val *ᵥ a (s,j) ∈ Λ
      exact hslots s ((hBoth s).1 _ (Submodule.subset_span (mem_range_self j)))
    exact hle hx
  have hneg (x : V) (hx : x ∈ Λ) : U.inv *ᵥ x ∈ Λ := by
    let ℓ : V →ₗ[W] V := U.inv.mulVecLin.restrictScalars W
    have hle : Λ ≤ Λ.comap ℓ := by
      apply Submodule.span_le.mpr
      rintro _ ⟨⟨s,j⟩,rfl⟩
      change U.inv *ᵥ a (s,j) ∈ Λ
      exact hslots s ((hBoth s).2 _ (Submodule.subset_span (mem_range_self j)))
    exact hle hx
  have hfin : (φ b)⁻¹*U*(φ b) ∈ H := by
    apply (matrixLattice_preserves_iff _ _).mpr
    rw [hL]
    exact ⟨hpos,hneg⟩
  have hh : φ (b⁻¹*u*b) ∈ H := by
    rw [map_mul,map_mul,map_inv]
    exact hfin
  exact ⟨b,(baseChange_integralSubgroup_iff _).mp hh⟩

end TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.UnramifiedLattice
