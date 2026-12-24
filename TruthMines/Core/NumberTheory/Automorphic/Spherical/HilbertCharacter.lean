/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Global.CompressedCharacter
public import TruthMines.Core.NumberTheory.Automorphic.CompactOpenHeckeAlgebra

/-! # Spherical Hecke operators on irreducible Hilbert realizations

The finite right-coset sum is the actual orthogonally compressed group
translate times the number of right cosets. This compares the analytic
Hilbert realization and the algebraic Hecke normalization directly. -/

@[expose] public noncomputable section

set_option autoImplicit false
open scoped BigOperators InnerProductSpace
namespace TruthMines.Core.NumberTheory.Automorphic.Spherical

open Global CompactOpenHecke

variable {G E : Type*} [Group G] [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Forget the operator norm without changing the underlying group action. -/
def underlyingRepresentation (ρ : G →* (E →L[ℂ] E)) : Representation ℂ G E where
  toFun g := (ρ g).toLinearMap
  map_one' := by ext x; simp
  map_mul' g h := by ext x; simp

/-- The actual subgroup-fixed subspace of the Hilbert action. -/
abbrev hilbertFixed (ρ : G →* (E →L[ℂ] E)) (H : Subgroup G) :=
  Representation.invariants ((underlyingRepresentation ρ).comp H.subtype)

theorem isClosed_hilbertFixed (ρ : G →* (E →L[ℂ] E)) (H : Subgroup G) :
    IsClosed ((hilbertFixed ρ H : Submodule ℂ E) : Set E) := by
  have hs : ((hilbertFixed ρ H : Submodule ℂ E) : Set E) =
      ⋂ h : H, {x : E | ρ h.val x = x} := by
    ext x
    simp only [Set.mem_iInter, Set.mem_ofPred_eq]
    rfl
  rw [hs]
  exact isClosed_iInter fun h : H => isClosed_eq (ρ h.val).continuous continuous_id

variable [CompleteSpace E]

instance (ρ : G →* (E →L[ℂ] E)) (H : Subgroup G) : CompleteSpace (hilbertFixed ρ H) :=
  (isClosed_hilbertFixed ρ H).completeSpace_coe

theorem fixedProjection_mul_subgroup (ρ : G →* (E →L[ℂ] E))
    (hu : ∀ g, (ρ g).adjoint = ρ g⁻¹) (H : Subgroup G) (k : H) (x : E) :
    (hilbertFixed ρ H).orthogonalProjectionOnto (ρ k.val x) =
      (hilbertFixed ρ H).orthogonalProjectionOnto x := by
  apply ext_inner_left ℂ
  intro y
  rw [(hilbertFixed ρ H).inner_orthogonalProjectionOnto_eq_of_mem_left,
    (hilbertFixed ρ H).inner_orthogonalProjectionOnto_eq_of_mem_left,
    ← (ρ k.val).adjoint_inner_left, hu]
  exact congrArg (fun z : E => inner ℂ z x) (y.property k⁻¹)

theorem doubleCosetOperator_eq_card_smul_compression
    (ρ : G →* (E →L[ℂ] E)) (hu : ∀ g, (ρ g).adjoint = ρ g⁻¹)
    (H : Subgroup G) (g : G) (hF : (doubleCosetSupport H g).Finite)
    (x : hilbertFixed ρ H) :
    doubleCosetOperator H g hF (underlyingRepresentation ρ) x =
      hF.toFinset.card • orbitCompression ρ (hilbertFixed ρ H) g x := by
  classical
  let P := (hilbertFixed ρ H).orthogonalProjectionOnto
  let D := doubleCosetOperator H g hF (underlyingRepresentation ρ) x
  calc
    D = P (D : E) := ((hilbertFixed ρ H).orthogonalProjectionOnto_mem_subspace_eq_self D).symm
    _ = ∑ c ∈ hF.toFinset, P (ρ (Quotient.out c) (x : E)) := by
      change P (∑ c ∈ hF.toFinset, ρ (Quotient.out c) (x : E)) = _
      rw [map_sum]
    _ = ∑ _c ∈ hF.toFinset, orbitCompression ρ (hilbertFixed ρ H) g x := by
      apply Finset.sum_congr rfl
      intro c hc
      have hc' : c ∈ doubleCosetSupport H g := by simpa using hc
      obtain ⟨b, hb, he⟩ := hc'
      obtain ⟨u, huH, v, hvH, rfl⟩ := DoubleCoset.mem_doubleCoset.mp hb
      have hout : QuotientGroup.mk (s := H) (Quotient.out c) = QuotientGroup.mk (u*g*v) :=
        (Quotient.out_eq c).trans he.symm
      have hreplace := subgroupAction_eq_of_coset_eq H (underlyingRepresentation ρ) x hout
      change ρ (Quotient.out c) (x : E) = ρ (u*g*v) x at hreplace
      change P (ρ (Quotient.out c) (x : E)) = P (ρ g (x : E))
      rw [hreplace, map_mul, map_mul]
      change P (ρ u (ρ g (ρ v (x : E)))) = P (ρ g x)
      have hx : ρ v (x : E) = x := x.property ⟨v,hvH⟩
      rw [hx]
      exact fixedProjection_mul_subgroup ρ hu H ⟨u,huH⟩ (ρ g x)
    _ = _ := Finset.sum_const _

/-- The actual Hecke action is bounded, even when the fixed space has
infinite dimension: its symbol is a finite sum of bounded translates. -/
def hilbertHeckeOperator (ρ : G →* (E →L[ℂ] E)) (H : Subgroup G)
    (t : NativeHecke ℂ H) : hilbertFixed ρ H →L[ℂ] hilbertFixed ρ H :=
  ∑ c ∈ (symbol H t).val.coeff.support,
    (symbol H t).val.coeff c • orbitCompression ρ (hilbertFixed ρ H) (Quotient.out c)

theorem hilbertHeckeOperator_apply (ρ : G →* (E →L[ℂ] E)) (H : Subgroup G)
    (t : NativeHecke ℂ H) (x : hilbertFixed ρ H) :
    hilbertHeckeOperator ρ H t x = fixedAction H (underlyingRepresentation ρ) t x := by
  classical
  let P := (hilbertFixed ρ H).orthogonalProjectionOnto
  let D := fixedAction H (underlyingRepresentation ρ) t x
  change _ = D
  rw [← (hilbertFixed ρ H).orthogonalProjectionOnto_mem_subspace_eq_self D]
  change _ = P (fixedAction H (underlyingRepresentation ρ) t x).val
  rw [fixedAction_apply_symbol]
  simp only [hilbertHeckeOperator, sum_apply, smul_apply,
    orbitCompression, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply, map_sum, map_smul, P]
  rfl

private theorem nonempty_doubleCosetSupport (H : Subgroup G) (g : G) :
    (doubleCosetSupport H g).Nonempty := by
  refine ⟨QuotientGroup.mk g, g, DoubleCoset.mem_doubleCoset.mpr ⟨1,H.one_mem,1,H.one_mem,?_⟩,rfl⟩
  simp

/-- Commutative double-coset convolution commutes with every compressed
translate on the genuine subgroup-fixed Hilbert space. -/
theorem hecke_commute_orbitCompression (ρ : G →* (E →L[ℂ] E))
    (hu : ∀ g, (ρ g).adjoint = ρ g⁻¹) (H : Subgroup G)
    (hfinite : ∀ g, (doubleCosetSupport H g).Finite)
    (hcomm : ∀ s t : NativeHecke ℂ H, s * t = t * s) (t : NativeHecke ℂ H) (g : G) :
    Commute (hilbertHeckeOperator ρ H t) (orbitCompression ρ (hilbertFixed ρ H) g) := by
  classical
  let φ := fixedAction H (underlyingRepresentation ρ)
  let u := trueDoubleCoset ℂ H g (hfinite g)
  let m := (hfinite g).toFinset.card
  have hm : m ≠ 0 := Finset.card_ne_zero.mpr (by
    obtain ⟨c,hc⟩ := nonempty_doubleCosetSupport H g
    exact ⟨c, by simpa using hc⟩)
  have hact (z : hilbertFixed ρ H) :
      φ u z = m • orbitCompression ρ (hilbertFixed ρ H) g z :=
    (trueDoubleCoset_acts H g (hfinite g) _ z).trans
      (doubleCosetOperator_eq_card_smul_compression ρ hu H g (hfinite g) z)
  apply ContinuousLinearMap.ext
  intro x
  have he := DFunLike.congr_fun (congrArg φ (hcomm t u)) x
  simp only [map_mul, Module.End.mul_apply] at he
  rw [hact, hact, map_nsmul] at he
  change hilbertHeckeOperator ρ H t (orbitCompression ρ (hilbertFixed ρ H) g x) =
    orbitCompression ρ (hilbertFixed ρ H) g (hilbertHeckeOperator ρ H t x)
  simp only [hilbertHeckeOperator_apply]
  simp only [← Nat.cast_smul_eq_nsmul ℂ] at he
  exact (smul_right_injective (M := hilbertFixed ρ H) (Nat.cast_ne_zero.mpr hm : (m : ℂ) ≠ 0)) he

/-- Recover the unique algebra character from scalarity of the actual Hecke action;
it is not supplied as representation data. -/
private theorem existsUnique_scalar_character {A B : Type*} [Semiring A] [Algebra ℂ A]
    [Semiring B] [Algebra ℂ B] [Nontrivial B] (φ : A →ₐ[ℂ] B)
    (h : ∀ a, ∃ z : ℂ, φ a = algebraMap ℂ B z) :
    ∃! χ : A →ₐ[ℂ] ℂ, ∀ a, φ a = algebraMap ℂ B (χ a) := by
  choose c hc using h
  have hinj := (algebraMap ℂ B).injective
  let χ : A →ₐ[ℂ] ℂ :=
    { toFun := c
      map_zero' := hinj (by rw [← hc]; simp)
      map_one' := hinj (by rw [← hc]; simp)
      map_mul' := fun x y => hinj (by rw [← hc, map_mul, map_mul, ← hc, ← hc])
      map_add' := fun x y => hinj (by rw [← hc, map_add, map_add, ← hc, ← hc])
      commutes' := fun x => hinj (by rw [← hc, φ.commutes]; rfl) }
  refine ⟨χ, hc, ?_⟩
  intro ψ hψ
  ext a
  exact hinj ((hψ a).symm.trans (hc a))

/-- A nonzero compact-fixed subspace of an irreducible unitary Gelfand-pair
representation has one intrinsic spherical Hecke character, even before
using admissibility or a restricted tensor-product decomposition. -/
theorem existsUnique_hilbertHeckeCharacter (ρ : G →* (E →L[ℂ] E))
    (hu : ∀ g, (ρ g).adjoint = ρ g⁻¹) (H : Subgroup G)
    [Nontrivial (hilbertFixed ρ H)]
    (hρ : ∀ x : E, x ≠ 0 →
      (Submodule.span ℂ (Set.range fun g : G => ρ g x)).topologicalClosure = ⊤)
    (hfinite : ∀ g, (doubleCosetSupport H g).Finite)
    (hcomm : ∀ s t : NativeHecke ℂ H, s * t = t * s) :
    ∃! χ : NativeHecke ℂ H →ₐ[ℂ] ℂ, ∀ t, fixedAction H (underlyingRepresentation ρ) t =
      algebraMap ℂ (Module.End ℂ (hilbertFixed ρ H)) (χ t) := by
  apply existsUnique_scalar_character
  intro t
  obtain ⟨z, hz⟩ := compressed_eq_scalar ρ hu (hilbertFixed ρ H) hρ
    (hilbertHeckeOperator ρ H t) (hecke_commute_orbitCompression ρ hu H hfinite hcomm t)
  refine ⟨z, LinearMap.ext fun x => ?_⟩
  rw [← hilbertHeckeOperator_apply, hz]
  rfl

section CommutingFactors

variable {L : Type*} [Group L] (ρ : G →* (E →L[ℂ] E)) (j : L →* G) (H : Subgroup L)

private def awayFixed (p : G) (hp : ∀ l : L, Commute p (j l))
    (x : hilbertFixed (ρ.comp j) H) : hilbertFixed (ρ.comp j) H :=
  ⟨ρ p x, fun h => by
    change ρ (j h.val) (ρ p (x : E)) = ρ p x
    have he := DFunLike.congr_fun ((hp h.val).symm.map ρ).eq (x : E)
    change ρ (j h.val) (ρ p (x : E)) = ρ p (ρ (j h.val) x) at he
    exact he.trans (congrArg (ρ p) (x.property h))⟩

private theorem hecke_away (p : G) (hp : ∀ l : L, Commute p (j l))
    (t : NativeHecke ℂ H) (x : hilbertFixed (ρ.comp j) H) :
    hilbertHeckeOperator (ρ.comp j) H t (awayFixed ρ j H p hp x) =
      awayFixed ρ j H p hp (hilbertHeckeOperator (ρ.comp j) H t x) := by
  apply Subtype.ext
  simp only [hilbertHeckeOperator_apply]
  change (fixedAction H _ t (awayFixed ρ j H p hp x)).val =
    ρ p (fixedAction H _ t x).val
  rw [fixedAction_apply_symbol, fixedAction_apply_symbol, map_sum]
  apply Finset.sum_congr rfl
  intro c _
  rw [map_smul]
  apply congrArg (_ • ·)
  exact DFunLike.congr_fun ((hp (Quotient.out c)).symm.map ρ).eq (x : E)

private theorem orbitCompression_factor (l : L) (p : G) (hp : ∀ z : L, Commute p (j z))
    (x : hilbertFixed (ρ.comp j) H) :
    orbitCompression ρ (hilbertFixed (ρ.comp j) H) (j l * p) x =
      orbitCompression (ρ.comp j) (hilbertFixed (ρ.comp j) H) l (awayFixed ρ j H p hp x) := by
  change (hilbertFixed (ρ.comp j) H).orthogonalProjectionOnto (ρ (j l * p) (x : E)) = _
  rw [map_mul]
  rfl

/-- A single Gelfand factor of an irreducible unitary representation gives a
unique local Hecke character on the entire fixed space, without assuming that
restriction to this factor is irreducible. This applies to a single finite
place of the adelic group. -/
theorem existsUnique_factorHeckeCharacter
    (hu : ∀ g, (ρ g).adjoint = ρ g⁻¹) [Nontrivial (hilbertFixed (ρ.comp j) H)]
    (hρ : ∀ x : E, x ≠ 0 →
      (Submodule.span ℂ (Set.range fun g : G => ρ g x)).topologicalClosure = ⊤)
    (hfactor : ∀ g : G, ∃ (l : L) (p : G), (∀ b : L, Commute p (j b)) ∧ g = j l * p)
    (hfinite : ∀ l, (doubleCosetSupport H l).Finite)
    (hcomm : ∀ s t : NativeHecke ℂ H, s * t = t * s) :
    ∃! χ : NativeHecke ℂ H →ₐ[ℂ] ℂ, ∀ t, fixedAction H (underlyingRepresentation (ρ.comp j)) t =
      algebraMap ℂ (Module.End ℂ (hilbertFixed (ρ.comp j) H)) (χ t) := by
  apply existsUnique_scalar_character
  intro t
  have hlocal (l : L) : ((ρ.comp j) l).adjoint = (ρ.comp j) l⁻¹ := by
    simpa only [MonoidHom.comp_apply, map_inv] using hu (j l)
  let A := hilbertHeckeOperator (ρ.comp j) H t
  have hc (g : G) : Commute A (orbitCompression ρ (hilbertFixed (ρ.comp j) H) g) := by
    obtain ⟨l,p,hp,rfl⟩ := hfactor g
    apply ContinuousLinearMap.ext
    intro x
    change A (orbitCompression ρ (hilbertFixed (ρ.comp j) H) (j l * p) x) =
      orbitCompression ρ (hilbertFixed (ρ.comp j) H) (j l * p) (A x)
    rw [orbitCompression_factor ρ j H l p hp, orbitCompression_factor ρ j H l p hp,
      ← hecke_away ρ j H p hp t x]
    exact DFunLike.congr_fun
      (hecke_commute_orbitCompression (ρ.comp j) hlocal H hfinite hcomm t l).eq _
  obtain ⟨z,hz⟩ := compressed_eq_scalar ρ hu (hilbertFixed (ρ.comp j) H) hρ A hc
  refine ⟨z, LinearMap.ext fun x => ?_⟩
  rw [← hilbertHeckeOperator_apply]
  change A x = _
  rw [hz]
  rfl

end CommutingFactors
end TruthMines.Core.NumberTheory.Automorphic.Spherical
