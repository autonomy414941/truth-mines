module

public import TruthMines.Results.ZetaMultiplicity.ProjectiveAffine
public import TruthMines.Results.ZetaMultiplicity.TetrahedralRotation
import all TruthMines.Results.ZetaMultiplicity.SplitTorus

/-!
# Comparing the reflection with the torus of square dilations

Conjugation by all dilations fuses the outside coset for the
square torus. This gives a parity constraint even when the torus
has even order.
-/

@[expose] public noncomputable section

open Matrix Finset Subgroup
open scoped MatrixGroups Classical

namespace TruthMines.ZetaMultiplicity

variable {G M : Type} [Group G] [Fintype G] [Field M] [NumberField M]

theorem reflection_difference (ρ : G →* Gal(M/ℚ)) (hρ : Function.Injective ρ)
    {j : G} (hj : j*j = 1) (C : Subgroup G) (hn : j ∉ C)
    (hi : ∀ c ∈ C, j*c = c⁻¹*j) (hc : ∀ c ∈ C, IsConj (c*j) j) (s : ℂ) :
    ∃ D : Subgroup G, multiplicity (subfield ρ D) s ≤ multiplicity (subfield ρ C) s ∧
      2 * multiplicity (subfield ρ D) s + multiplicity (subfield ρ ⊥) s =
        2 * multiplicity (subfield ρ (zpowers j)) s + multiplicity (subfield ρ C) s := by
  obtain ⟨D,_,hle,hcard,he⟩ := reflection_extension hj C hn hi hc
  refine ⟨D,quadratic_fixed ρ hρ hle hcard s,?_⟩
  have hj' : j ≠ 1 := fun e => hn (e ▸ C.one_mem)
  by_cases hs : 0 < s.re ∧ s.re < 1
  · have hh := order_identity ρ hρ D ⊥ (zpowers j) C 2 1 2 1 (fun g => by
      rw [he, ← involution_transport hj hj']
      omega) s
    simpa only [multiplicity, ite_eq_left hs, Nat.cast_ofNat, Nat.cast_one, one_mul] using hh
  · simp [multiplicity, hs]

namespace Odd

open Split

variable {F : Type} [Field F]

variable (F) in
def squareTorus : Subgroup PGL(2,F) := (T F).map (embed F)

variable (F) in
def weyl : PGL(2,F) := embed F (proj F (J F))

theorem weyl_square : weyl F * weyl F = 1 := by
  rw [weyl,← map_mul,proj_J_mul,map_one]

theorem weyl_ne : weyl F ≠ 1 :=
  fun h => proj_J_ne_one (embed_injective (h.trans (map_one _).symm))

theorem mem_squareTorus {g : PGL(2,F)} :
    g ∈ squareTorus F ↔ ∃ a : Fˣ, embed F (diagHom F a) = g := by
  rw [squareTorus,← diag_range]
  constructor
  · rintro ⟨_,⟨a,rfl⟩,rfl⟩
    exact ⟨a,rfl⟩
  · rintro ⟨a,rfl⟩
    exact ⟨_,⟨a,rfl⟩,rfl⟩

theorem weyl_outside : weyl F ∉ squareTorus F := by
  intro he
  obtain ⟨a,ha⟩ := mem_squareTorus.mp he
  replace ha : proj F (upper a 0) = proj F (J F) := embed_injective ha
  rcases proj_eq_iff.mp ha with e | e
  · exact a.ne_zero (congrArg (fun m : SL(2,F) => m 0 0) e)
  · apply a.ne_zero
    exact (show (a : F) = -(0 : F) from congrArg (fun m : SL(2,F) => m 0 0) e).trans neg_zero

theorem weyl_inverts (g : PGL(2,F)) (hg : g ∈ squareTorus F) :
    weyl F * g = g⁻¹ * weyl F := by
  obtain ⟨a,rfl⟩ := mem_squareTorus.mp hg
  rw [weyl,← map_inv,← map_inv,← map_mul,← map_mul]
  change embed F (proj F (J F) * proj F (upper a 0)) =
    embed F (proj F (upper a⁻¹ 0) * proj F (J F))
  have he : J F = anti 1 := by apply Subtype.ext; simp [J, form, anti]
  rw [← map_mul, ← map_mul, he, anti_upper, upper_anti, one_mul, mul_one]

theorem weyl_conjugate (g : PGL(2,F)) (hg : g ∈ squareTorus F) :
    IsConj (g * weyl F) (weyl F) := by
  obtain ⟨a,rfl⟩ := mem_squareTorus.mp hg
  refine IsConj.symm ⟨toUnits (dilate F a),?_⟩
  change ProjGenLinGroup.mk (dilateGL a) * ProjGenLinGroup.mk (SpecialLinearGroup.toGL (J F)) =
    ProjGenLinGroup.mk (SpecialLinearGroup.toGL (upper a 0)) *
      ProjGenLinGroup.mk (SpecialLinearGroup.toGL (J F)) * ProjGenLinGroup.mk (dilateGL a)
  rw [← map_mul, ← map_mul, ← map_mul]
  apply congrArg
  apply GeneralLinearGroup.ext
  intro i j
  change (!![(a : F),0;0,1] * (J F).val) i j =
    ((upper a 0).val * (J F).val * !![(a : F),0;0,1]) i j
  fin_cases i <;> fin_cases j <;> simp [upper,J,form]

end Odd
end TruthMines.ZetaMultiplicity
