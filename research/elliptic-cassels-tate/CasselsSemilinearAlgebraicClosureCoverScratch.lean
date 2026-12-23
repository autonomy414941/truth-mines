import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Normal.Basic

set_option autoImplicit false
noncomputable section

namespace CasselsSemilinearAlgebraicClosureCoverScratch

variable {K F T : Type} [Field K] [Field F] [Field T]
variable [Algebra K F] [Algebra K T] [Algebra F T] [IsScalarTower K F T]
variable [IsAlgClosed T] [Normal F T]
local notation "ι" => (IsScalarTower.toAlgHom K F T)

/-- A base automorphism lifts to the actual algebraic closure even
when F/K is not algebraic. Two opposite algebraic embeddings suffice
to show that the lift is surjective. -/
theorem exists_aut_lift (a : Gal(F/K)) :
    ∃ b : Gal(T/K), ∀ x : F, b (ι x) = ι (a x) := by
  obtain ⟨b,hb⟩ := IsAlgClosed.surjective_domRestrict_of_isAlgebraic
    (K := K) (L := F) (E := T) (M := T) ((ι).comp a.toAlgHom)
  obtain ⟨c,hc⟩ := IsAlgClosed.surjective_domRestrict_of_isAlgebraic
    (K := K) (L := F) (E := T) (M := T) ((ι).comp a.symm.toAlgHom)
  have eb (x : F) : b (ι x) = ι (a x) := DFunLike.congr_fun hb x
  have ec (x : F) : c (ι x) = ι (a.symm x) := DFunLike.congr_fun hc x
  let bc : T →ₐ[F] T :=
    ⟨(b.comp c).toRingHom,fun x => by
      change b (c (ι x)) = ι x
      rw [ec,eb,a.apply_symm_apply]⟩
  have hbc := (AlgHom.normal_bijective F T T bc).2
  have hsur : Function.Surjective b := by
    intro y
    obtain ⟨x,hx⟩ := hbc y
    exact ⟨c x,hx⟩
  exact ⟨AlgEquiv.ofBijective b ⟨b.injective,hsur⟩,eb⟩

variable {G : Type} [Group G] (σ : G →* Gal(F/K))

/-- The true group of compatible automorphisms above a coefficient
action, not an assumed choice of a multiplicative lift. -/
def LiftGroup : Subgroup (G × Gal(T/K)) where
  carrier := {u | ∀ x : F, u.2 (ι x) = ι (σ u.1 x)}
  one_mem' := by
    intro x
    change ι x = ι (σ 1 x)
    rw [map_one]
    rfl
  mul_mem' := by
    intro u v hu hv x
    change u.2 (v.2 (ι x)) = ι (σ (u.1*v.1) x)
    rw [hv,hu,map_mul]
    rfl
  inv_mem' := by
    intro u hu x
    change u.2.symm (ι x) = ι (σ u.1⁻¹ x)
    apply u.2.injective
    rw [u.2.apply_symm_apply,hu,map_inv]
    change ι x = ι (σ u.1 ((σ u.1).symm x))
    rw [(σ u.1).apply_symm_apply]

def liftProjection : LiftGroup (T := T) σ →* G :=
  (MonoidHom.fst G (Gal(T/K))).comp (LiftGroup (T := T) σ).subtype

def liftAut : LiftGroup (T := T) σ →* Gal(T/K) :=
  (MonoidHom.snd G (Gal(T/K))).comp (LiftGroup (T := T) σ).subtype

theorem liftProjection_surjective : Function.Surjective (liftProjection (T := T) σ) := by
  intro g
  obtain ⟨b,hb⟩ := exists_aut_lift (T := T) (σ g)
  exact ⟨⟨(g,b),hb⟩,rfl⟩

theorem liftAut_commutes (u : LiftGroup (T := T) σ) :
    (ι).comp (σ (liftProjection (T := T) σ u)).toAlgHom = (liftAut σ u).toAlgHom.comp ι :=
  AlgHom.ext (fun x => (u.prop x).symm)

#print axioms exists_aut_lift
#print axioms liftProjection_surjective

end CasselsSemilinearAlgebraicClosureCoverScratch
