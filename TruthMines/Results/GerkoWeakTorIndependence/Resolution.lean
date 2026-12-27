module

public import TruthMines.Results.GerkoWeakTorIndependence.Algebra
public import Mathlib.Algebra.Homology.SingleHomology
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.RingTheory.Finiteness.Basic
public import Mathlib.LinearAlgebra.FreeModule.Basic

@[expose] public noncomputable section

namespace TruthMines.Results.GerkoWeakTorIndependence

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open HomologicalComplex

abbrev unitR : ModuleCat R := ModuleCat.of R R

def mulActionHom (M : ModuleCat R) (r : R) : M ⟶ M :=
  ModuleCat.ofHom (r • LinearMap.id)

@[simp] theorem mulActionHom_apply (M : ModuleCat R) (r : R) (a : M) :
    mulActionHom M r a = r • a := rfl

theorem mulActionHom_sq (r : R) (h : r*r=0) :
    mulActionHom unitR r ≫ mulActionHom unitR r = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  change r*(r*a)=0
  rw [← mul_assoc,h,zero_mul]

/-- Rank-one free complex with the same square-zero multiplication map
at every positive differential. -/
def perComplex (r : R) (h : r*r=0) : ChainComplex (ModuleCat R) ℕ :=
  ChainComplex.of (fun _ => unitR) (fun _ => mulActionHom unitR r)
    (fun _ => mulActionHom_sq r h)

@[simp] theorem perComplex_d (r : R) (h : r*r=0) (n : ℕ) :
    (perComplex r h).d (n+1) n = mulActionHom unitR r := by
  simp [perComplex]

abbrev quotientObj (r : R) : ModuleCat R :=
  ModuleCat.of R (R ⧸ Ideal.span ({r} : Set R))

def aug (r : R) : unitR ⟶ quotientObj r :=
  ModuleCat.ofHom ((Ideal.span ({r} : Set R)).mkQ)

@[simp] theorem aug_apply (r a : R) :
    aug r a = Ideal.Quotient.mk (Ideal.span ({r} : Set R)) a := rfl

theorem aug_comp_zero (r : R) :
    mulActionHom unitR r ≫ aug r = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  change Ideal.Quotient.mk (Ideal.span ({r} : Set R)) (r*a) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.mem_span_singleton'.2 ⟨a, mul_comm a r⟩

theorem aug_epi (r : R) : Epi (aug r) :=
  (ModuleCat.epi_iff_surjective _).2 (by
    change Function.Surjective (Ideal.Quotient.mk (Ideal.span ({r} : Set R)))
    exact Ideal.Quotient.mk_surjective)

theorem perExact (r : R) (h : r*r=0)
    (ha : ∀ a : R, r*a=0 ↔ ∃ c : R, r*c=a) (n : ℕ) :
    (perComplex r h).ExactAt (n+1) := by
  rw [HomologicalComplex.exactAt_iff' _ (n+1+1) (n+1) n (by simp) (by simp)]
  rw [ShortComplex.moduleCat_exact_iff]
  change ∀ a : R, (perComplex r h).d (n+1) n a=0 →
    ∃ c : R, (perComplex r h).d (n+1+1) (n+1) c=a
  intro a hz
  rw [perComplex_d] at hz
  change r*a=0 at hz
  obtain ⟨c,hc⟩ := (ha a).1 hz
  refine ⟨c,?_⟩
  rw [perComplex_d]
  exact hc

theorem exactAug (r : R) (h : r*r=0) :
    (ShortComplex.mk ((perComplex r h).d 1 0) (aug r)
      (by rw [show (1:ℕ)=0+1 by rfl,perComplex_d]; exact aug_comp_zero r)).Exact := by
  rw [ShortComplex.moduleCat_exact_iff]
  change ∀ a : R, aug r a=0 → ∃ c : R, (perComplex r h).d 1 0 c=a
  intro a hz
  have hm : a ∈ Ideal.span ({r} : Set R) := Ideal.Quotient.eq_zero_iff_mem.1 hz
  obtain ⟨c,hc⟩ := Ideal.mem_span_singleton'.1 hm
  refine ⟨c,?_⟩
  change (perComplex r h).d (0+1) 0 c=a
  rw [perComplex_d]
  change r*c=a
  exact (mul_comm r c).trans hc

set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
/-- A square-zero element with its own annihilator as principal ideal
gives the actual rank-one projective resolution of the quotient. -/
def perResolution (r : R) (h : r*r=0)
    (ha : ∀ a : R, r*a=0 ↔ ∃ c : R, r*c=a) :
    ProjectiveResolution (quotientObj r) where
  complex := perComplex r h
  projective _ := by change Projective (ModuleCat.of R R); infer_instance
  π := (ChainComplex.toSingle₀Equiv _ _).symm
    ⟨aug r, by rw [show (1:ℕ)=0+1 by rfl,perComplex_d]; exact aug_comp_zero r⟩
  quasiIso := ⟨fun n => by
    cases n with
    | zero =>
      rw [ChainComplex.quasiIsoAt₀_iff,ShortComplex.quasiIso_iff_of_zeros']
      · dsimp
        refine (ShortComplex.exact_and_epi_g_iff_of_iso ?_).2
          ⟨exactAug r h,aug_epi r⟩
        exact ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
          (by simp [perComplex]) (by
            simpa only [Iso.refl_hom,Category.id_comp,Category.comp_id] using
              (ChainComplex.toSingle₀Equiv_symm_apply_f_zero
                (C := perComplex r h) (aug r)
                (by rw [show (1:ℕ)=0+1 by rfl,perComplex_d]; exact aug_comp_zero r)).symm)
      all_goals rfl
    | succ n =>
      rw [quasiIsoAt_iff_exactAt']
      · exact perExact r h ha n
      · exact ChainComplex.exactAt_succ_single_obj _ _⟩

abbrev A := quotientObj x
abbrev B := quotientObj y

def P : ProjectiveResolution A := perResolution x x_sq ann_x
def Q : ProjectiveResolution B := perResolution y y_sq ann_y

/-- The third quotient: the actual S-module, restricted along the
projection of the trivial square-zero extension. -/
def projection : R →+* S where
  toFun := TrivSqZeroExt.fst
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

instance : Module R S := Module.compHom S projection

abbrev C := ModuleCat.of R S

@[simp] theorem actionS (r : R) (s : S) : r • s = r.fst*s := rfl

end TruthMines.Results.GerkoWeakTorIndependence
