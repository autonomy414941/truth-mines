module

public import Mathlib.Algebra.Homology.SingleHomology
public import Mathlib.Algebra.Homology.AlternatingConst
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.CategoryTheory.Monoidal.Tor
public import Mathlib.LinearAlgebra.FreeModule.Basic

@[expose] public noncomputable section

namespace TruthMines.Core.RingTheory.PeriodicResolution

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.CategoryTheory.MonoidalCategory
open HomologicalComplex
open scoped TensorProduct

universe u
variable {R : Type u} [CommRing R]

abbrev unitR (R : Type u) [CommRing R] : ModuleCat R := ModuleCat.of R R

abbrev mulActionHom (M : ModuleCat R) (r : R) : M ⟶ M := r • 𝟙 M

@[simp] theorem mulActionHom_apply (M : ModuleCat R) (r : R) (a : M) :
    mulActionHom M r a = r • a := rfl

theorem mulActionHom_sq (r : R) (h : r*r=0) :
    mulActionHom (unitR R) r ≫ mulActionHom (unitR R) r = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  change r*(r*a)=0
  rw [← mul_assoc,h,zero_mul]

/-- Rank-one free complex with the same square-zero multiplication map
at every positive differential. -/
def perComplex (r : R) (h : r*r=0) : ChainComplex (ModuleCat R) ℕ :=
  HomologicalComplex.alternatingConst (unitR R)
    (φ := mulActionHom (unitR R) r) (ψ := mulActionHom (unitR R) r)
    (mulActionHom_sq r h) (mulActionHom_sq r h)
    (fun _ _ hij => ComplexShape.down_nat_odd_add hij)

@[simp] theorem perComplex_d (r : R) (h : r*r=0) (n : ℕ) :
    (perComplex r h).d (n+1) n = mulActionHom (unitR R) r := by
  simp [perComplex, HomologicalComplex.alternatingConst]

abbrev quotientObj (r : R) : ModuleCat R :=
  ModuleCat.of R (R ⧸ Ideal.span ({r} : Set R))

def aug (r : R) : (unitR R) ⟶ quotientObj r :=
  ModuleCat.ofHom ((Ideal.span ({r} : Set R)).mkQ)

@[simp] theorem aug_apply (r a : R) :
    aug r a = Ideal.Quotient.mk (Ideal.span ({r} : Set R)) a := rfl

theorem aug_comp_zero (r : R) :
    mulActionHom (unitR R) r ≫ aug r = 0 := by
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
          (by simp [perComplex, HomologicalComplex.alternatingConst]) (by
            simpa only [Iso.refl_hom,Category.id_comp,Category.comp_id] using
              (ChainComplex.toSingle₀Equiv_symm_apply_f_zero
                (C := perComplex r h) (aug r)
                (by rw [show (1:ℕ)=0+1 by rfl,perComplex_d]; exact aug_comp_zero r)).symm)
      all_goals rfl
    | succ n =>
      rw [quasiIsoAt_iff_exactAt']
      · exact perExact r h ha n
      · exact ChainComplex.exactAt_succ_single_obj _ _⟩

/-- Tensoring a native scalar identity in the left factor and then
composing is scalar multiplication on the output. -/
theorem scalar_whiskerRight_comp {A B C : ModuleCat R} (r : R) (f : A ⊗ B ⟶ C) :
    (mulActionHom A r) ▷ B ≫ f = f ≫ mulActionHom C r := by
  simp [mulActionHom, MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul]

/-- The corresponding scalar transport from the right tensor factor. -/
theorem scalar_whiskerLeft_comp {A B C : ModuleCat R} (r : R) (f : A ⊗ B ⟶ C) :
    A ◁ (mulActionHom B r) ≫ f = f ≫ mulActionHom C r := by
  simp [mulActionHom, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul]

/-- The actual periodic complex after tensoring with an arbitrary
coefficient module on the left. -/
abbrev tensorComplex (M : ModuleCat R) (r : R) (h : r*r=0) :
    ChainComplex (ModuleCat R) ℕ :=
  (((tensoringLeft (ModuleCat R)).obj M).mapHomologicalComplex (.down ℕ)).obj
    (perComplex r h)

/-- Transport a differential of the native tensor complex across the
right tensor unitor; it is the actual scalar action on the coefficient. -/
theorem tensor_d_unitor (M : ModuleCat R) (r : R) (h : r*r=0) (n : ℕ) :
    (tensorComplex M r h).d (n+1) n ≫ (ρ_ M).hom =
      (ρ_ M).hom ≫ mulActionHom M r := by
  change M ◁ ((perComplex r h).d (n+1) n) ≫ (ρ_ M).hom = _
  rw [perComplex_d]
  exact scalar_whiskerLeft_comp r (ρ_ M).hom

set_option backward.isDefEq.respectTransparency false in
/-- Exactness at any positive degree of the genuine periodic tensor
complex is equivalent to equality of the scalar kernel and image. -/
theorem tensor_exactAt_iff (M : ModuleCat R) (r : R) (h : r*r=0) (n : ℕ) :
    (tensorComplex M r h).ExactAt (n+1) ↔
      ∀ a : M, r • a = 0 → ∃ b : M, r • b = a := by
  let K := tensorComplex M r h
  let U := ρ_ M
  change K.ExactAt (n+1) ↔ _
  rw [HomologicalComplex.exactAt_iff' _ (n+1+1) (n+1) n (by simp) (by simp),
      ShortComplex.moduleCat_exact_iff]
  change (∀ v : (M ⊗ unitR R), K.d (n+1) n v = 0 →
    ∃ w : (M ⊗ unitR R), K.d (n+2) (n+1) w = v) ↔ _
  have d₁ (v : M ⊗ unitR R) :
      U.hom (K.d (n+1) n v) = r • U.hom v := by
    exact congrArg (fun f : K.X (n+1) ⟶ M => f v) (tensor_d_unitor M r h n)
  have d₂ (w : M ⊗ unitR R) :
      U.hom (K.d (n+2) (n+1) w) = r • U.hom w := by
    exact congrArg (fun f : K.X (n+2) ⟶ M => f w) (tensor_d_unitor M r h (n+1))
  constructor
  · intro he a ha
    let v : M ⊗ unitR R := U.inv a
    have hv : U.hom v = a := Iso.inv_hom_id_apply U a
    have hz : K.d (n+1) n v = 0 := by
      apply (ModuleCat.mono_iff_injective U.hom).1 inferInstance
      rw [d₁, hv, ha, map_zero]
    obtain ⟨w,hw⟩ := he v hz
    refine ⟨U.hom w,?_⟩
    exact (d₂ w).symm.trans ((congrArg (fun b : M ⊗ unitR R => U.hom b) hw).trans hv)
  · intro he v hv
    have hz : r • U.hom v = 0 := by
      rw [← d₁ v,hv,map_zero]
    obtain ⟨b,hb⟩ := he (U.hom v) hz
    let w : M ⊗ unitR R := U.inv b
    have hw : U.hom w = b := Iso.inv_hom_id_apply U b
    refine ⟨w,?_⟩
    apply (ModuleCat.mono_iff_injective U.hom).1 inferInstance
    rw [d₂,hw,hb]

/-- The square-zero exact-divisor rank-one projective resolution computes
all positive native Tor groups against every coefficient module: Tor
vanishes precisely when the scalar action is exact. -/
theorem tor_isZero_iff (M : ModuleCat R) (r : R) (h : r*r=0)
    (ha : ∀ a : R, r*a=0 ↔ ∃ c : R, r*c=a) (n : ℕ) :
    IsZero (((_root_.CategoryTheory.Tor (ModuleCat R) (n+1)).obj M).obj
      (quotientObj r)) ↔ ∀ a : M, r • a = 0 → ∃ b : M, r • b = a := by
  rw [← tensor_exactAt_iff M r h n]
  let e := (perResolution r h ha).isoLeftDerivedObj
    ((tensoringLeft (ModuleCat R)).obj M) (n+1)
  constructor
  · intro z
    apply (HomologicalComplex.exactAt_iff_isZero_homology _ _).2
    exact z.of_iso e.symm
  · intro z
    exact ((HomologicalComplex.exactAt_iff_isZero_homology _ _).1 z).of_iso e

end TruthMines.Core.RingTheory.PeriodicResolution
