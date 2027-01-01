module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProEtaleTateTower
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.AdicRationalLocalization

/-!
# Integral and rational geometric Tate coefficient sheaves

The integral Tate coefficient sheaf is the genuine limit of the
roots-of-unity kernels, and its rationalization is the sheaf colimit
under multiplication by the prime. A compatible primitive root basis
identifies these sheaves with ordinary adic coefficients on the
geometric scheme.
-/

@[expose] public section
open CategoryTheory Limits Opposite _root_.AlgebraicGeometry

universe u
noncomputable section
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

section Coefficients
variable (X : Scheme.{u}) (l : ℕ)

/-- Multiplication by powers of the prime defines an actual sequential
localization diagram of any abelian sheaf. -/
def sheafPrimeLocalization (F : proAb X) : ℕ ⥤ proAb X where
  obj _ := F
  map {m n} _ := (l ^ (n-m)) • 𝟙 F
  map_id m := by simp
  map_comp {i j k} f g := by
    have hij := leOfHom f
    have hjk := leOfHom g
    change (l ^ (k-i)) • 𝟙 F = ((l ^ (j-i)) • 𝟙 F) ≫ ((l ^ (k-j)) • 𝟙 F)
    rw [Preadditive.nsmul_comp, Category.id_comp, smul_smul, ← pow_add]
    have e : k-i = (j-i)+(k-j) := by omega
    rw [e]

/-- The actual integral Tate sheaf, formed from the roots-of-unity kernels. -/
abbrev integralTateSheaf : proAb X := limit (finiteMuDiagram X l)

/-- The actual rational Tate coefficient sheaf. -/
abbrev rationalTateSheaf : proAb X :=
  colimit (sheafPrimeLocalization X l (integralTateSheaf X l))

/-- Localization is functorial under isomorphisms of actual sheaves. -/
def sheafPrimeLocalizationIso {F G : proAb X} (e : F ≅ G) :
    sheafPrimeLocalization X l F ≅ sheafPrimeLocalization X l G :=
  NatIso.ofComponents (fun _ => e) (fun {m n : ℕ} f => by
    change ((l ^ (n-m)) • 𝟙 F) ≫ e.hom = e.hom ≫ ((l ^ (n-m)) • 𝟙 G)
    rw [Preadditive.nsmul_comp, Preadditive.comp_nsmul, Category.id_comp, Category.comp_id])

variable [Fact l.Prime]

lemma coefficientScalar_natCast (n : ℕ) :
    coefficientScalar ℤ_[l] X (n : ℤ_[l]) = n • 𝟙 _ := by
  induction n with
  | zero => rw [Nat.cast_zero, coefficientScalar_zero, zero_smul]
  | succ n ih => rw [Nat.cast_succ, coefficientScalar_add, ih, coefficientScalar_one, succ_nsmul]

def integralLocalizationDiagramIso :
    integralLocalizationDiagram l X ≅ sheafPrimeLocalization X l (adicCoeff ℤ_[l] X) :=
  NatIso.ofComponents (fun _ => Iso.refl _) (fun {m n : ℕ} f => by
    change coefficientScalar ℤ_[l] X ((l : ℤ_[l]) ^ (n-m)) ≫ 𝟙 _ =
      𝟙 _ ≫ ((l ^ (n-m)) • 𝟙 _)
    rw [Category.comp_id, Category.id_comp, ← Nat.cast_pow, coefficientScalar_natCast])

end Coefficients

section Primitive

variable {K : Type} [Field K] {n : ℕ} [NeZero n]

/-- The actual finite basis, obtained directly from the native cyclic
primitive-root equivalence. -/
def finiteRootBasisEquiv (ζ : rootsOfUnity n K) (hζ : IsPrimitiveRoot (ζ : Kˣ) n) :
    ZMod n ≃+ Additive (rootsOfUnity n K) :=
  hζ.zmodEquivZPowers.trans (MulEquiv.subgroupCongr hζ.zpowers_eq).toAdditive

theorem finiteRootBasis_intCast (ζ : rootsOfUnity n K) (hζ : IsPrimitiveRoot (ζ : Kˣ) n)
    (i : ℤ) :
    Additive.toMul (finiteRootBasisEquiv ζ hζ (i : ZMod n)) = ζ ^ i := by
  apply Subtype.ext
  rw [finiteRootBasisEquiv, AddEquiv.trans_apply, IsPrimitiveRoot.zmodEquivZPowers_apply_coe_int]
  rfl

/-- Compatible roots induce the actual finite basis transition. -/
theorem finiteRootBasis_transition {q m d : ℕ} [NeZero q] [NeZero m]
    (h : q = m*d) (ζ : rootsOfUnity q K) (η : rootsOfUnity m K)
    (hζ : IsPrimitiveRoot (ζ : Kˣ) q) (hη : IsPrimitiveRoot (η : Kˣ) m)
    (hc : rootsPowerOfEq q m d h ζ = η) (a : ZMod q) :
    rootsPowerOfEq q m d h (Additive.toMul (finiteRootBasisEquiv ζ hζ a)) =
      Additive.toMul (finiteRootBasisEquiv η hη
        (ZMod.castHom (show m ∣ q from ⟨d,h⟩) (ZMod m) a)) := by
  obtain ⟨i, rfl⟩ := ZMod.intCast_surjective a
  rw [finiteRootBasis_intCast, map_zpow, hc, map_intCast, finiteRootBasis_intCast]

/-- The finite basis as an isomorphism in the true coefficient universe. -/
def finiteRootBasisValueIso (ζ : rootsOfUnity n K) (hζ : IsPrimitiveRoot (ζ : Kˣ) n) :
    AddCommGrpCat.of (ULift.{1} (ZMod n)) ≅
      AddCommGrpCat.of (ULift.{1} (Additive (rootsOfUnity n K))) :=
  (AddEquiv.ulift.trans ((finiteRootBasisEquiv ζ hζ).trans AddEquiv.ulift.symm)).toAddCommGrpIso

end Primitive

/-- The index equality for the genuine power transition of the Tate tower. -/
theorem tatePrimePowerSplit (l m n : ℕ) (h : m ≤ n) :
    l^n = l^m*l^(n-m) := by
  rw [← pow_add, Nat.add_sub_of_le h]

section Geometric

variable {K : Type} [Field K] [IsSepClosed K] {Y : Scheme.{0}}
variable (f : Y ⟶ Spec (CommRingCat.of K)) (l : ℕ) [Fact l.Prime] [NeZero (l : K)]
variable (ζ : ∀ n : ℕ, rootsOfUnity (l^n) K)
variable (hζ : ∀ n, IsPrimitiveRoot (ζ n : Kˣ) (l^n))
variable (hc : ∀ m n : ℕ, ∀ h : m ≤ n,
  rootsPowerOfEq (l^n) (l^m) (l^(n-m))
    (tatePrimePowerSplit l m n h) (ζ n) = ζ m)

/-- A compatible primitive root basis identifies the genuine finite
constant ZMod tower with the genuine geometric constant root tower. -/
def finiteGeometricBasisIso :
    finiteConstantDiagram l Y ≅ finiteGeometricRootConstantDiagram f l :=
  NatIso.ofComponents
    (fun n => (constantSheaf (Scheme.ProEt.topology Y) Ab.{1}).mapIso
      (finiteRootBasisValueIso (ζ n.unop) (hζ n.unop)))
    (fun {m n} g => by
      rw [finiteGeometricRootConstantDiagram_map]
      change (constantSheaf (Scheme.ProEt.topology Y) Ab.{1}).map
          (discreteConstantValueMap.{0} (finiteAdicReduction l g)) ≫
        (constantSheaf (Scheme.ProEt.topology Y) Ab.{1}).map
          (finiteRootBasisValueIso (ζ n.unop) (hζ n.unop)).hom =
        (constantSheaf (Scheme.ProEt.topology Y) Ab.{1}).map
          (finiteRootBasisValueIso (ζ m.unop) (hζ m.unop)).hom ≫
        (constantSheaf (Scheme.ProEt.topology Y) Ab.{1}).map
          (rootConstantValuePower (l^m.unop) (l^n.unop) (l^(m.unop-n.unop))
            (by rw [←pow_add, Nat.add_sub_of_le (leOfHom g.unop)]))
      rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]
      congr 1
      ext a
      exact congrArg (fun x : rootsOfUnity (l^n.unop) K => ((x : Kˣ) : K)) (finiteRootBasis_transition _ (ζ m.unop) (ζ n.unop) (hζ m.unop) (hζ n.unop)
        (hc n.unop m.unop (leOfHom g.unop)) a.down).symm)

/-- The integral genuine Tate coefficient sheaf is identified with the
native integral adic coefficient sheaf by this compatible basis. -/
def integralGeometricTateIso : adicCoeff ℤ_[l] Y ≅ integralTateSheaf Y l :=
  integralFiniteConstantIso l Y ≪≫
    HasLimit.isoOfNatIso (finiteGeometricBasisIso f l ζ hζ hc ≪≫ finiteGeometricMuDiagramIso f l)

/-- The rational genuine Tate coefficient sheaf is identified with the
native rational adic coefficient sheaf by the same basis. -/
def rationalGeometricTateIso : adicCoeff ℚ_[l] Y ≅ rationalTateSheaf Y l :=
  (rationalLocalizationIso l Y).symm ≪≫ HasColimit.isoOfNatIso
    (integralLocalizationDiagramIso Y l ≪≫
      sheafPrimeLocalizationIso Y l (integralGeometricTateIso f l ζ hζ hc))

end Geometric

end TruthMines.Core.AlgebraicGeometry.EtaleMotives
