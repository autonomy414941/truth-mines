module

public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.SignedBarHochschild
public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.CanonicalAffineHKR
public import Mathlib.Algebra.Homology.DerivedCategory.Basic

/-!
# Affine derived Hochschild–Kostant–Rosenberg

For a smooth commutative algebra over a field, the signed Hochschild
complex is formal in the derived category of modules over that algebra.
A chain realization of inverse intrinsic HKR lifts each inverse class
to cycles by projectivity of the exterior Kähler module. This is an
affine statement using the smooth homology comparison of Weibel,
An Introduction to Homological Algebra, Theorem 9.4.7, and Loday,
Cyclic Homology, §§3.4.4–3.4.9. The original HKR Theorem 5.2 treats
the regular affine case over a perfect field. Here the affine chain
statement follows by applying projectivity to the native HKR theorem.
No strict naturality of the chosen representatives, multiplication
on chain complexes, or global sheaf decomposition is asserted.
-/

@[expose] public section

noncomputable section

universe u w

namespace TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.SignedBar

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open scoped TensorProduct
open TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild

section Smooth

open scoped KaehlerDifferential
open TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.ResolvedCap
open TruthMines.Core.AlgebraicGeometry.Hodge.PolynomialHKR.Koszul

variable {K : Type u} [Field K] (A : CommAlgCat.{u} K)

/-- The chain complex of actual exterior powers of Kähler differentials,
with the zero differential (not the de Rham differential). -/
def affineKahlerFormsComplex : ChainComplex (ModuleCat.{u} A) ℕ where
  X n := ModuleCat.of A (⋀[A]^n Ω[A⁄K])
  d _ _ := 0
  shape _ _ _ := rfl
  d_comp_d' _ _ _ _ _ := zero_comp

theorem affineKahlerFormsComplex_d (i j : ℕ) : (affineKahlerFormsComplex A).d i j = 0 := rfl

def affineKahlerFormsHomologyIso (n : ℕ) :
    (affineKahlerFormsComplex A).homology n ≅ (affineKahlerFormsComplex A).X n :=
  zeroTermIso _ (affineKahlerFormsComplex_d A) n

variable [Algebra.Smooth K A]

/-- Intrinsic affine HKR, evaluated on the actual classical signed Hochschild
chain complex rather than merely a resolution-independent Tor object. -/
def classicalAffineHKR (n : ℕ) : (classicalHochschildComplex A).homology n ≅
    (affineKahlerFormsComplex A).X n :=
  (classicalHochschildHomology A n).symm ≪≫ intrinsicSmoothAffineHKR K A n

theorem affineFormProjective (n : ℕ) : Projective ((affineKahlerFormsComplex A).X n) := by
  change Projective (ModuleCat.of A (⋀[A]^n Ω[A⁄K]))
  let hp : Module.Projective A (⋀[A]^n Ω[A⁄K]) := exteriorPower_projective A Ω[A⁄K] n
  exact (ModuleCat.of A (⋀[A]^n Ω[A⁄K])).projective_of_categoryTheory_projective

/-- A cycle representative lifting the inverse intrinsic HKR map, chosen using
projectivity of the true exterior Kähler module. -/
def affineHKRCycleLift (n : ℕ) :
    (affineKahlerFormsComplex A).X n ⟶ (classicalHochschildComplex A).cycles n :=
  letI : Projective ((affineKahlerFormsComplex A).X n) := affineFormProjective A n
  Projective.factorThru (classicalAffineHKR A n).inv ((classicalHochschildComplex A).homologyπ n)

set_option linter.style.haveILetI false in
theorem affineHKRCycleLift_comp (n : ℕ) :
    affineHKRCycleLift A n ≫ (classicalHochschildComplex A).homologyπ n = (classicalAffineHKR A n).inv := by
  letI : Projective ((affineKahlerFormsComplex A).X n) := affineFormProjective A n
  exact Projective.factorThru_comp (classicalAffineHKR A n).inv
    ((classicalHochschildComplex A).homologyπ n)

/-- A genuine affine chain realization of inverse intrinsic HKR. The
chain representative is chosen, not claimed to be a strictly natural
antisymmetrization on chains. -/
def affineHKRChainMap : affineKahlerFormsComplex A ⟶ classicalHochschildComplex A :=
  ChainComplex.ofHom
    (fun n => affineHKRCycleLift A n ≫ (classicalHochschildComplex A).iCycles n)
    (fun n => by
      rw [Category.assoc, iCycles_d, comp_zero, affineKahlerFormsComplex_d, zero_comp])


theorem affineHKRChainMap_cycles (n : ℕ) :
    cyclesMap (affineHKRChainMap A) n =
      (affineKahlerFormsComplex A).iCycles n ≫ affineHKRCycleLift A n := by
  rw [← cancel_mono ((classicalHochschildComplex A).iCycles n), cyclesMap_i, Category.assoc]
  rfl

/-- The chain realization induces precisely the inverse of canonical intrinsic
HKR in every degree, not an unexplained choice of homology isomorphism. -/
theorem affineHKRChainMap_homology (n : ℕ) :
    homologyMap (affineHKRChainMap A) n =
      (affineKahlerFormsHomologyIso A n).hom ≫ (classicalAffineHKR A n).inv := by
  rw [← cancel_epi ((affineKahlerFormsComplex A).homologyπ n), homologyπ_naturality,
    affineHKRChainMap_cycles, Category.assoc, affineHKRCycleLift_comp]
  exact (congrArg (fun f => f ≫ (classicalAffineHKR A n).inv)
    (zeroTermIso_homologyπ _ (affineKahlerFormsComplex_d A) n).symm).trans (Category.assoc _ _ _)

/-- For smooth affine algebras over any field, the classical signed Hochschild
complex is formal as a complex of modules over the algebra. -/
theorem affineHKRChainMap_quasiIso : QuasiIso (affineHKRChainMap A) := by
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap, affineHKRChainMap_homology]
  infer_instance

theorem affineHKRChainMap_comm_natTor (n : ℕ) :
    homologyMap (affineHKRChainMap A) n ≫ (classicalHochschildHomology A n).inv =
      (affineKahlerFormsHomologyIso A n).hom ≫ (intrinsicSmoothAffineHKR K A n).inv := by
  let z := affineKahlerFormsHomologyIso A n
  let b := classicalHochschildHomology A n
  let e : relative K A n ≅ (affineKahlerFormsComplex A).X n := intrinsicSmoothAffineHKR K A n
  rw [affineHKRChainMap_homology]
  change (z.hom ≫ e.inv ≫ b.hom) ≫ b.inv = z.hom ≫ e.inv
  calc
    _ = z.hom ≫ (e.inv ≫ b.hom) ≫ b.inv := Category.assoc _ _ _
    _ = z.hom ≫ e.inv ≫ (b.hom ≫ b.inv) :=
      congrArg (fun x => z.hom ≫ x) (Category.assoc _ _ _)
    _ = z.hom ≫ e.inv := by rw [b.hom_inv_id, Category.comp_id]

/-- Genuine affine derived HKR, in Mathlib's derived category of modules
over the algebra. A degree n chain term is placed in cochain degree -n. -/
def affineHKRDerivedIso [HasDerivedCategory.{w} (ModuleCat.{u} A)] :
    DerivedCategory.Q.obj ((affineKahlerFormsComplex A).extend ComplexShape.embeddingDownNat) ≅
      DerivedCategory.Q.obj ((classicalHochschildComplex A).extend ComplexShape.embeddingDownNat) := by
  let f := HomologicalComplex.extendMap (affineHKRChainMap A) ComplexShape.embeddingDownNat
  have hf : QuasiIso f :=
    (quasiIso_extendMap_iff (affineHKRChainMap A) ComplexShape.embeddingDownNat).2
      (affineHKRChainMap_quasiIso A)
  letI : IsIso (DerivedCategory.Q.map f) := (DerivedCategory.isIso_Q_map_iff_quasiIso (ModuleCat.{u} A) f).2 hf
  exact asIso (DerivedCategory.Q.map f)


set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 350000 in
/-- Two chain maps from the affine forms model that induce the same
map on every homology group are chain-homotopic. In particular the
choice of lifts in the affine formality theorem has no effect on the
homotopy class. -/
def affineHKRChainMap_uniqueUpToHomotopy
    (f g : affineKahlerFormsComplex A ⟶ classicalHochschildComplex A)
    (hh : ∀ n, homologyMap f n = homologyMap g n) : Homotopy f g := by
  let Z := affineKahlerFormsComplex A
  let C := classicalHochschildComplex A
  let liftAt (n : ℕ) : { v : Z.X n ⟶ C.X (n + 1) //
      v ≫ C.d (n + 1) n = f.f n - g.f n } := by
    letI : Projective (Z.X n) := affineFormProjective A n
    let e := (Z.sc n).cyclesIsoX₂ (affineKahlerFormsComplex_d A _ _)
    let δ : Z.X n ⟶ C.cycles n := e.inv ≫ (cyclesMap f n - cyclesMap g n)
    have ef : cyclesMap f n ≫ C.homologyπ n = Z.homologyπ n ≫ homologyMap f n :=
      (homologyπ_naturality f n).symm
    have eg : cyclesMap g n ≫ C.homologyπ n = Z.homologyπ n ≫ homologyMap g n :=
      (homologyπ_naturality g n).symm
    have hδ : δ ≫ C.homologyπ n = 0 := by
      rw [show δ = _ from rfl, Category.assoc, Preadditive.sub_comp, ef, eg, hh n,
        sub_self, comp_zero]
    let D := ShortComplex.mk (C.toCycles (n + 1) n) (C.homologyπ n)
      (C.toCycles_comp_homologyπ _ _)
    have exactD : D.Exact := (D.exact_and_epi_g_iff_g_is_cokernel.mpr
      ⟨C.homologyIsCokernel (n + 1) n ((ComplexShape.down ℕ).prev_eq' (by rfl))⟩).1
    let p := kernel.lift (C.homologyπ n) (C.toCycles (n + 1) n)
      (C.toCycles_comp_homologyπ _ _)
    letI : Epi p := exactD.epi_kernelLift
    let x := kernel.lift (C.homologyπ n) δ hδ
    let v := Projective.factorThru x p
    refine ⟨v, ?_⟩
    have hv : v ≫ p = x := Projective.factorThru_comp x p
    have dp : p ≫ kernel.ι (C.homologyπ n) ≫ C.iCycles n = C.d (n + 1) n := by
      rw [show p = _ from rfl, kernel.lift_ι_assoc, toCycles_i]
    have eι : e.inv ≫ Z.iCycles n = 𝟙 _ := (Z.sc n).cyclesIsoX₂_inv_hom_id _
    have wf : cyclesMap f n ≫ C.iCycles n = Z.iCycles n ≫ f.f n := cyclesMap_i f n
    have wg : cyclesMap g n ≫ C.iCycles n = Z.iCycles n ≫ g.f n := cyclesMap_i g n
    calc
      _ = (v ≫ p) ≫ kernel.ι (C.homologyπ n) ≫ C.iCycles n := by rw [Category.assoc, dp]
      _ = δ ≫ C.iCycles n := by rw [hv, show x = _ from rfl, kernel.lift_ι_assoc]
      _ = _ := by
        rw [show δ = _ from rfl, Category.assoc, Preadditive.sub_comp, wf, wg,
          Preadditive.comp_sub, ← Category.assoc e.inv, ← Category.assoc e.inv, eι,
          Category.id_comp, Category.id_comp]
  have hl (n : ℕ) : (liftAt n).val ≫ C.d (n + 1) n = f.f n - g.f n := (liftAt n).property
  let h (i j : ℕ) : Z.X i ⟶ C.X j :=
    if e : i + 1 = j then (liftAt i).val ≫ eqToHom (congrArg C.X e) else 0
  have hz (i j : ℕ) (hr : ¬ (ComplexShape.down ℕ).Rel j i) : h i j = 0 := by
    change ¬ i + 1 = j at hr
    exact dite_eq_right hr
  have hs (i : ℕ) : h i (i + 1) = (liftAt i).val := by
    change (if h : i + 1 = i + 1 then (liftAt i).val ≫ eqToHom (congrArg C.X h) else 0) = _
    rw [dite_eq_left rfl]
    exact Category.comp_id _
  have eq : Homotopy.nullHomotopicMap h = f - g := by
    apply HomologicalComplex.Hom.ext
    funext n
    change (Homotopy.nullHomotopicMap h).f n = f.f n - g.f n
    cases n with
    | zero => rw [ChainComplex.nullHomotopicMap_f_zero, hs, hl]
    | succ n =>
      rw [ChainComplex.nullHomotopicMap_f_succ, affineKahlerFormsComplex_d,
        zero_comp, zero_add, hs (n + 1)]
      exact hl (n + 1)
  exact Homotopy.equivSubZero.symm (eq ▸ Homotopy.nullHomotopy h hz)



/-- Any chain realization of the inverse intrinsic HKR homology map
represents the same homotopy class as the chosen cycle lift. -/
def affineHKRChainMap_homotopic
    (f : affineKahlerFormsComplex A ⟶ classicalHochschildComplex A)
    (hf : ∀ n, homologyMap f n =
      (affineKahlerFormsHomologyIso A n).hom ≫ (classicalAffineHKR A n).inv) :
    Homotopy f (affineHKRChainMap A) :=
  affineHKRChainMap_uniqueUpToHomotopy A f (affineHKRChainMap A)
    (fun n => (hf n).trans (affineHKRChainMap_homology A n).symm)

end Smooth

end TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.SignedBar
