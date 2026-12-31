module

public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.ExplicitHKRWord
public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.KoszulContractionCocycle

/-!
# A free Koszul comparison into the signed two-sided bar

For any finite tuple of algebra elements, the Koszul covector is right
minus left along the diagonal. Its exterior powers map into the existing
envelope bar by antisymmetrizing actual tensor words, with the factor
`(-1)^n` forced by the opposite sign of the bar's endpoint difference.
The small Koszul complex is not assumed to be a resolution.
-/

@[expose] public noncomputable section

namespace TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.ExplicitHKRDetail

namespace KoszulWords

universe u

open Equiv AlgebraicTopology CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex
open PermutationIdentities FiniteWords
open TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild
open TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.SignedBar
open scoped Simplicial TensorProduct BigOperators

abbrev firstPermutation (n : ℕ) : Equiv.Perm (Fin (n + 1)) ≃ Fin (n + 1) × Equiv.Perm (Fin n) :=
  match n with
  | 0 => Equiv.Perm.decomposeFin
  | _ + 1 => Equiv.Perm.decomposeFin'

theorem firstPermutation_zero (n : ℕ) (i : Fin (n + 1)) (σ : Equiv.Perm (Fin n)) :
    (firstPermutation n).symm (i, σ) 0 = i := by
  cases n with
  | zero => exact (Fin.fin_one_eq_zero _).trans (Fin.fin_one_eq_zero i).symm
  | succ n => exact Equiv.Perm.decomposeFin'Symm_zero i σ

theorem firstPermutation_succ (n : ℕ) (i : Fin (n + 1)) (σ : Equiv.Perm (Fin n)) (j : Fin n) :
    (firstPermutation n).symm (i, σ) j.succ = i.succAbove (σ j) := by
  cases n with
  | zero => exact Fin.elim0 j
  | succ n => exact Equiv.Perm.decomposeFin'Symm_succ i σ j

theorem firstPermutation_sign (n : ℕ) (i : Fin (n + 1)) (σ : Equiv.Perm (Fin n)) :
    signInt ((firstPermutation n).symm (i, σ)) = (-1 : ℤ) ^ i.val * signInt σ := by
  cases n with
  | zero =>
    have hi : i = 0 := Fin.fin_one_eq_zero i
    have hs : σ = 1 := Subsingleton.elim _ _
    have he : (firstPermutation 0).symm (i, σ) = 1 := by
      apply Equiv.ext
      intro l
      exact (Fin.fin_one_eq_zero _).trans (Fin.fin_one_eq_zero _).symm
    rw [he, hs, hi]
    simp [signInt]
  | succ n =>
    have h := Equiv.Perm.sign_decomposeFin'Symm i σ
    have hh : signInt ((firstPermutation (n + 1)).symm (i, σ)) =
        (((-1 : ℤˣ) ^ i.val * Equiv.Perm.sign σ : ℤˣ) : ℤ) :=
      congrArg (fun q : ℤˣ => (q : ℤ)) h
    exact hh.trans (by simp [signInt])

theorem sum_by_first {G : Type*} [AddCommGroup G] {n : ℕ}
    (f : Equiv.Perm (Fin (n + 1)) → G)
    (g : Fin (n + 1) → Equiv.Perm (Fin n) → G)
    (h : ∀ i σ, f ((firstPermutation n).symm (i, σ)) = g i σ) :
    (∑ σ, signInt σ • f σ) =
      ∑ i, (-1 : ℤ) ^ i.val • (∑ σ, signInt σ • g i σ) := by
  calc
    _ = ∑ p : Fin (n + 1) × Equiv.Perm (Fin n),
        signInt ((firstPermutation n).symm p) • f ((firstPermutation n).symm p) :=
      (Equiv.sum_comp (firstPermutation n).symm (fun σ => signInt σ • f σ)).symm
    _ = _ := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro σ _
      rw [firstPermutation_sign, h, mul_smul]

variable {k : Type u} [CommRing k] (A : CommAlgCat.{u} k)

abbrev padded (n : ℕ) (l r : A) (a : Fin n → A) : Fin (n + 2) → A :=
  Fin.snoc (Fin.cons l a) r

def bordered (n : ℕ) (l r : A) (a : Fin n → A) : (barComplex A).X n :=
  barWord A n (padded A n l r a)

theorem contract_border_castSucc {n : ℕ} (a : Fin (n + 2) → A) (j : Fin (n + 1)) :
    Fin.contractNth j.castSucc.castSucc (· * ·) (Fin.snoc a (1 : A)) =
      Fin.snoc (Fin.contractNth j.castSucc (· * ·) a) 1 := by
  funext i
  refine Fin.lastCases ?_ (fun q => ?_) i
  · rw [Fin.snoc_last]
    exact contractNth_snoc_last_of_castSucc A n j a
  · rw [Fin.snoc_castSucc]
    exact contractNth_snoc_castSucc A n j q a

theorem border_face_left {n : ℕ} (y : Fin (n + 1) → A) :
    barFace A n 0 (bordered A (n + 1) 1 1 y) =
      bordered A n (y 0) 1 (fun j => y j.succ) := by
  rw [bordered, barFace_word]
  have h0 : (0 : Fin (n + 2)).castSucc = (0 : Fin (n + 1)).castSucc.castSucc := rfl
  rw [h0, padded, contract_border_castSucc]
  rw [show (0 : Fin (n + 1)).castSucc = 0 from rfl, contractFirst_cons, one_mul]
  rfl

theorem border_face_middle {n : ℕ} (y : Fin (n + 1) → A) (j : Fin n) :
    barFace A n j.succ.castSucc (bordered A (n + 1) 1 1 y) =
      bordered A n 1 1 (Fin.contractNth j.castSucc (· * ·) y) := by
  rw [bordered, barFace_word, padded, contract_border_castSucc, contractLater_cons]
  rfl

theorem border_face_last {n : ℕ} (y : Fin (n + 1) → A) :
    barFace A n (Fin.last (n + 1)) (bordered A (n + 1) 1 1 y) =
      bordered A n 1 (y (Fin.last n)) (fun j => y j.castSucc) := by
  rw [bordered, barFace_word, padded, contractNth_snoc_at_last]
  change (show (barComplex A).X n from barWord A n (Fin.cons 1 y)) =
    (show (barComplex A).X n from barWord A n (Fin.snoc (Fin.cons 1 (fun j => y j.castSucc)) (y (Fin.last n))))
  apply congrArg (fun t : Fin (n + 2) → A => (show (barComplex A).X n from barWord A n t))
  symm
  let v : Fin (n + 2) → A := Fin.cons 1 y
  have htail : Fin.init v = Fin.cons (1 : A) (fun j => y j.castSucc) := by
    funext i
    refine Fin.cases rfl (fun j => ?_) i
    change v j.succ.castSucc = y j.castSucc
    rw [← Fin.succ_castSucc]
    rfl
  change Fin.snoc (Fin.cons (1 : A) (fun j => y j.castSucc)) (y (Fin.last n)) = v
  rw [← htail]
  exact Fin.snoc_init_self v

end KoszulWords

namespace FreeKoszul

universe u
open Equiv AlgebraicTopology CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex
open PermutationIdentities KoszulWords
open TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild
open TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.SignedBar
open scoped Simplicial TensorProduct BigOperators

variable {k : Type u} [CommRing k] (A : CommAlgCat.{u} k)

local notation "S" => envelopeAlg A
abbrev freeKoszulModule (m : ℕ) : Type u := Fin m →₀ S

def diagonalDifference (a : A) : S :=
  (1 : A) ⊗ₜ[k] a - a ⊗ₜ[k] (1 : A)

def smallCovector {m : ℕ} (x : Fin m → A) : (freeKoszulModule A m) →ₗ[S] S :=
  Finsupp.linearCombination S (fun i => diagonalDifference A (x i))

def smallBarWordMultilinear {m : ℕ} (x : Fin m → A) (n : ℕ) :
    MultilinearMap S (fun _ : Fin n => (freeKoszulModule A m)) ((barComplex A).X n) := by
  let T := (barAlgebra A).obj (op ⦋n⦌)
  letI : Algebra S T := (endpointApp A (op ⦋n⦌)).hom.toRingHom.toAlgebra
  let L (j : Fin n) : (freeKoszulModule A m) →ₗ[S] T := Finsupp.linearCombination S
    (fun i => (barFactor A (op ⦋n⦌) ⟨j.succ.castSucc⟩).hom (x i))
  exact (MultilinearMap.mkPiAlgebra S (Fin n) T).compLinearMap L

theorem smallBarWordMultilinear_apply {m : ℕ} (x : Fin m → A) (n : ℕ) (a : Fin n → Fin m) :
    smallBarWordMultilinear A x n (fun i => Finsupp.single (a i) (1 : S)) =
      bordered A n 1 1 (x ∘ a) := by
  let T := (barAlgebra A).obj (op ⦋n⦌)
  let _ : Algebra S T := (endpointApp A (op ⦋n⦌)).hom.toRingHom.toAlgebra
  change (∏ j : Fin n, Finsupp.linearCombination S
    (fun i => (barFactor A (op ⦋n⦌) ⟨j.succ.castSucc⟩).hom (x i))
      (Finsupp.single (a j) (1 : S))) =
    (show T from barWord A n (padded A n 1 1 (x ∘ a)))
  simp only [Finsupp.linearCombination_single, one_smul]
  let factor (j : Fin (n + 2)) (b : A) : T := (barFactor A (op ⦋n⦌) ⟨j⟩).hom b
  change (∏ j : Fin n, factor j.succ.castSucc (x (a j))) =
    ∏ i : Fin (n + 2), factor i (padded A n 1 1 (x ∘ a) i)
  rw [Fin.prod_univ_castSucc (fun i : Fin (n + 2) => factor i (padded A n 1 1 (x ∘ a) i)),
    Fin.prod_univ_succ (fun i : Fin (n + 1) => factor i.castSucc (padded A n 1 1 (x ∘ a) i.castSucc))]
  have h0 : factor (0 : Fin (n + 2)) (padded A n 1 1 (x ∘ a) 0) = 1 :=
    map_one (barFactor A (op ⦋n⦌) ⟨(0 : Fin (n + 2))⟩).hom
  have hL : factor (Fin.last (n + 1)) (padded A n 1 1 (x ∘ a) (Fin.last (n + 1))) = 1 := by
    simp [padded, factor]
  rw [show (0 : Fin (n + 1)).castSucc = 0 from rfl, h0, hL, one_mul, mul_one]
  apply Finset.prod_congr rfl
  intro j _
  rw [padded, Fin.snoc_castSucc, Fin.cons_succ]
  rfl

def smallBarKoszulTerm {m : ℕ} (x : Fin m → A) (n : ℕ) :
    ⋀[S]^n ((freeKoszulModule A m)) →ₗ[S] (barComplex A).X n :=
  exteriorPower.alternatingMapLinearEquiv ((smallBarWordMultilinear A x n).alternatization)

theorem smallBarKoszulTerm_on_basis {m : ℕ} (x : Fin m → A) (n : ℕ) (a : Fin n → Fin m) :
    smallBarKoszulTerm A x n (exteriorPower.ιMulti S n (fun i => Finsupp.single (a i) 1)) =
      ∑ σ : Equiv.Perm (Fin n), signInt σ • bordered A n 1 1 (x ∘ a ∘ σ) := by
  rw [smallBarKoszulTerm, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti,
    MultilinearMap.alternatization_apply]
  apply Finset.sum_congr rfl
  intro σ _
  rw [Units.smul_def]
  exact congrArg (signInt σ • ·)
    (smallBarWordMultilinear_apply A x n (a ∘ σ))

end FreeKoszul

namespace BarBoundary

universe u

open CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex AlgebraicTopology
open PermutationIdentities FiniteWords KoszulWords
open TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.SignedBar
open scoped TensorProduct Simplicial BigOperators ChangeOfRings

variable {k : Type u} [CommRing k] (A : CommAlgCat.{u} k)

local notation "S" => envelopeAlg A

set_option backward.isDefEq.respectTransparency false in
theorem bordered_smul (n : ℕ) (l r : A) (a : Fin n → A) :
    bordered A n l r a = ((l ⊗ₜ[k] r : S)) • bordered A n 1 1 a := by
  let e := barLevelModuleIso A n
  let q (l r : A) : S := l ⊗ₜ[k] r
  let t (z : S) : extendedModule S (interior A n) :=
    z ⊗ₜ[k,algebraMap k S] interiorWord A n a
  have h (l r : A) : e.hom (bordered A n l r a) = t (q l r) := by
    exact (barLevelModuleIso_word A n (padded A n l r a)).trans (by
      simp only [padded, Fin.snoc_apply_zero, Fin.cons_zero, Fin.snoc_last, Fin.snoc_castSucc,
        Fin.cons_succ, t, q])
  apply (ModuleCat.mono_iff_injective e.hom).mp inferInstance
  rw [map_smul, h, h]
  change t (q l r) = t (q l r * q 1 1)
  rw [show q 1 1 = (1 : S) from rfl, mul_one]

def antisymBar (n : ℕ) (y : Fin n → A) : (barComplex A).X n :=
  ∑ σ : Equiv.Perm (Fin n), signInt σ • bordered A n 1 1 (y ∘ σ)

def antisymBarFace {n : ℕ} (y : Fin (n + 1) → A) (i : Fin (n + 2)) : (barComplex A).X n :=
  ∑ σ : Equiv.Perm (Fin (n + 1)), signInt σ • barFace A n i (bordered A (n + 1) 1 1 (y ∘ σ))

theorem antisymBarFace_middle {n : ℕ} (y : Fin (n + 1) → A) (j : Fin n) :
    antisymBarFace A y j.succ.castSucc = 0 := by
  unfold antisymBarFace
  apply cancellation_under_swap _ j.castSucc j.succ
      (fun h => Nat.ne_of_lt (Nat.lt_succ_self j.val) (congrArg Fin.val h))
  intro σ
  rw [border_face_middle, border_face_middle]
  exact congrArg (bordered A n 1 1)
    (AntisymmetricWords.contract_adjacent_swap A (y ∘ σ) j)

theorem antisymBarFace_last {n : ℕ} (y : Fin (n + 1) → A) :
    antisymBarFace A y (Fin.last (n + 1)) =
      (-1 : ℤ) ^ n •
        (∑ σ : Equiv.Perm (Fin (n + 1)), signInt σ •
          bordered A n 1 (y (σ 0)) (fun j => y (σ j.succ))) := by
  unfold antisymBarFace
  apply sum_under_rotate
  intro σ
  rw [border_face_last]
  have h0 := congrArg (fun i => y (σ i)) (finRotate_last (n := n))
  have hs : (fun j : Fin n => (y ∘ (σ * finRotate (n + 1))) j.castSucc) =
      (fun j : Fin n => y (σ j.succ)) :=
    funext fun j => congrArg (fun i => y (σ i))
      (Fin.ext (coe_finRotate_of_ne_last (Fin.castSucc_ne_last j)))
  exact congrArg₂ (bordered A n 1) h0 hs

set_option backward.isDefEq.respectTransparency false in
/-- Only the two endpoints survive antisymmetrizing the ordinary two-sided bar boundary. -/
theorem antisymBar_d {n : ℕ} (y : Fin (n + 1) → A) :
    (barComplex A).d (n + 1) n (antisymBar A (n + 1) y) =
      ∑ i : Fin (n + 1), (-1 : ℤ) ^ i.val •
        (((y i ⊗ₜ[k] (1 : A) : S) - ((1 : A) ⊗ₜ[k] y i : S)) •
          antisymBar A n (y ∘ i.succAbove)) := by
  let D : (barComplex A).X (n + 1) →ₗ[S] (barComplex A).X n := ((barComplex A).d (n + 1) n).hom
  let v (σ : Equiv.Perm (Fin (n + 1))) := bordered A (n + 1) 1 1 (y ∘ σ)
  let b (σ : Equiv.Perm (Fin (n + 1))) (i : Fin (n + 2)) := barFace A n i (v σ)
  let L (σ : Equiv.Perm (Fin (n + 1))) := bordered A n (y (σ 0)) 1 (fun j => y (σ j.succ))
  let R (σ : Equiv.Perm (Fin (n + 1))) := bordered A n 1 (y (σ 0)) (fun j => y (σ j.succ))
  let T : Fin (n + 2) → (barComplex A).X n := antisymBarFace A y
  have hδ : (barComplex A).d (n + 1) n = ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val • barFace A n i :=
    AlternatingFaceMapComplex.obj_d_eq _ n
  have hd (σ : Equiv.Perm (Fin (n + 1))) : D (v σ) = ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val • b σ i := by
    change (barComplex A).d (n + 1) n (v σ) = _
    rw [hδ]
    change ((∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val • barFace A n i)).hom (v σ) = _
    simp only [ModuleCat.hom_sum, ModuleCat.hom_zsmul, LinearMap.sum_apply, LinearMap.smul_apply, b]
  change D (∑ σ, signInt σ • v σ) = _
  calc
    _ = ∑ σ, signInt σ • D (v σ) := by
      rw [map_sum]
      exact Finset.sum_congr rfl (fun σ _ => map_zsmul D (signInt σ) (v σ))
    _ = ∑ σ, signInt σ • (∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val • b σ i) :=
      Finset.sum_congr rfl (fun σ _ => congrArg (signInt σ • ·) (hd σ))
    _ = ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val • T i := by
      change (∑ σ, signInt σ • (∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val • b σ i)) =
        ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val • (∑ σ, signInt σ • b σ i)
      simp_rw [Finset.smul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl
        (fun σ _ => smul_comm (signInt σ) ((-1 : ℤ) ^ i.val) (b σ i)))
    _ = (∑ σ, signInt σ • L σ) - (∑ σ, signInt σ • R σ) := by
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ]
      simp only [Fin.val_castSucc, Fin.val_zero, pow_zero, one_smul, Fin.val_last]
      have hz : (∑ j : Fin n, (-1 : ℤ) ^ j.succ.val • T j.succ.castSucc) = 0 :=
        Finset.sum_eq_zero (fun j _ => by rw [show T j.succ.castSucc = 0 from
          antisymBarFace_middle A y j, smul_zero])
      have h0 : T (0 : Fin (n + 2)) = ∑ σ, signInt σ • L σ :=
        Finset.sum_congr rfl (fun σ _ => congrArg (signInt σ • ·) (border_face_left A (y ∘ σ)))
      have hL : T (Fin.last (n + 1)) = (-1 : ℤ) ^ n • (∑ σ, signInt σ • R σ) :=
        antisymBarFace_last A y
      rw [hz, add_zero, hL, smul_smul]
      have hm : (-1 : ℤ) ^ (n + 1) * (-1 : ℤ) ^ n = -1 := by
        rw [pow_succ, mul_assoc, mul_comm (-1 : ℤ), ← mul_assoc, ← mul_pow]
        norm_num
      rw [hm, neg_one_smul, sub_eq_add_neg]
      exact congrArg (fun w => w + -(∑ σ, signInt σ • R σ)) h0
    _ = ∑ σ, signInt σ • (L σ - R σ) := by simp only [smul_sub, Finset.sum_sub_distrib]
    _ = _ := by
      let δ (i : Fin (n + 1)) : S := y i ⊗ₜ[k] (1 : A) - (1 : A) ⊗ₜ[k] y i
      have he (i : Fin (n + 1)) (σ : Equiv.Perm (Fin n)) :
          L ((firstPermutation n).symm (i, σ)) - R ((firstPermutation n).symm (i, σ)) =
            δ i • bordered A n 1 1 (y ∘ i.succAbove ∘ σ) := by
        let ρ := (firstPermutation n).symm (i, σ)
        have h0 : ρ 0 = i := firstPermutation_zero n i σ
        have hs : (fun j : Fin n => y (ρ j.succ)) = y ∘ i.succAbove ∘ σ :=
          funext fun j => congrArg y (firstPermutation_succ n i σ j)
        change bordered A n (y (ρ 0)) 1 (fun j => y (ρ j.succ)) -
          bordered A n 1 (y (ρ 0)) (fun j => y (ρ j.succ)) = _
        rw [h0, hs, bordered_smul A n (y i) 1, bordered_smul A n 1 (y i), ← sub_smul]
      rw [sum_by_first (fun σ => L σ - R σ)
        (fun i σ => δ i • bordered A n 1 1 (y ∘ i.succAbove ∘ σ)) he]
      apply Finset.sum_congr rfl
      intro i _
      congr 1
      dsimp only [antisymBar]
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl (fun σ _ => smul_comm (signInt σ) (δ i) _)

end BarBoundary

namespace SmallBarComparison

universe u
open CategoryTheory CategoryTheory.Limits HomologicalComplex
open FreeKoszul BarBoundary
open PermutationIdentities
open TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild
open TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.SignedBar
open TruthMines.Core.AlgebraicGeometry.Hodge.PolynomialHKR.Koszul
open scoped TensorProduct BigOperators

variable {k : Type u} [CommRing k] (A : CommAlgCat.{u} k)

local notation "S" => envelopeAlg A

set_option backward.isDefEq.respectTransparency false in
theorem smallBarTerm_boundary {m : ℕ} (x : Fin m → A) (n : ℕ) :
    ((barComplex A).d (n + 1) n).hom.comp (smallBarKoszulTerm A x (n + 1)) =
      - (smallBarKoszulTerm A x n).comp (contract (smallCovector A x) n) := by
  apply exteriorPower.linearMap_ext
  apply Module.Basis.ext_alternating (Finsupp.basisSingleOne (ι := Fin m) (R := S))
  intro a _ha
  let v : Fin (n + 1) → freeKoszulModule A m := fun j => Finsupp.single (a j) 1
  change (barComplex A).d (n + 1) n (smallBarKoszulTerm A x (n + 1) (exteriorPower.ιMulti S (n+1) v)) =
    - smallBarKoszulTerm A x n (contract (smallCovector A x) n (exteriorPower.ιMulti S (n+1) v))
  rw [show smallBarKoszulTerm A x (n + 1) (exteriorPower.ιMulti S (n+1) v) =
    antisymBar A (n + 1) (x ∘ a) from smallBarKoszulTerm_on_basis A x _ a]
  rw [antisymBar_d, contract_wedge_multi, map_sum, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul]
  have hsmall : smallCovector A x (v j) = diagonalDifference A (x (a j)) := by
    unfold smallCovector v
    rw [Finsupp.linearCombination_single, one_smul]
  have hbar : smallBarKoszulTerm A x n
      (exteriorPower.ιMulti S n (fun t => v (j.succAbove t))) =
        antisymBar A n (x ∘ a ∘ j.succAbove) :=
    smallBarKoszulTerm_on_basis A x n (a ∘ j.succAbove)
  rw [hsmall, hbar, ← Int.cast_smul_eq_zsmul S, Int.cast_pow, Int.cast_neg, Int.cast_one]
  change (-1 : S) ^ j.val •
      (((x (a j) ⊗ₜ[k] (1 : A) : S) - ((1 : A) ⊗ₜ[k] x (a j) : S)) •
        antisymBar A n (x ∘ a ∘ j.succAbove)) =
      - (((-1 : S) ^ j.val * diagonalDifference A (x (a j))) •
        antisymBar A n (x ∘ a ∘ j.succAbove))
  rw [show ((x (a j) ⊗ₜ[k] (1 : A) : S) - ((1 : A) ⊗ₜ[k] x (a j) : S)) =
    -diagonalDifference A (x (a j)) from (neg_sub _ _).symm, neg_smul, smul_neg, smul_smul]

def signedSmallBarTerm {m : ℕ} (x : Fin m → A) (n : ℕ) :
    (covectorComplex (smallCovector A x)).X n ⟶ (barComplex A).X n :=
  ModuleCat.ofHom (((-1 : ℤ) ^ n) • smallBarKoszulTerm A x n)

set_option backward.isDefEq.respectTransparency false in
/-- The comparison uses the sign switching left-minus-right to right-minus-left. -/
def smallKoszulIntoBar {m : ℕ} (x : Fin m → A) :
    covectorComplex (smallCovector A x) ⟶ barComplex A := by
  refine ChainComplex.ofHom (signedSmallBarTerm A x) (fun n => ?_)
  rw [covectorComplex_d]
  apply ModuleCat.hom_ext
  change ((barComplex A).d (n + 1) n).hom.comp
      (((-1 : ℤ) ^ (n + 1)) • smallBarKoszulTerm A x (n + 1)) =
    (((-1 : ℤ) ^ n) • smallBarKoszulTerm A x n).comp (contract (smallCovector A x) n)
  rw [LinearMap.comp_smul, LinearMap.smul_comp, smallBarTerm_boundary,
    pow_succ, mul_neg, mul_one, neg_smul, smul_neg, neg_neg]

theorem smallKoszulIntoBar_f {m : ℕ} (x : Fin m → A) (n : ℕ) (a : Fin n → Fin m) :
    (smallKoszulIntoBar A x).f n (exteriorPower.ιMulti S n
      (fun j => Finsupp.single (a j) (1 : S))) =
      (-1 : ℤ) ^ n • antisymBar A n (x ∘ a) := by
  change (-1 : ℤ) ^ n • smallBarKoszulTerm A x n
      (exteriorPower.ιMulti S n (fun j => Finsupp.single (a j) (1 : S))) = _
  exact congrArg (((-1 : ℤ) ^ n) • ·) (smallBarKoszulTerm_on_basis A x n a)

end SmallBarComparison

end TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.ExplicitHKRDetail
