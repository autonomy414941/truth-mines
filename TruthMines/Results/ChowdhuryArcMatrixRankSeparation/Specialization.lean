module

public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Logic.Equiv.Fintype
public import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Localization.Integer
public import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Tactic.Choose

/-!
# Specializing the obstruction on a normal rational curve

At algebraically independent nodes a nonzero left-kernel vector can be moved to
any specified row by permuting the nodes. Clear its denominators and specialize
the resulting finitely many polynomial vectors simultaneously. This yields a
single tuple of distinct nodes in a finite extension of the prime field.
-/

@[expose] public section

namespace TruthMines.Results.ChowdhuryArcMatrixRankSeparation

open Finset MvPolynomial

/-- Function field of the independent nodes of the curve. -/
abbrev GenericNodeField (p m : ℕ) [Fact p.Prime] :=
  FractionRing (MvPolynomial (Fin m) (AlgebraicClosure (ZMod p)))

/-- The generic tuple on the affine parameter line. -/
noncomputable def genericNodes (p m : ℕ) [Fact p.Prime] (i : Fin m) : GenericNodeField p m :=
  algebraMap _ _ (X i : MvPolynomial (Fin m) (AlgebraicClosure (ZMod p)))

theorem genericNodes_injective (p m : ℕ) [Fact p.Prime] :
    Function.Injective (genericNodes p m) :=
  (IsFractionRing.injective _ _).comp X_injective

private def relations {R : Type*} [CommSemiring R] {m : ℕ} (b e : ℕ)
    (t : Fin m → R) (w : Finset (Fin m) → R) : Prop :=
  ∀ (j : Fin (e + 1)) (S : Finset (Fin m)), S.card + 1 = b →
    ∑ i ∈ univ \ S, (t i) ^ j.val * w (insert i S) = 0

private theorem clear_kernel {K : Type*} [Field K] {m b e : ℕ}
    (v : Finset (Fin m) → FractionRing (MvPolynomial (Fin m) K))
    {C : Finset (Fin m)} (hv : v C ≠ 0)
    (h : relations b e (fun i => algebraMap _ _ (X i : MvPolynomial (Fin m) K)) v) :
    ∃ w : Finset (Fin m) → MvPolynomial (Fin m) K, w C ≠ 0 ∧ relations b e X w := by
  classical
  let P := MvPolynomial (Fin m) K
  let E := FractionRing P
  let φ := algebraMap P E
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors P) v
  choose w hw using hd
  have hw' (D : Finset (Fin m)) : φ (w D) = φ d.val * v D := by
    simpa [φ, Algebra.smul_def] using hw D
  have hφ := IsFractionRing.injective P E
  have hd' : φ d.val ≠ 0 := (map_ne_zero_iff φ hφ).mpr
    (mem_nonZeroDivisors_iff_ne_zero.mp d.property)
  refine ⟨w, ?_, ?_⟩
  · intro hz
    exact (mul_ne_zero hd' hv) (by rw [← hw', hz, map_zero])
  · intro j S hS
    apply hφ
    simp only [map_zero, map_sum, map_mul, map_pow]
    change ∑ i ∈ univ \ S, φ (X i) ^ j.val * φ (w (insert i S)) = 0
    simp_rw [hw', ← mul_left_comm (φ d.val)]
    rw [← Finset.mul_sum, h j S hS, mul_zero]

private theorem move_kernel {K : Type*} [Field K] {m b e : ℕ}
    {C D : Finset (Fin m)} (hcard : D.card = C.card)
    (w : Finset (Fin m) → MvPolynomial (Fin m) K)
    (hw : w C ≠ 0) (h : relations b e X w) :
    ∃ v : Finset (Fin m) → MvPolynomial (Fin m) K, v D ≠ 0 ∧ relations b e X v := by
  classical
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_map_finset_eq D C hcard
  let ψ := rename (R := K) σ.symm
  let v := fun S : Finset (Fin m) => ψ (w (S.map σ.toEmbedding))
  refine ⟨v, ?_, ?_⟩
  · simpa [v, ψ, hσ, rename_eq_zero_iff_of_injective _ σ.symm.injective] using hw
  · intro j S hS
    have hmap : (univ \ S).map σ.toEmbedding = univ \ S.map σ.toEmbedding := by
      rw [Finset.map_sdiff, Finset.map_univ_equiv]
    have ha := congrArg ψ (h j (S.map σ.toEmbedding) (by simpa using hS))
    rw [← hmap, Finset.sum_map] at ha
    simpa [ψ, v, Finset.map_insert] using ha

private theorem simultaneous_nonvanishing {K : Type*} [Field K] [Infinite K] {m : ℕ}
    {ι : Type*} [Fintype ι] (q : ι → MvPolynomial (Fin m) K) (hq : ∀ a, q a ≠ 0) :
    ∃ t : Fin m → K, Function.Injective t ∧ ∀ a, eval t (q a) ≠ 0 := by
  classical
  let I := { ij : Fin m × Fin m // ij.1 ≠ ij.2 }
  let f : ι ⊕ I → MvPolynomial (Fin m) K := Sum.elim q fun ij => X ij.val.1 - X ij.val.2
  have hf : ∀ a, f a ≠ 0 := by
    rintro (a | ij)
    · exact hq a
    · exact sub_ne_zero.mpr (X_injective.ne ij.property)
  obtain ⟨t, ht⟩ : ∃ t : Fin m → K, eval t (∏ a, f a) ≠ 0 := by
    by_contra! h
    have hz : ∏ a, f a = 0 := MvPolynomial.funext fun x => by simpa using h x
    exact Finset.prod_ne_zero_iff.mpr (fun a _ => hf a) hz
  have ht' : ∀ a, eval t (f a) ≠ 0 := by
    simpa only [map_prod, Finset.prod_ne_zero_iff, mem_univ, forall_const] using ht
  refine ⟨t, ?_, fun a => ht' (.inl a)⟩
  intro i j hij
  by_contra hne
  have hn := ht' (.inr (⟨(i,j), hne⟩ : I))
  simp [f, hij] at hn

/-- A deficient normalized column space at the generic tuple yields a single
finite extension and a tuple at which every coordinate has a left-kernel
witness. The witnesses for the different coordinates may differ. -/
theorem exists_finite_obstruction_of_generic (p m b e : ℕ) [Fact p.Prime]
    (h : ∃ v : Finset (Fin m) → GenericNodeField p m,
      (∃ C, C.card = b ∧ v C ≠ 0) ∧
      ∀ (j : Fin (e + 1)) (S : Finset (Fin m)), S.card + 1 = b →
        ∑ i ∈ univ \ S, (genericNodes p m i) ^ j.val * v (insert i S) = 0) :
    ∃ L : IntermediateField (ZMod p) (AlgebraicClosure (ZMod p)), Finite L ∧
      ∃ t : Fin m → L, Function.Injective t ∧
        ∀ C : Finset (Fin m), C.card = b → ∃ w : Finset (Fin m) → L, w C ≠ 0 ∧
          ∀ (j : Fin (e + 1)) (S : Finset (Fin m)), S.card + 1 = b →
            ∑ i ∈ univ \ S, (t i) ^ j.val * w (insert i S) = 0 := by
  classical
  let K := AlgebraicClosure (ZMod p)
  let Row := { C : Finset (Fin m) // C.card = b }
  obtain ⟨v, ⟨C, hC, hn⟩, h⟩ := h
  obtain ⟨w, hw, hwrel⟩ := clear_kernel (K := K) v hn h
  choose W hW hWrel using fun D : Row => move_kernel (D.property.trans hC.symm) w hw hwrel
  obtain ⟨x, hx, hxW⟩ := simultaneous_nonvanishing (fun D : Row => W D D.val) hW
  let values : Fin m ⊕ (Row × Finset (Fin m)) → K :=
    Sum.elim x fun DC => eval x (W DC.1 DC.2)
  let L := IntermediateField.adjoin (ZMod p) (Set.range values)
  have hfin : Finite L := Module.finite_of_finite (ZMod p)
  let inL (a) : L := ⟨values a, IntermediateField.subset_adjoin _ _ (Set.mem_range_self a)⟩
  refine ⟨L, hfin, fun i => inL (.inl i), ?_, ?_⟩
  · exact fun _ _ hij => hx (congrArg Subtype.val hij)
  · intro D hD
    let D' : Row := ⟨D, hD⟩
    refine ⟨fun T => inL (.inr (D', T)), ?_, ?_⟩
    · exact fun hzero => hxW D' (congrArg Subtype.val hzero)
    · intro j S hS
      apply Subtype.ext
      have he := congrArg (eval x) (hWrel D' j S hS)
      simpa [inL, values] using he

end TruthMines.Results.ChowdhuryArcMatrixRankSeparation
