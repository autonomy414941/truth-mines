module

public import TruthMines.Core.RingTheory.LocalHomological.Codepth.ProductCuts
public import TruthMines.Core.RingTheory.LocalHomological.GrowthBound
public import Mathlib.Algebra.Order.Field.GeomSum

@[expose] public noncomputable section

universe u

namespace TruthMines.Core.RingTheory.LocalHomological.Codepth

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.CategoryTheory.MonoidalCategory
open HomologicalComplex ComplexShape IsLocalRing Finset
open TruthMines.Core.RingTheory.LocalHomological
open TruthMines.Core.RingTheory.LocalHomological.ComplexTensor

variable {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

/-- Ordinary polynomial bound for the values in nonnegative homological
degrees of one fixed native complex. -/
def PolyBound (F : LengthTheory R) (W : FiniteComplex R) (d : ℕ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ i : ℕ, F.value (i:ℤ) W ≤ C * ((i+1:ℕ):ℝ)^d

theorem PolyBound.apply_int {F : LengthTheory R} {W : FiniteComplex R} {d : ℕ}
    {C : ℝ} (hC : 0 ≤ C) (h : ∀ i : ℕ, F.value (i:ℤ) W ≤ C*((i+1:ℕ):ℝ)^d)
    (i : ℕ) (j : ℤ) (hj : j ≤ (i:ℤ)) :
    F.value j W ≤ C*((i+1:ℕ):ℝ)^d := by
  by_cases hn : j<0
  · rw [F.negative j W hn]; positivity
  · have he : (j.toNat:ℤ)=j := by omega
    rw [← he]
    exact (h j.toNat).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (by exact_mod_cast (show j.toNat+1≤ i+1 by omega)) _) hC)

theorem PolyBound.mono {F : LengthTheory R} {W : FiniteComplex R} {d e : ℕ}
    (h : PolyBound F W d) (he : d ≤ e) : PolyBound F W e := by
  obtain ⟨C,hC,h⟩ := h
  exact ⟨C,hC,fun i => (h i).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by exact_mod_cast (show 1≤ i+1 by omega)) he) hC)⟩

theorem PolyBound.shift {F : LengthTheory R} {W : FiniteComplex R} {d : ℕ}
    (h : PolyBound F W d) (a : ℕ) : PolyBound F (W.shift a) d := by
  obtain ⟨C,hC,h⟩ := h
  exact ⟨C,hC,fun i => by rw [F.shift]; exact PolyBound.apply_int hC h i _ (by omega)⟩

/-- The previously converted heads are finite complexes. Tensoring
them into a fixed complex preserves its polynomial growth degree. -/
theorem PolyBound.advance {F : LengthTheory R} {W A : FiniteComplex R} {d : ℕ}
    (h : PolyBound F (finiteTensor W A) d) (X : FiniteMod R) (n : ℕ) :
    PolyBound F (finiteTensor W (TruthMines.Core.RingTheory.LocalHomological.Codepth.advance X A n)) d := by
  have hb : PolyBound F (finiteTensor W (finiteTensor (resolutionHead X n) A)) d := by
    by_cases hn : n=0
    · subst n
      have hz : ∀ i, IsZero ((resolutionHead X 0).obj.X i) := by
        intro i
        by_cases hi : 0 < i
        · exact (resolutionHead X 0).zero i hi
        · exact CochainComplex.isZero_of_isStrictlyGE
            (TruthMines.Core.CategoryTheory.brutalGE X.freeCpx.obj 1) 1 i (by omega)
      have hz' : ∀ i, IsZero ((tensor (resolutionHead X 0).obj A.obj).X i) := by
        intro i
        apply (IsZero.iff_id_eq_zero _).2
        apply HomologicalComplex.mapBifunctor.hom_ext
        intro a b hab
        exact (summand_zero_left _ _ a b (hz a)).eq_of_src _ _
      have hz'' : ∀ i, IsZero ((tensor W.obj (tensor (resolutionHead X 0).obj A.obj)).X i) := by
        intro i
        apply (IsZero.iff_id_eq_zero _).2
        apply HomologicalComplex.mapBifunctor.hom_ext
        intro a b hab
        exact (summand_zero_right _ _ a b (hz' b)).eq_of_src _ _
      refine ⟨0,le_rfl,fun i => ?_⟩
      rw [F.acyclic _ _ (fun j =>
        ((HomologicalComplex.exactAt_iff (tensor W.obj (tensor (resolutionHead X 0).obj A.obj)) j).mpr
          (ShortComplex.exact_of_isZero_X₂ _ (hz'' j))).isZero_homology)]
      simp
    obtain ⟨C,hC,h⟩ := h
    let m := n-1
    have he : (resolutionHead X n).obj = (X.freeCpx.toFiniteComplex.cut m).obj := by
      change TruthMines.Core.CategoryTheory.brutalGE _ (-(n:ℤ)+1) =
        TruthMines.Core.CategoryTheory.brutalGE _ (-(m:ℤ))
      congr 1
      dsimp [m]; omega
    refine ⟨(∑ j ∈ range (m+1), (X.rank j:ℝ))*C, by positivity, fun i => ?_⟩
    rw [F.iso _ _ (finiteTensor W (finiteTensor (X.freeCpx.toFiniteComplex.cut m) A))
      ((rightFunctor A.obj ⋙ leftFunctor W.obj).mapIso (eqToIso he))]
    calc
      _ ≤ ∑ j∈range (m+1), (X.rank j:ℝ)*F.value ((i:ℤ)-j) (finiteTensor W A) :=
        F.nestedCutBound W A X.freeCpx i m
      _ ≤ ∑ j∈range (m+1), (X.rank j:ℝ)*(C*((i+1:ℕ):ℝ)^d) :=
        sum_le_sum (fun j hj => mul_le_mul_of_nonneg_left (PolyBound.apply_int hC h i _ (by omega)) (by positivity))
      _ = _ := by rw [← sum_mul]; ring
  obtain ⟨C,hC,hC'⟩ := hb.shift 1
  exact ⟨C,hC,fun i => by
    rw [F.iso _ _ ((finiteTensor W (finiteTensor (resolutionHead X n) A)).shift 1)
      (CochainComplex.mapBifunctorShift₂Iso _ _ (curriedTensor (ModuleCat R)) 1)]
    exact hC' i⟩

/-- Fold the converted heads in the same order as the chain connectors. -/
def headProduct (X : FiniteMod R) (A : FiniteComplex R) : List ℕ → FiniteComplex R
  | [] => A
  | n::ns => headProduct X (TruthMines.Core.RingTheory.LocalHomological.Codepth.advance X A n) ns

theorem PolyBound.headProduct {F : LengthTheory R} {W A : FiniteComplex R} {d : ℕ}
    (h : PolyBound F (finiteTensor W A) d) (X : FiniteMod R) (ns : List ℕ) :
    PolyBound F (finiteTensor W (headProduct X A ns)) d := by
  induction ns generalizing A with
  | nil => exact h
  | cons n ns ih => exact ih (h.advance X n)

variable (G : MaximalGenerators R) (X : FiniteMod R)
variable (hb : ∀ n, 0 < (X.rank n:ℝ))
variable (hu : SubexpUpper (normalized (bettiSeq X) 1))
variable (A : RateMean (envelope (bettiSeq X) 1) 1)

abbrev meanTheory (s : ℕ) : LengthTheory R :=
  iterTheory X hb one_pos hu A G.baseTheory s

/-- The base profile has finite support. Its first mean is bounded,
and subsequent means raise the polynomial degree by at most one. -/
theorem mean_resolution_poly (s : ℕ) :
    PolyBound (meanTheory G X hb hu A s) X.freeCpx.toFiniteComplex (s-1) := by
  let C : ℝ := ∑ i∈range (G.e+1), G.baseTheory.value i X.freeCpx.toFiniteComplex
  have hC : 0 ≤ C := sum_nonneg (fun i hi => G.baseTheory.nonneg _ _)
  have hbase (i : ℕ) : G.baseTheory.value i X.freeCpx.toFiniteComplex ≤ C := by
    by_cases hi : i ≤ G.e
    · exact single_le_sum (fun j hj => G.baseTheory.nonneg _ _) (mem_range.mpr (by omega))
    · rw [G.base_resolution_vanish X i (by omega)]; exact hC
  cases s with
  | zero => exact ⟨C,hC,fun i => by change G.baseTheory.value i X.freeCpx.toFiniteComplex ≤ _; simpa using hbase i⟩
  | succ s =>
    induction s with
    | zero =>
      refine ⟨C,hC,fun i => ?_⟩
      change averageValue X A G.baseTheory i X.freeCpx.toFiniteComplex ≤ _
      have hh := averageValue_upper X hb one_pos hu A G.baseTheory i X.freeCpx.toFiniteComplex
      simp only [one_pow, one_mul] at hh
      apply hh.trans
      have he : ∑ j∈range (i+1), G.baseTheory.value ((i:ℤ)-j) X.freeCpx.toFiniteComplex =
          ∑ j∈range (i+1), G.baseTheory.value j X.freeCpx.toFiniteComplex := by
        rw [← Finset.sum_range_reflect]
        apply sum_congr rfl
        intro j hj
        congr 1
        have hj' := mem_range.mp hj; omega
      rw [he]
      rw [show (0+1-1:ℕ)=0 by omega, pow_zero, mul_one]
      by_cases hi : i ≤ G.e
      · exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun j hj _ => G.baseTheory.nonneg _ _)
      · have hsub : range (G.e+1) ⊆ range (i+1) := range_mono (by omega)
        rw [← sum_subset hsub (fun j hj hnj =>
          G.base_resolution_vanish X j (by simp [mem_range] at hnj; omega))]
    | succ s ih =>
      obtain ⟨D,hD,hb'⟩ := ih
      refine ⟨D,hD,fun i => ?_⟩
      let F := meanTheory G X hb hu A (s+1)
      change averageValue X A F i X.freeCpx.toFiniteComplex ≤ _
      have hh := averageValue_upper X hb one_pos hu A F i X.freeCpx.toFiniteComplex
      simp only [one_pow, one_mul] at hh
      apply hh.trans
      calc
        _ ≤ ∑ j∈range (i+1), D*((i+1:ℕ):ℝ)^s :=
          sum_le_sum (fun j hj => PolyBound.apply_int hD (by simpa using hb') i _ (by omega))
        _ = _ := by simp [pow_succ, mul_assoc, mul_left_comm, mul_comm]

theorem mean_head_poly (s : ℕ) (ns : List ℕ) :
    PolyBound (meanTheory G X hb hu A s)
      (finiteTensor X.freeCpx.toFiniteComplex (headProduct X (unitCpx R) ns)) (s-1) := by
  have h := mean_resolution_poly G X hb hu A s
  obtain ⟨C,hC,hb'⟩ := h
  have h0 : PolyBound (meanTheory G X hb hu A s)
      (finiteTensor X.freeCpx.toFiniteComplex (unitCpx R)) (s-1) :=
    ⟨C,hC,fun i => by rw [(meanTheory G X hb hu A s).tensorUnit_value]; exact hb' i⟩
  exact h0.headProduct X ns

end TruthMines.Core.RingTheory.LocalHomological.Codepth
