module

public import TruthMines.Core.RingTheory.LocalHomological.LengthTheory
public import TruthMines.Core.RingTheory.LocalHomological.ResolutionComplex

@[expose] public noncomputable section

namespace TruthMines.Core.RingTheory.LocalHomological

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.CategoryTheory.MonoidalCategory
open HomologicalComplex ComplexShape IsLocalRing Finset
open ComplexTensor HomologyBasics

universe u
variable {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace LengthTheory

/-- Tensoring the minimal-cover cone sequence with any fixed complex
gives the two adjacent degree inequalities relating its syzygy
resolutions. The middle resolution is replaced through a proved actual
homotopy equivalence, so there is no projectivity hypothesis on W. -/
theorem coverBounds (F : LengthTheory R) (X : FiniteMod R) (W : FiniteComplex R) (i : ℤ) :
    F.value i (finiteTensor X.freeCpx.toFiniteComplex W) ≤
      (X.rank 0 : ℝ)*F.value i W+F.value (i-1) (finiteTensor X.next.freeCpx.toFiniteComplex W) ∧
    F.value (i-1) (finiteTensor X.next.freeCpx.toFiniteComplex W) ≤
      F.value i (finiteTensor X.freeCpx.toFiniteComplex W)+(X.rank 0 : ℝ)*F.value (i-1) W := by
  let A := FiniteComplex.single X.free
  let B := X.coverCone
  let C := X.next.freeCpx.toFiniteComplex.shift 1
  let S := (FiniteComplex.coneSequence X.coverConeMap).map (rightFunctor W.obj)
  have h := F.triangle i (finiteTensor A W) (finiteTensor B W) (finiteTensor C W)
    S.f S.g S.zero (splitRight W.obj _ (FiniteComplex.coneSequence_split X.coverConeMap))
  have hc := F.quasiIso i (finiteTensor B W) (finiteTensor X.freeCpx.toFiniteComplex W)
    (tensorHomotopyEquiv X.coverConeEquiv W.obj).hom
  have hA (j : ℤ) : F.value j (finiteTensor A W) = (X.rank 0 : ℝ)*F.value j W := by
    have he := freeSingleTensorIso W (X.rank 0)
    rw [F.iso j (finiteTensor A W) (FiniteComplex.sum (fun _ : Fin (X.rank 0) => W)) he,
      F.sum]
    simp
  have hC : F.value i (finiteTensor C W)=F.value (i-1) (finiteTensor X.next.freeCpx.toFiniteComplex W) := by
    rw [F.iso i (finiteTensor C W) ((finiteTensor X.next.freeCpx.toFiniteComplex W).shift 1)
      (CochainComplex.mapBifunctorShift₁Iso _ _ (curriedTensor (ModuleCat R)) 1), F.shift]
    rfl
  rw [hc,hA,hC,hA] at h
  exact ⟨h.1,h.2.2⟩

end LengthTheory

variable (X : FiniteMod R) {r : ℝ}
variable (hb : ∀ n, 0 < (X.rank n : ℝ)) (hr : 0 < r)
variable (hu : SubexpUpper (normalized (fun n => (X.rank n : ℝ)) r))

abbrev bettiSeq : ℕ → ℝ := fun n => X.rank n

abbrev syzygyComplex (n : ℕ) : FiniteComplex R := (X.syzygy n).freeCpx.toFiniteComplex

variable (A : RateMean (envelope (bettiSeq X) r) r)

/-- The profile averaged at one stage, with the actual syzygy
resolution tensored into its argument. -/
def averagingProfile (F : LengthTheory R) (i : ℤ) (W : FiniteComplex R) : ℕ → ℝ :=
  fun n => F.value i (finiteTensor (syzygyComplex X n) W)

include hb hr hu A in
theorem averagingProfile_controlled (F : LengthTheory R) (i : ℤ) (W : FiniteComplex R) :
    Controlled (envelope (bettiSeq X) r) (averagingProfile X F i W) := by
  by_cases hi : i<0
  · have he : averagingProfile X F i W = 0 := by
      funext n
      exact F.negative _ _ hi
    rw [he]
    exact Controlled.zero
  · let m := i.toNat
    have hm : (m:ℤ)=i := by dsimp [m]; omega
    refine controlled_of_convolution hb hr hu A (f := averagingProfile X F i W)
      (fun n => F.nonneg _ _) (range (m+1)) (fun j => F.value (i-j) W) ?_
    intro n
    have h := F.tensorBound (X.syzygy n).freeCpx W m
    rw [hm] at h
    simp_rw [X.freeCpx_rank_syzygy, mul_comm (show ℝ from (X.rank (_+_):ℝ))] at h
    exact h

/-- The positive mean normalized on the actual Betti numbers. -/
def averageValue (F : LengthTheory R) (i : ℤ) (W : FiniteComplex R) : ℝ :=
  bettiMean A (averagingProfile X F i W)

include hb hr hu in
theorem averageValue_nonneg (F : LengthTheory R) (i : ℤ) (W : FiniteComplex R) :
    0≤averageValue X A F i W :=
  bettiMean_nonneg A (averagingProfile_controlled X hb hr hu A F i W) (fun n => F.nonneg _ _)

include hb hr hu in
theorem averageValue_upper (F : LengthTheory R) (i : ℕ) (W : FiniteComplex R) :
    averageValue X A F i W ≤ ∑ j ∈ range (i+1), r^j * F.value ((i:ℤ)-j) W := by
  have h := bettiMean_finset hb hr hu A (range (i+1)) (fun j => F.value ((i:ℤ)-j) W)
  have hl : ∀ n, averagingProfile X F i W n ≤
      ∑ j ∈ range (i+1), F.value ((i:ℤ)-j) W*bettiSeq X (n+j) := by
    intro n
    have hn := F.tensorBound (X.syzygy n).freeCpx W i
    simp_rw [X.freeCpx_rank_syzygy, mul_comm (show ℝ from (X.rank (_+_):ℝ))] at hn
    exact hn
  calc
    _ ≤ bettiMean A (fun n => ∑ j ∈ range (i+1), F.value ((i:ℤ)-j) W*bettiSeq X (n+j)) :=
      bettiMean_mono A (averagingProfile_controlled X hb hr hu A F i W) h.1 hl
    _ = _ := by rw [h.2]; exact sum_congr rfl (fun j _ => mul_comm _ _)

/-- A mean of a finite sum of controlled profiles is the corresponding
finite sum of the means. -/
theorem bettiMean_sum_general {I : Type} (s : Finset I)
    (f : I → ℕ → ℝ) (hf : ∀ j∈s, Controlled (envelope (bettiSeq X) r) (f j)) :
    Controlled (envelope (bettiSeq X) r) (fun n => ∑ j∈s, f j n) ∧
      bettiMean A (fun n => ∑ j∈s, f j n) = ∑ j∈s, bettiMean A (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have hz : (fun n : ℕ => ∑ j∈(∅ : Finset I), f j n)=0 := by funext n; simp
    rw [hz,bettiMean_zero]
    simp [Controlled.zero]
  | @insert j s hj ih =>
    have h₁ := hf j (mem_insert_self _ _)
    have h₂ := ih (fun k hk => hf k (mem_insert_of_mem hk))
    have he : (fun n => ∑ k∈insert j s, f k n) = f j+(fun n => ∑ k∈s, f k n) := by
      funext n
      simp [sum_insert hj]
    rw [he,sum_insert hj,bettiMean_add A h₁ h₂.1,h₂.2]
    exact ⟨h₁.add h₂.1,rfl⟩

/-- Averaging preserves the whole length-theory interface, because each
profile is controlled independently by the finite term filtration. -/
def averagedTheory (F : LengthTheory R) : LengthTheory R where
  value := averageValue X A F
  nonneg := averageValue_nonneg X hb hr hu A F
  negative i W hi := by
    unfold averageValue
    rw [show averagingProfile X F i W = 0 by funext n; exact F.negative _ _ hi,
      bettiMean_zero]
  iso i K L e := by
    unfold averageValue
    congr 1
    funext n
    exact F.iso i _ _ ((leftFunctor (syzygyComplex X n).obj).mapIso e)
  shift i K j := by
    unfold averageValue
    congr 1
    funext n
    rw [averagingProfile,averagingProfile,
      F.iso i _ ((finiteTensor (syzygyComplex X n) K).shift j)
        (CochainComplex.mapBifunctorShift₂Iso _ _ (curriedTensor (ModuleCat R)) (j:ℤ)), F.shift]
  sum i K := by
    unfold averageValue
    have he : averagingProfile X F i (FiniteComplex.sum K) =
        fun n => ∑ j, averagingProfile X F i (K j) n := by
      funext n
      rw [averagingProfile, F.iso i _ (FiniteComplex.sum (fun j => finiteTensor (syzygyComplex X n) (K j)))
        (sumRightIso _ K), F.sum]
      rfl
    rw [he]
    exact (bettiMean_sum_general X A univ _ (fun j _ => averagingProfile_controlled X hb hr hu A F i (K j))).2
  localIso i K L f hf := by
    unfold averageValue
    congr 1
    funext n
    exact F.localIso i _ _ (map (𝟙 (syzygyComplex X n).obj) f)
      (fun j hj => localIsoLeft _ f _ hf j hj)
  acyclic i K hK := by
    unfold averageValue
    rw [show averagingProfile X F i K = 0 by
      funext n
      exact F.acyclic i _ (fun j => tensor_acyclic (X.syzygy n).freeCpx K hK j), bettiMean_zero]
  triangle i K L M f g h s := by
    have hpoint : ∀ n, averagingProfile X F i L n ≤
        averagingProfile X F i K n+averagingProfile X F i M n ∧
      averagingProfile X F i K n ≤ averagingProfile X F (i+1) M n+averagingProfile X F i L n ∧
      averagingProfile X F i M n ≤ averagingProfile X F i L n+averagingProfile X F (i-1) K n := by
      intro n
      let P := syzygyComplex X n
      let S := (ShortComplex.mk f g h).map (leftFunctor P.obj)
      exact F.triangle i (finiteTensor P K) (finiteTensor P L) (finiteTensor P M)
        S.f S.g S.zero (splitLeft P.obj _ s)
    have hctrl j W := averagingProfile_controlled X hb hr hu A F j W
    unfold averageValue
    refine ⟨?_,?_,?_⟩
    · rw [← bettiMean_add A (hctrl i K) (hctrl i M)]
      exact bettiMean_mono A (hctrl i L) ((hctrl i K).add (hctrl i M)) (fun n => (hpoint n).1)
    · rw [← bettiMean_add A (hctrl (i+1) M) (hctrl i L)]
      exact bettiMean_mono A (hctrl i K) ((hctrl (i+1) M).add (hctrl i L)) (fun n => (hpoint n).2.1)
    · rw [← bettiMean_add A (hctrl i L) (hctrl (i-1) K)]
      exact bettiMean_mono A (hctrl i M) ((hctrl i L).add (hctrl (i-1) K)) (fun n => (hpoint n).2.2)
  splitAdd i K L M f g h s := by
    have he : averagingProfile X F i L =
        averagingProfile X F i K+averagingProfile X F i M := by
      funext n
      let P := syzygyComplex X n
      let S := (ShortComplex.mk f g h).map (leftFunctor P.obj)
      exact F.splitAdd i (finiteTensor P K) (finiteTensor P L) (finiteTensor P M)
        S.f S.g S.zero (s.map (leftFunctor P.obj))
    unfold averageValue
    rw [he,bettiMean_add A (averagingProfile_controlled X hb hr hu A F i K)
      (averagingProfile_controlled X hb hr hu A F i M)]

end TruthMines.Core.RingTheory.LocalHomological
