module

public import TruthMines.ThermalPressure.Convolution

/-!
# Factoring product Haar rotations one link at a time
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.ThermalPressure

open TruthMines.Core TruthMines.Core.MeasureTheory.GaugeTheory
open MeasureTheory WilsonTransfer SU2WilsonBessel WilsonWeakCoupling CompactHarmonic WilsonThermal
open scoped ENNReal InnerProductSpace ComplexConjugate

variable {L : ℕ} [NeZero L]

omit [NeZero L] in
section

/-- Retain the rotations on s, and act trivially elsewhere. -/
def mask (s : Finset (Edge L)) (U : Slice L) : Slice L :=
  fun e => if e ∈ s then U e else 1

theorem mask_continuous (s : Finset (Edge L)) : Continuous (mask s) := by
  refine continuous_pi fun i => ?_
  by_cases hi : i ∈ s
  · simp only [mask, ite_eq_left hi]
    exact continuous_apply _
  simp only [mask, ite_eq_right hi]
  exact continuous_const

theorem mask_insert {s : Finset (Edge L)} {e : Edge L} (he : e ∉ s) (U : Slice L) :
    mask (insert e s) U = Pi.mulSingle e (U e) * mask s U := by
  funext i
  by_cases hi : i = e
  · subst i
    simp [mask, he]
  simp [mask, hi]

theorem mask_change {s : Finset (Edge L)} {e : Edge L} (he : e ∉ s)
    (U : Slice L) (x : Spin) :
    mask s (U * Pi.mulSingle e x) = mask s U := by
  funext i
  by_cases hi : i ∈ s
  · have h : i ≠ e := by rintro rfl; contradiction
    simp [mask, hi, Pi.mulSingle_eq_of_ne h]
  simp [mask, hi]

/-- Density of a product of identical central convolutions. -/
def density (s : Finset (Edge L)) (q : LinkFn) (U : Slice L) : ℂ := ∏ i ∈ s, q (U i)

theorem density_continuous (s : Finset (Edge L)) (q : LinkFn) : Continuous (density s q) := by
  exact continuous_finsetProd _ fun e _ => q.continuous.comp (continuous_apply _)

theorem density_change {s : Finset (Edge L)} {e : Edge L} (he : e ∉ s)
    (q : LinkFn) (U : Slice L) (x : Spin) :
    density s q (U * Pi.mulSingle e x) = density s q U := by
  refine Finset.prod_congr rfl fun i hi => ?_
  have h : i ≠ e := by rintro rfl; contradiction
  simp [Pi.mulSingle_eq_of_ne h]

end

/-- Apply all the selected rotations under product Haar measure. -/
def sweep (s : Finset (Edge L)) (q : LinkFn) (v : All L) : All L :=
  ∫ U, density s q U • rightRegular (law L) (mask s U) v ∂law L

theorem sweep_int (s : Finset (Edge L)) (q : LinkFn) (v : All L) :
    Integrable (fun U => density s q U • rightRegular (law L) (mask s U) v) (law L) :=
  compact_int ((density_continuous s q).smul
    ((continuous_rightRegular (law L) v).comp (mask_continuous s)))

theorem sweep_insert {s : Finset (Edge L)} {e : Edge L} (he : e ∉ s)
    (q : LinkFn) (v : All L) :
    sweep (insert e s) q v = convolve e q (sweep s q v) := by
  let F : Slice L → All L := fun U => density (insert e s) q U •
    rightRegular (law L) (mask (insert e s) U) v
  have hf : Continuous F := (density_continuous _ q).smul
    ((continuous_rightRegular (law L) v).comp (mask_continuous _))
  have h : Continuous (Function.uncurry (fun x (U : Slice L) => F (U * Pi.mulSingle e x))) :=
    hf.comp (continuous_snd.mul ((continuous_single e).comp continuous_fst))
  have av : sweep (insert e s) q v =
      ∫ x, ∫ U, F (U * Pi.mulSingle e x) ∂law L ∂linkHaar := by
    simp only [integral_mul_right_eq_self F, integral_const, probReal_univ, one_smul]
    rfl
  rw [av, integral_integral_swap (compact_int h), sweep,
    ← (convolve e q).integral_comp_comm (sweep_int s q v)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
  dsimp only
  rw [convolve_apply, ← integral_mul_left_eq_self (fun x =>
    q x • turn e x (density s q U • rightRegular (law L) (mask s U) v)) (U e)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  have hd : density (insert e s) q (U * Pi.mulSingle e x) =
      q (U e * x) * density s q U := by
    rw [← density_change he q U x]
    unfold density
    rw [Finset.prod_insert he, Pi.mul_apply, Pi.mulSingle_eq_same]
  dsimp only [F]
  rw [hd, mask_insert he, mask_change he, Pi.mul_apply, Pi.mulSingle_eq_same,
    ← right_mul, map_smul, smul_smul]
  rfl

theorem right_one (v : All L) : rightRegular (law L) 1 v = v := by
  refine on_dense (f := rightRegular (law L) 1) (h := id)
    (rightRegular _ _).continuous continuous_id ?_ v
  intro F
  change sliceToLp (rightTranslate (1 : Slice L) F) = sliceToLp F
  congr 1
  ext U : 1
  exact congrArg F (mul_one U)

theorem sweep_empty (q : LinkFn) (v : All L) : sweep ∅ q v = v := by
  have ht (U : Slice L) : mask ∅ U = 1 := by ext i : 1; simp [mask]
  simp only [sweep, density, Finset.prod_empty, ht, right_one, one_smul,
    integral_const, probReal_univ]

end TruthMines.ThermalPressure
