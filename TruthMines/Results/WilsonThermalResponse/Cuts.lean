module

public import TruthMines.Results.WilsonThermalResponse.Barrier
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

noncomputable section

namespace TruthMines.Results.WilsonThermalResponse

open TruthMines.Core.OperatorTheory.OsterwalderSchrader

open Finset
open Set (Icc)

namespace Cut

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def prob (u : ℝ) (s : Bool) (t : ℝ) : ℝ := if s then t + u else 1 - (t + u)

def mass (u : ι → ℝ) (s : ι → Bool) (t : ℝ) : ℝ := ∏ i, prob (u i) (s i) t

def mean (u : ι → ℝ) (F : (ι → Bool) → ℝ) (t : ℝ) : ℝ := ∑ s, mass u s t * F s

def jump (F : (ι → Bool) → ℝ) (i : ι) (s : ι → Bool) : ℝ :=
  F (Function.update s i true) - F (Function.update s i false)

def slope (u : ι → ℝ) (F : (ι → Bool) → ℝ) (t : ℝ) : ℝ :=
  mean u (fun s => ∑ i, jump F i s) t

theorem normalized (u : ι → ℝ) (t : ℝ) : ∑ s, mass u s t = 1 := by
  have h := Fintype.prod_sum (fun i s => prob (u i) s t)
  simp only [Fintype.sum_bool, prob, ite_true, Bool.false_eq_true, ite_false] at h
  have ht : ∀ i, t + u i + (1 - (t + u i)) = 1 := fun _ => by ring
  simpa only [ht, prod_const_one, mass, prob] using h.symm

omit [DecidableEq ι] in
theorem nonneg {u : ι → ℝ} {t : ℝ} (hu : ∀ i, t+u i ∈ Icc (0:ℝ) 1)
    (s : ι → Bool) : 0 ≤ mass u s t := by
  apply prod_nonneg
  intro i _
  unfold prob
  split
  · exact (hu i).1
  · exact sub_nonneg.mpr (hu i).2

private def flipAt (i : ι) (s : ι → Bool) : ι → Bool :=
  Function.update s i (!(s i))

omit [Fintype ι] in
private theorem inv (i : ι) : Function.Involutive (flipAt i) := by
  intro s
  simp [flipAt]

private def d (u : ι → ℝ) (t : ℝ) (i : ι) (s : ι → Bool) : ℝ :=
  (∏ j ∈ univ.erase i, prob (u j) (s j) t) * (if s i then 1 else -1)

private theorem combine (u : ι → ℝ) (F : (ι → Bool) → ℝ) (t : ℝ) (i : ι) :
    ∑ s, d u t i s * F s = ∑ s, mass u s t * jump F i s := by
  let a := fun s => d u t i s * F s
  let b := fun s => mass u s t * jump F i s
  have hstep : ∀ s, a s + a (flipAt i s) = b s + b (flipAt i s) := by
    intro s
    have he : (∏ j ∈ univ.erase i, prob (u j) (flipAt i s j) t) =
        ∏ j ∈ univ.erase i, prob (u j) (s j) t := by
      apply prod_congr rfl
      intro j hj
      rw [flipAt, Function.update_of_ne (mem_erase.mp hj).1]
    dsimp [a, b, d, mass]
    rw [← prod_erase_mul univ (fun j => prob (u j) (s j) t) (mem_univ i),
      ← prod_erase_mul univ (fun j => prob (u j) (flipAt i s j) t) (mem_univ i), he]
    cases hs : s i
    · have hu : Function.update s i false = s := by rw [← hs, Function.update_eq_self]
      simp [flipAt, hs, jump, prob, hu]
      ring
    · have hu : Function.update s i true = s := by rw [← hs, Function.update_eq_self]
      simp [flipAt, hs, jump, prob, hu]
      ring
  have h := sum_congr (s₁ := univ) rfl (fun s _ => hstep s)
  rw [sum_add_distrib, sum_add_distrib] at h
  have ha : ∑ s, a (flipAt i s) = ∑ s, a s := Equiv.sum_comp (inv i).toPerm a
  have hb : ∑ s, b (flipAt i s) = ∑ s, b s := Equiv.sum_comp (inv i).toPerm b
  change ∑ s, a s = ∑ s, b s
  linarith only [h, ha, hb]

theorem derivative (u : ι → ℝ) (F : (ι → Bool) → ℝ) (t : ℝ) :
    HasDerivAt (mean u F) (slope u F t) t := by
  have hh (s : ι → Bool) (i : ι) :
      HasDerivAt (prob (u i) (s i)) (if s i then 1 else -1) t := by
    cases hs : s i
    · exact ((hasDerivAt_id' t).add_const (u i)).const_sub 1
    · exact (hasDerivAt_id' t).add_const (u i)
  have hd (s : ι → Bool) : HasDerivAt (mass u s) (∑ i, d u t i s) t := by
    unfold mass
    simpa only [smul_eq_mul, d] using
      HasDerivAt.fun_finsetProd (fun i (_ : i ∈ univ) => hh s i)
  have ha := HasDerivAt.fun_sum (fun s (_ : s ∈ univ) => (hd s).mul_const (F s))
  have he : ∑ s, (∑ i, d u t i s) * F s = slope u F t := by
    simp only [slope, mean, sum_mul, mul_sum]
    rw [sum_comm, sum_comm (f := fun s i => mass u s t * jump F i s)]
    exact sum_congr rfl fun i _ => combine u F t i
  rw [he] at ha
  exact ha


theorem averaged_bounds {u : ι → ℝ} {F : (ι → Bool) → ℝ} {t a b : ℝ}
    (hu : ∀ i, t + u i ∈ Icc (0:ℝ) 1) (hF : ∀ s, F s ∈ Icc a b) :
    mean u F t ∈ Icc a b := by
  constructor
  · calc
      a = ∑ s, mass u s t * a := by rw [← sum_mul, normalized, one_mul]
      _ ≤ _ := sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hF s).1 (nonneg hu s)
  · calc
      mean u F t ≤ ∑ s, mass u s t * b :=
        sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hF s).2 (nonneg hu s)
      _ = b := by rw [← sum_mul, normalized, one_mul]

/-- Each incident edge of the subset cube pays the stated one-link cost. -/
theorem incident {u : ι → ℝ} {F L : (ι → Bool) → ℝ} {t c : ℝ}
    (hu : ∀ i, t + u i ∈ Icc (0:ℝ) 1)
    (hF : ∀ s, c * L s ≤ ∑ i, jump F i s) :
    c * mean u L t ≤ slope u F t := by
  unfold mean slope
  rw [mul_sum]
  apply sum_le_sum
  intro s _
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hF s) (nonneg hu s)

theorem continuous_mean (u : ι → ℝ) (F : (ι → Bool) → ℝ) :
    Continuous (mean u F) :=
  continuous_iff_continuousAt.mpr fun t => (derivative u F t).continuousAt

theorem integral_bound {u : ι → ℝ} {F L : (ι → Bool) → ℝ} {q c ε : ℝ} (he : 0 ≤ ε)
    (hu : ∀ t ∈ Icc (0:ℝ) ε, ∀ i, t + u i ∈ Icc (0:ℝ) 1)
    (hF : ∀ s, F s ∈ Icc (q^2) 1)
    (hL : ∀ s, c * L s ≤ ∑ i, jump F i s) :
    c * (∫ t in (0:ℝ)..ε, mean u L t) ≤ 1 - q^2 := by
  have hi := (continuous_mean u (fun s => ∑ i, jump F i s)).intervalIntegrable
    (μ := MeasureTheory.volume) (0:ℝ) ε
  have hm := (continuous_const.mul (continuous_mean u L) :
    Continuous (fun t => c * mean u L t)).intervalIntegrable (μ := MeasureTheory.volume) 0 ε
  rw [← intervalIntegral.integral_const_mul]
  calc
    _ ≤ ∫ t in (0:ℝ)..ε, slope u F t :=
      intervalIntegral.integral_mono_on he hm hi fun t ht => incident (hu t ht) hL
    _ = mean u F ε - mean u F 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => derivative u F t) hi
    _ ≤ _ := sub_le_sub (averaged_bounds (hu ε ⟨he, le_rfl⟩) hF).2
        (averaged_bounds (hu 0 ⟨le_rfl, he⟩) hF).1

end Cut

end TruthMines.Results.WilsonThermalResponse
