module

public import TruthMines.Results.Martin.Harmonic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
/-! # Cylinder expansions and Bessel bounds for arbitrary events -/

@[expose] public noncomputable section

open scoped Classical ENNReal NNReal
open Set Filter Topology MeasureTheory
namespace TruthMines.Results.Martin


def coeff (B : Set X) (d : Freq) := ∫ x in B, chi d x ∂fair

theorem poly_pair (B : Set X) (D : Finset Freq) (a : Freq → ℝ) :
    (∫ x in B, poly D a x ∂fair) = ∑ d ∈ D, a d * coeff B d := by
  unfold poly coeff
  rw [integral_finsetSum (f:=fun d x => a d * chi d x) D (fun d _ => cint (continuous_const.mul (chi_cont d)))]
  simp_rw [integral_const_mul]

theorem bessel (D : Finset Freq) {B : Set X} (hb : MeasurableSet B) :
    ∑ d ∈ D, coeff B d ^ 2 ≤ fair.real B := by
  let f := poly D (coeff B)
  have hc : Continuous f := poly_cont _ _
  have he (x : X) : 2 * B.indicator f x ≤ f x ^ 2 + B.indicator (fun _ => (1:ℝ)) x := by
    by_cases h : x ∈ B
    · simp only [indicator_of_mem h]; nlinarith [sq_nonneg (f x - 1)]
    · simp [h,sq_nonneg]
  have hh := integral_mono (μ:=fair) (((cint hc).indicator hb).const_mul 2)
    ((cint (hc.pow 2)).add ((integrable_const _).indicator hb)) he
  change (∫ x, 2 * B.indicator f x ∂fair) ≤
    ∫ x, f x ^ 2 + B.indicator (fun _ => (1:ℝ)) x ∂fair at hh
  rw [integral_const_mul,integral_indicator hb,integral_add (f:=fun x => f x ^ 2)
    (cint (hc.pow 2)) ((integrable_const _).indicator hb),integral_indicator_const _ hb] at hh
  unfold f at hh
  rw [poly_pair,poly_norm] at hh
  simp only [smul_eq_mul,mul_one,← sq] at hh
  linarith

def coords (n : ℕ) : Freq := Finset.univ ×ˢ Finset.range n

theorem kernel (n : ℕ) (x y : X) :
    (∑ d ∈ (coords n).powerset, chi d y * chi d x) =
      if trunc n x = trunc n y then 2 ^ (coords n).card else 0 := by
  simp only [chi,← Finset.prod_mul_distrib]
  rw [← Finset.prod_one_add]
  split
  next h =>
    have he (c : Coord) (hc : c ∈ coords n) : valAt y c = valAt x c :=
      congrFun (congrFun h.symm c.1) ⟨c.2,by simpa [coords] using hc⟩
    have hh (c : Coord) (hc : c ∈ coords n) :
        1 + sign (valAt y c) * sign (valAt x c) = 2 := by
      rw [he c hc,← sign_add,CharTwo.add_self_eq_zero,sign_zero]; norm_num
    rw [Finset.prod_congr rfl hh,Finset.prod_const]
  next h =>
    obtain ⟨r,hr⟩ := Function.ne_iff.mp h
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hr
    change x r i ≠ y r i at hi
    apply Finset.prod_eq_zero (i:=(r,i.val)) (by simp [coords])
    simp only [valAt]
    rcases bit_cases (x r i) with h₁|h₁ <;> rcases bit_cases (y r i) with h₂|h₂ <;>
      simp [h₁,h₂] at hi ⊢

theorem cylinder_poly {n : ℕ} (s : Set (Block n)) :
    ∃ (D : Finset Freq) (a : Freq → ℝ), ∅ ∈ D ∧
      ∀ x, poly D a x = if trunc n x ∈ s then 1 else 0 := by
  let e (z : Block n) : X := fun r j => if h : j < n then z r ⟨j,h⟩ else 0
  have he (z : Block n) : trunc n (e z) = z := by ext; simp [e,trunc,cut]
  let M := (2:ℝ) ^ (coords n).card
  have hm : M ≠ 0 := by unfold M; positivity
  refine ⟨(coords n).powerset,fun d => (∑ z ∈ s.toFinset, chi d (e z)) / M,by simp,?_⟩
  intro x
  simp only [poly,div_mul_eq_mul_div,← Finset.sum_div,Finset.sum_mul]
  rw [Finset.sum_comm]
  simp_rw [kernel,he]
  simp [M,hm,ite_div]

end TruthMines.Results.Martin
