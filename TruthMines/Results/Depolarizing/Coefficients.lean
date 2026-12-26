module

public import TruthMines.Results.Depolarizing.Long
public import Mathlib.Tactic.FinCases

@[expose] public section

/-!
# Nonnegative coefficients for the two sums of squares

Three labels stand for the constant kernel, the indicator of two active
Pauli letters, and the contrast kernel on the three active letters. Degree
means the number of nonconstant labels. The degree-one inequalities are
one-sided, which is essential above the cloning threshold.
-/
noncomputable section

namespace TruthMines.Results.Depolarizing

open Set MeasureTheory
open scoped ComplexConjugate BigOperators

variable {ι : Type*} [Fintype ι] {m : ℕ} {s B : ℝ}

/-- The reciprocal Bloch multiplier lies just below the cloning endpoint. -/
structure Window (m : ℕ) (s B : ℝ) : Prop extends Scale m s where
  lower : 3/2 - s^2/100000000 ≤ B
  upper : B ≤ 3/2

def p (B : ℝ) := (B^2+2*B)/3 - 1
def q (B : ℝ) := 2*(B^2-B)/3
def gap (B : ℝ) := 4 - 4*p B - 2*q B

def baseCoeff (B : ℝ) : Fin 3 → ℝ := ![1, p B, q B]
def leftCoeff (B : ℝ) : Fin 3 → ℝ := ![1, -p B, q B - gap B]
def rightCoeff (B : ℝ) : Fin 3 → ℝ := ![1, -(p B + gap B), q B]

theorem Window.limits (h : Window m s B) :
    1/2 ≤ p B ∧ p B ≤ 3/4 ∧ 2/5 ≤ q B ∧ q B ≤ 1/2 ∧
    0 ≤ gap B ∧ gap B ≤ s^2/1000000 ∧ gap B ≤ 1/10 := by
  have hp := h.pos
  have hs := h.small
  have hl := h.lower
  have hu := h.upper
  have hb : 149/100 ≤ B := by nlinarith
  unfold gap p q
  have hb' : (3/2)^2 - (3/2:ℝ) * (3/2-B) * 2 ≤ B^2 := by nlinarith [sq_nonneg (3/2-B)]
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> nlinarith

/-- Linear perturbations in opposite imaginary directions leave the diagonal
of the local kernel fixed. -/
def atom (g : Fin 3 → ℝ) (s x : ℝ) (j : Fin 3) : ℂ :=
  if j = 0 then 1 else if j = 1 then g j - ((s*x:ℝ):ℂ) * Complex.I
  else g j + ((s*x:ℝ):ℂ) * Complex.I

def active (f : ι → Fin 3) : Finset ι := Finset.univ.filter (fun i => f i ≠ 0)

def ordinary (B : ℝ) (f : ι → Fin 3) := ∏ i, baseCoeff B (f i)

def moment (m : ℕ) (s : ℝ) (g : Fin 3 → ℝ) (f : ι → Fin 3) :=
  avg m (fun x => ∏ i, atom g s x (f i))

theorem atom_cont (g : Fin 3 → ℝ) (s : ℝ) (j : Fin 3) :
    Continuous (fun x => atom g s x j) := by
  unfold atom
  split_ifs <;> fun_prop

theorem ordinary_active (B : ℝ) (f : ι → Fin 3) :
    ordinary B f = ∏ i ∈ active f, baseCoeff B (f i) := by
  symm
  apply Finset.prod_filter_of_ne
  intro i _ hi h
  simp [h, baseCoeff] at hi

theorem moment_active (m : ℕ) (s : ℝ) (g : Fin 3 → ℝ) (f : ι → Fin 3) :
    moment m s g f = avg m (fun x => ∏ i ∈ active f, atom g s x (f i)) := by
  unfold moment
  congr 1
  funext x
  symm
  apply Finset.prod_filter_of_ne
  intro i _ hi h
  simp [h, atom] at hi

private theorem atom_fact {g : Fin 3 → ℝ} (hg : g 1 < 0 ∧ 0 < g 2)
    (s x : ℝ) (j : Fin 3) (hj : j ≠ 0) :
    atom g s x j = (g j:ℂ) * (1 + ((s / |g j| : ℝ):ℂ) * Complex.I * x) := by
  fin_cases j
  · contradiction
  · simp [atom, abs_of_neg hg.1]
    have h1 : (g 1:ℂ) ≠ 0 := by exact_mod_cast hg.1.ne
    field_simp
    ring
  · simp [atom, abs_of_pos hg.2]
    have h2 : (g 2:ℂ) ≠ 0 := by exact_mod_cast hg.2.ne'
    field_simp

omit [Fintype ι] in
private theorem abs_prod_real (x : ι → ℝ) (S : Finset ι) :
    |∏ i ∈ S, x i| = ∏ i ∈ S, |x i| := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih => rw [Finset.prod_insert hi, Finset.prod_insert hi, abs_mul, ih]

private theorem moment_bound (h : Window m s B) (hn : Fintype.card ι ≤ 2^m) {g : Fin 3 → ℝ}
    (hg : g = leftCoeff B ∨ g = rightCoeff B) {f : ι → Fin 3} (hf : 2 ≤ (active f).card) :
    |moment m s g f| ≤ ordinary B f := by
  obtain ⟨hp,hp',hq,hq',hd,hd',hd''⟩ := h.limits
  have hsign : g 1 < 0 ∧ 0 < g 2 := by
    rcases hg with rfl|rfl <;> simp [leftCoeff,rightCoeff] <;> constructor <;> linarith
  have hlocal (j : Fin 3) (hj : j ≠ 0) :
      1/4 ≤ |g j| ∧ |g j| ≤ 1 ∧ |g j| *(1-s^2/100000) ≤ baseCoeff B j := by
    fin_cases j
    · contradiction
    · erw [abs_of_neg hsign.1]
      rcases hg with rfl|rfl <;> simp [leftCoeff, rightCoeff, baseCoeff] <;>
        refine ⟨?_,?_,?_⟩ <;> nlinarith [mul_nonneg hd (sq_nonneg s),
          mul_nonneg (sub_nonneg.mpr hp) (sq_nonneg s)]
    · erw [abs_of_pos hsign.2]
      rcases hg with rfl|rfl <;> simp [leftCoeff, rightCoeff, baseCoeff] <;>
        refine ⟨?_,?_,?_⟩ <;> nlinarith [mul_nonneg (by linarith : 0 ≤ q B - gap B) (sq_nonneg s),
          mul_nonneg (by linarith : 0 ≤ q B) (sq_nonneg s)]
  let a := fun i => s / |g (f i)|
  have ha (i : ι) (hi : i ∈ active f) : s ≤ a i ∧ a i ≤ 4*s := by
    obtain ⟨hl,hu,-⟩ := hlocal (f i) (Finset.mem_filter.mp hi).2
    have hh : 0 < |g (f i)| := by linarith
    unfold a
    rw [le_div_iff₀ hh, div_le_iff₀ hh]
    constructor <;> nlinarith [h.pos]
  have hk : (active f).card ≤ 2^m := (Finset.card_le_univ _).trans hn
  have hh (x : ℝ) : (∏ i ∈ active f, atom g s x (f i)) =
      ((∏ i ∈ active f, g (f i) : ℝ):ℂ) * wave (active f) a x := by
    rw [Complex.ofReal_prod, wave, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i hi
    exact atom_fact hsign s x (f i) (Finset.mem_filter.mp hi).2
  rw [moment_active, funext hh, avg_real_mul, abs_mul, ordinary_active]
  apply le_trans (mul_le_mul_of_nonneg_left (avg_wave h.toScale ha hf hk) (abs_nonneg _))
  rw [abs_prod_real, ← Finset.prod_const, ← Finset.prod_mul_distrib]
  exact Finset.prod_le_prod₀ (fun i _ => mul_nonneg (abs_nonneg _)
      (by nlinarith [h.pos, h.small]))
    (fun i hi => (hlocal _ (Finset.mem_filter.mp hi).2).2.2)

open scoped Classical in
def directCoeff (m : ℕ) (s B : ℝ) (f : ι → Fin 3) : ℝ :=
  ordinary B f + moment m s (leftCoeff B) f - (if f = 0 then 2 else 0)

def reverseCoeff (m : ℕ) (s B : ℝ) (f : ι → Fin 3) : ℝ :=
  ordinary B f - moment m s (rightCoeff B) f

private theorem single (h : Scale m s) (g : Fin 3 → ℝ) (j : Fin 3) (hj : j ≠ 0) :
    avg m (fun x => atom g s x j) = g j := by
  have hh (x : ℝ) : (atom g s x j).re = g j := by
    unfold atom
    split_ifs <;> simp_all
  unfold avg
  simp only [hh, intervalIntegral.integral_mul_const]
  change mass m * g j / mass m = g j
  field_simp [ne_of_gt (mass_pos h)]

theorem coeff_nonneg (h : Window m s B) (hn : Fintype.card ι ≤ 2^m) (f : ι → Fin 3) :
    0 ≤ directCoeff m s B f ∧ 0 ≤ reverseCoeff m s B f := by
  classical
  unfold directCoeff reverseCoeff
  by_cases hf : f = 0
  · subst f
    simp [ordinary, baseCoeff, moment, atom, avg_one h.toScale]
    norm_num
  rw [ite_eq_right hf, sub_zero]
  have hne : (active f).Nonempty := by
    by_contra he
    apply hf
    funext i
    by_contra hi
    exact he ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  rcases eq_or_lt_of_le (show 1 ≤ (active f).card from Finset.card_pos.mpr hne) with he|hl
  · obtain ⟨i,hi⟩ := Finset.card_eq_one.mp he.symm
    have hij : f i ≠ 0 := (Finset.mem_filter.mp (show i ∈ active f by simp [hi])).2
    rw [ordinary_active, moment_active, moment_active,hi]
    simp only [Finset.prod_singleton, single h.toScale _ _ hij]
    obtain ⟨hp, -, hq, -, hd, -, hd'⟩ := h.limits
    generalize f i = j at hij ⊢
    fin_cases j <;> simp [baseCoeff,leftCoeff,rightCoeff] at hij ⊢ <;>
      linarith
  · have hl' : 2 ≤ (active f).card := hl
    have h1 := (abs_le.mp (moment_bound h hn (Or.inl rfl) hl')).1
    have h2 := (abs_le.mp (moment_bound h hn (Or.inr rfl) hl')).2
    constructor <;> linarith


end TruthMines.Results.Depolarizing
