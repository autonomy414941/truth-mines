module

public import TruthMines.Core.RingTheory.LocalHomological.BettiMean
public import Mathlib.Data.Nat.Choose.Sum

@[expose] public noncomputable section

namespace TruthMines.Core.RingTheory.LocalHomological

open Finset

/-- A polynomial upper profile after removal of the exponential factor. -/
def PolynomialProfile (r : ℝ) (d : ℕ) (h : ℕ → ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, h n ≤ C * (((n+1 : ℕ) : ℝ)^d * r^n)

theorem PolynomialProfile.mono {r : ℝ} (hr : 0 ≤ r) {d e : ℕ}
    {h : ℕ → ℝ} (hle : d ≤ e) (hP : PolynomialProfile r d h) :
    PolynomialProfile r e h := by
  obtain ⟨C,hC,h⟩ := hP
  refine ⟨C,hC,fun n => (h n).trans ?_⟩
  gcongr
  exact_mod_cast (Nat.succ_le_succ (Nat.zero_le n))

/-- An inhomogeneous first-order estimate whose error is a degree-d
polynomial profile increases the degree by at most one. -/
theorem polynomialProfile_of_step {r : ℝ} (hr : 0 < r) {d : ℕ}
    {f g : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n) (hg : PolynomialProfile r d g)
    (hstep : ∀ n, f (n+1) ≤ r*f n + g (n+1)) :
    PolynomialProfile r (d+1) f := by
  obtain ⟨C,hC,hg⟩ := hg
  let u := fun n : ℕ => f n / r^n
  have hrec : ∀ n : ℕ, u (n+1) ≤ u n + C*((n+2 : ℕ) : ℝ)^d := by
    intro n
    dsimp [u]
    apply (div_le_iff₀ (pow_pos hr _)).mpr
    calc
      _ ≤ r*f n + C*(((n+2 : ℕ) : ℝ)^d * r^(n+1)) := by
        apply (hstep n).trans
        apply add_le_add le_rfl
        simpa only [show n+1+1=n+2 by omega] using hg (n+1)
      _ = _ := by
        rw [add_mul, pow_succ]
        field_simp [pow_ne_zero n hr.ne']
  have hsum : ∀ n : ℕ, u n ≤ f 0 + C*(n:ℝ)*(((n+1:ℕ):ℝ)^d) := by
    intro n
    induction n with
    | zero => simp [u]
    | succ n ih =>
      apply (hrec n).trans
      have hmono : (((n+1:ℕ):ℝ)^d) ≤ (((n+2:ℕ):ℝ)^d) := by
        gcongr
        omega
      have hN : 0 ≤ (n:ℝ) := Nat.cast_nonneg n
      have h := mul_le_mul_of_nonneg_left hmono (mul_nonneg hC hN)
      calc
        _ ≤ (f 0 + C*(n:ℝ)*(((n+1:ℕ):ℝ)^d)) + C*(((n+2:ℕ):ℝ)^d) :=
          add_le_add ih le_rfl
        _ ≤ (f 0 + C*(n:ℝ)*(((n+2:ℕ):ℝ)^d)) + C*(((n+2:ℕ):ℝ)^d) :=
          add_le_add (add_le_add le_rfl h) le_rfl
        _ = _ := by
          rw [show n+1+1=n+2 by omega]
          simp only [Nat.cast_succ]
          ring
  refine ⟨f 0+C,add_nonneg (hf 0) hC,fun n => ?_⟩
  have hn := hsum n
  have hpow : 1 ≤ (((n+1:ℕ):ℝ)^d) :=
    one_le_pow₀ (by exact_mod_cast (Nat.succ_le_succ (Nat.zero_le n)))
  have hN : (n:ℝ) ≤ ((n+1:ℕ):ℝ) := by exact_mod_cast (Nat.le_succ n)
  have hN' : 1 ≤ ((n+1:ℕ):ℝ) := by exact_mod_cast (Nat.succ_le_succ (Nat.zero_le n))
  have hf0 : 0 ≤ f 0 := hf 0
  have hl : f 0+C*(n:ℝ)*(((n+1:ℕ):ℝ)^d) ≤
      (f 0+C)*(((n+1:ℕ):ℝ)^(d+1)) := by
    rw [pow_succ]
    have ha := mul_le_mul_of_nonneg_left hpow hf0
    have hb := mul_le_mul_of_nonneg_left hN'
      (mul_nonneg hf0 (pow_nonneg (show 0 ≤ ((n+1:ℕ):ℝ) by positivity) d))
    have hc := mul_le_mul_of_nonneg_right hN
      (mul_nonneg hC (pow_nonneg (show 0 ≤ ((n+1:ℕ):ℝ) by positivity) d))
    nlinarith
  have ht := (div_le_iff₀ (pow_pos hr n)).mp (show f n / r^n ≤ _ from hn.trans hl)
  simpa only [mul_assoc] using ht

theorem polynomialProfile_of_homogeneous {r : ℝ} (hr : 0 ≤ r)
    {f : ℕ → ℝ} (hf : 0 ≤ f 0) (hstep : ∀ n, f (n+1) ≤ r*f n) :
    PolynomialProfile r 0 f := by
  refine ⟨f 0,hf,fun n => ?_⟩
  simp only [pow_zero, one_mul]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    calc
      f (n+1) ≤ r*f n := hstep n
      _ ≤ r * (f 0*r^n) := mul_le_mul_of_nonneg_left ih hr
      _ = _ := by ring

/-- The degree-zero error starts with a zero profile. Inductively annihilating
the error of degree a preserves vanishing for the next averaging stage.
This numerical lemma will be applied to actual Koszul homology lengths. -/
theorem finite_stage_vanishing {r : ℝ} (hr : 0 < r) (q : ℕ)
    (V : ℕ → Prop) (h : ℕ → ℕ → ℝ)
    (hnonneg : ∀ a n, 0 ≤ h a n) (hV0 : V 0)
    (hzero : ∀ n, h 0 n = 0)
    (hkill : ∀ a, V a → PolynomialProfile r q (h a) → V (a+1))
    (hrec : ∀ a, V a → V (a+1) →
      ∀ n, h (a+1) (n+1) ≤ r*h (a+1) n + h a (n+1)) :
    V (q+2) := by
  have hp0 : PolynomialProfile r q (h 0) := ⟨0,by norm_num,by simp [hzero]⟩
  have hV1 := hkill 0 hV0 hp0
  have h1 : PolynomialProfile r 0 (h 1) :=
    polynomialProfile_of_homogeneous hr.le (hnonneg _ _) (fun n => by
      simpa [hzero] using hrec 0 hV0 hV1 n)
  have hi : ∀ a : ℕ, a ≤ q+1 → V (a+1) ∧ PolynomialProfile r a (h (a+1)) := by
    intro a
    induction a with
    | zero => exact fun _ => ⟨hV1,h1⟩
    | succ a ih =>
      intro ha
      have hb : a ≤ q := by omega
      obtain ⟨hv,hp⟩ := ih (by omega)
      have hv' := hkill (a+1) hv (hp.mono hr.le hb)
      refine ⟨hv', ?_⟩
      exact polynomialProfile_of_step hr (hnonneg _) hp (hrec (a+1) hv hv')
  exact (hi (q+1) (by omega)).1

/-- The finite convolution upper and lower comparisons, after removal of
the exponential factor, imply a sharp elementary obstruction to keeping
the high-degree length zero for too many successive averages. -/
theorem binomial_obstruction (e p S T : ℕ) (hp : 0 < p)
    (u v : ℕ → ℕ → ℝ)
    (hu0 : ∀ i, u 0 i ≤ S) (hv0 : 1 ≤ v 0 0)
    (hvnonneg : ∀ a i, 0 ≤ v a i)
    (hu : ∀ a i, u (a+1) i ≤ ∑ j ∈ range (i+1), u a j)
    (hv : ∀ a i, v (a+1) i = ∑ j ∈ range (i+1), v a j)
    (c : ℕ → ℕ) (hc : ∑ j ∈ range (e+1), c j = T)
    (hlast : v p (e+1) ≤ ∑ j ∈ range (e+1), (c j : ℝ)*u p (e-j)) :
    p ≤ (e+1)*S*T := by
  have hupper : ∀ a i, u a i ≤ (S:ℝ)*((i+a).choose a : ℝ) := by
    intro a
    induction a with
    | zero => simpa using hu0
    | succ a ih =>
      intro i
      apply (hu a i).trans
      calc
        _ ≤ ∑ j ∈ range (i+1), (S:ℝ)*((j+a).choose a : ℝ) :=
          sum_le_sum fun j _ => ih j
        _ = _ := by
          rw [← mul_sum, ← Nat.cast_sum, Nat.sum_range_add_choose]
          congr 2
  have hlower : ∀ a i, ((i+a).choose a : ℝ) ≤ v (a+1) i := by
    intro a
    induction a with
    | zero =>
      intro i
      rw [show 0+1=1 by rfl, hv 0 i]
      simp only [add_zero, Nat.choose_zero_right, Nat.cast_one]
      exact hv0.trans (single_le_sum (fun j _ => hvnonneg 0 j) (mem_range.mpr (by omega)))
    | succ a ih =>
      intro i
      rw [hv (a+1)]
      calc
        _ = ∑ j ∈ range (i+1), ((j+a).choose a : ℝ) := by
          rw [← Nat.cast_sum, Nat.sum_range_add_choose]
          congr 2
        _ ≤ _ := sum_le_sum fun j _ => ih j
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  have hleft : (((e+(a+1)).choose (e+1) : ℕ) : ℝ) ≤ v (a+1) (e+1) := by
    rw [show e+(a+1)=e+1+a by omega, Nat.choose_symm_add]
    exact hlower a (e+1)
  have hright : v (a+1) (e+1) ≤ (S:ℝ)*(T:ℝ)*((e+(a+1)).choose e : ℝ) := by
    apply hlast.trans
    calc
      _ ≤ ∑ j ∈ range (e+1), (c j : ℝ)*((S:ℝ)*((e+(a+1)).choose e : ℝ)) := by
        apply sum_le_sum
        intro j _
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        apply (hupper _ _).trans
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        exact_mod_cast (calc
          (e-j+(a+1)).choose (a+1) ≤ (e+(a+1)).choose (a+1) :=
            Nat.choose_le_choose _ (by omega)
          _ = (e+(a+1)).choose e := by
            exact Nat.choose_symm_add.symm)
      _ = _ := by rw [← sum_mul, ← Nat.cast_sum, hc]; ring
  have hnat : (e+(a+1)).choose (e+1) ≤ S*T*(e+(a+1)).choose e := by
    exact_mod_cast (hleft.trans hright)
  have hid := Nat.choose_succ_right_eq (e+(a+1)) e
  have hchoose : 0 < (e+(a+1)).choose e := Nat.choose_pos (by omega)
  have hmul := Nat.mul_le_mul_right (e+1) hnat
  have hineq : (e+(a+1)).choose e*(a+1) ≤
      (e+(a+1)).choose e*((e+1)*S*T) := by
    calc
      _ = (e+(a+1)).choose (e+1)*(e+1) := by
        rw [hid]
        congr
        omega
      _ ≤ _ := by nlinarith
  exact Nat.le_of_mul_le_mul_left hineq hchoose

end TruthMines.Core.RingTheory.LocalHomological
