module

public import Mathlib.Combinatorics.HalesJewett
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Topology.Sequences
public import Mathlib.Tactic
public import TruthMines.Results.RadoBoundedness.Defs

/-!
# Positive solutions from a finite obstruction allowing zero inputs

A finite obstruction for the nonzero coordinates of solutions to `a*x+b*y=c*z`
implies positive monochromatic solutions. The proof uses the forward shifts
in Golowich's colour-focusing argument (Corollary 2.3 of arXiv:1404.3384).
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.RadoBoundedness.PositiveTransfer

open Finset
open scoped Filter

private theorem bounded_progression (K : ℕ) (κ : Type) [Finite κ] :
    ∃ N : ℕ, ∀ f : ℕ → κ, ∃ a d : ℕ,
      0 < a ∧ 0 < d ∧ a + K*d ≤ N ∧ ∀ j ≤ K, f (a + j*d) = f a := by
  classical
  obtain ⟨ι, hι, line⟩ :=
    Combinatorics.Line.exists_mono_in_high_dimension (Fin (K+1)) κ
  let _ := hι
  refine ⟨1 + Fintype.card ι * K, fun f => ?_⟩
  obtain ⟨l, c, mono⟩ := line (fun w => f (1 + ∑ i, (w i).val))
  let wild := (Finset.univ : Finset ι).filter (fun i => l.idxFun i = none)
  let fixed : ι → ℕ := fun i => ((l.idxFun i).map Fin.val).getD 0
  let a := 1 + ∑ i, fixed i
  have positive : 0 < wild.card := by
    obtain ⟨i, hi⟩ := l.proper
    exact Finset.card_pos.mpr ⟨i, by simp [wild, hi]⟩
  have eval (j : Fin (K+1)) : 1 + (∑ i, ((l j) i).val) = a + j.val * wild.card := by
    have e (i : ι) : ((l j) i).val = fixed i + (if l.idxFun i = none then j.val else 0) := by
      cases h : l.idxFun i with
      | none => simp [fixed, h]
      | some x => simp [fixed, h]
    simp only [e, Finset.sum_add_distrib]
    rw [← Finset.sum_filter]
    simp [a, wild, Nat.mul_comm, Nat.add_assoc]
  refine ⟨a, wild.card, by dsimp [a]; omega, positive, ?_, ?_⟩
  · rw [← eval ⟨K, by omega⟩]
    have H : (∑ i, ((l ⟨K, by omega⟩) i).val) ≤ ∑ _i : ι, K :=
      Finset.sum_le_sum fun i _ => Nat.le_of_lt_succ ((l ⟨K, by omega⟩) i).isLt
    simpa using H
  · intro j hj
    have h1 := mono ⟨j, by omega⟩
    have h0 := mono ⟨0, by omega⟩
    change f (1 + ∑ i, ((l ⟨j, by omega⟩) i).val) = c at h1
    change f (1 + ∑ i, ((l ⟨0, by omega⟩) i).val) = c at h0
    rw [eval] at h1 h0
    simpa using h1.trans h0.symm

/-- A solution in the interval whose positive coordinates have one colour under `f`. -/
def AugmentedSolution (a b c R : ℕ) {r : ℕ} (f : ℕ → Fin r) : Prop :=
  ∃ x y z : ℕ, 0 < z ∧ x ≤ R ∧ y ≤ R ∧ z ≤ R ∧
    a*x + b*y = c*z ∧ (0 < x → f x = f z) ∧ (0 < y → f y = f z)

/-- A finite interval forces a solution whose positive coordinates have one colour. -/
def AugmentedWitness (a b c R r : ℕ) : Prop :=
  ∀ f : ℕ → Fin r, AugmentedSolution a b c R f

private def Avoids (a b c r : ℕ) (f : ℕ → Fin r) : Prop :=
  ∀ x y z : ℕ, 0 < x → 0 < y → 0 < z → a*x + b*y = c*z → f x = f z → f y = f z → False

private theorem dilate {a b c r : ℕ} {f : ℕ → Fin r} (h : Avoids a b c r f)
    {D : ℕ} (hD : 0 < D) : Avoids a b c r (fun n => f (D*n)) := by
  intro x y z hx hy hz heq hfx hfy
  apply h (D*x) (D*y) (D*z) (by positivity) (by positivity) (by positivity) _ hfx hfy
  simpa only [Nat.mul_add, Nat.mul_left_comm] using congrArg (D*·) heq

private theorem palette {a b c R r : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (k : ℕ) :
    ∃ T > 0, ∀ (f : ℕ → Fin r), Avoids a b c r f →
      (∀ D > 0, AugmentedSolution a b c R (fun n => f (D*n))) →
      ∀ S : Finset (Fin r), (∀ i, 0 < i → i ≤ T → f i ∈ S) → k ≤ S.card := by
  classical
  induction k with
  | zero => exact ⟨1, by decide, fun _ _ _ _ _ => Nat.zero_le _⟩
  | succ k ih =>
    obtain ⟨T, hT, ih⟩ := ih
    let M := max a b
    let F := R.factorial
    let K := T*M*F
    have hF : 0 < F := Nat.factorial_pos _
    have hM : 0 < M := lt_of_lt_of_le ha (le_max_left ..)
    have hK : 0 < K := by dsimp [K]; positivity
    obtain ⟨N, hN⟩ := bounded_progression K (Fin (R+1) → Fin r)
    refine ⟨R*N + c*F*N*T + 1, by omega, fun f avoid h S hS => ?_⟩
    let lifted (n : ℕ) (i : Fin (R+1)) := f (i.val*n)
    obtain ⟨A, d, hA, hd, htop, happ⟩ := hN lifted
    have hAN : A ≤ N := by omega
    have hdN : d ≤ N := by
      have := Nat.mul_le_mul_right d (show 1 ≤ K by omega)
      simpa using (show 1*d ≤ N by omega)
    let U := F*d
    have hU : 0 < U := Nat.mul_pos hF hd
    have hAcol : AugmentedSolution a b c R (fun i => f (i*A)) := by
      simpa only [Nat.mul_comm A] using h A hA
    obtain ⟨x,y,z,hz,hxR,hyR,hzR,heq,hx,hy⟩ := hAcol
    let red := f (z*A)
    have mem : red ∈ S := hS (z*A) (by positivity) (by
      have := Nat.mul_le_mul hzR hAN
      omega)
    have shift {i : ℕ} (hi : 0 < i) (hiR : i ≤ R) (hiC : f (i*A) = red)
        (l : ℕ) (hl : l ≤ T*M) : f (i*A + l*U) = red := by
      have hdiv := Nat.dvd_factorial hi hiR
      have hprod : F / i * i = F := Nat.div_mul_cancel hdiv
      have hbound : l*(F/i) ≤ K := Nat.mul_le_mul hl (Nat.div_le_self ..)
      have eqcol := congrFun (happ _ hbound) (⟨i, by omega⟩ : Fin (R+1))
      change f (i*(A + l*(F/i)*d)) = f (i*A) at eqcol
      have H : i*(A + l*(F/i)*d) = i*A + l*U := by
        calc
          _ = i*A + l*((F/i)*i)*d := by ring
          _ = i*A + l*U := by rw [hprod]; simp [U, Nat.mul_assoc]
      rwa [H, hiC] at eqcol
    have exclude (t : ℕ) (ht : 0 < t) (htT : t ≤ T) : f (c*U*t) ≠ red := by
      intro htcol
      by_cases hx0 : x = 0
      · subst x
        have hypos : 0 < y := by
          by_contra! H
          simp [show y = 0 by omega] at heq
          exact heq.elim hc.ne' hz.ne'
        apply avoid (c*U*t) (y*A) (z*A + (t*a)*U) (by positivity) (by positivity)
          (by positivity) _ _ _
        · have hh : b*y = c*z := by simpa using heq
          linear_combination A * hh
        · exact htcol.trans (shift hz hzR rfl _ (Nat.mul_le_mul htT (le_max_left ..))).symm
        · exact (hy hypos).trans (shift hz hzR rfl _ (Nat.mul_le_mul htT (le_max_left ..))).symm
      by_cases hy0 : y = 0
      · subst y
        apply avoid (x*A) (c*U*t) (z*A + (t*b)*U) (by positivity) (by positivity)
          (by positivity) _ _ _
        · have hh : a*x = c*z := by simpa using heq
          linear_combination A * hh
        · exact (hx (by omega)).trans (shift hz hzR rfl _ (Nat.mul_le_mul htT (le_max_right ..))).symm
        · exact htcol.trans (shift hz hzR rfl _ (Nat.mul_le_mul htT (le_max_right ..))).symm
      apply avoid (x*A) (y*A) (z*A) (by positivity) (by positivity) (by positivity) _
        (hx (by omega)) (hy (by omega))
      linear_combination A * heq
    have inherited (D : ℕ) (hD : 0 < D) :
        AugmentedSolution a b c R (fun n => f (c*U*(D*n))) := by
      simpa only [Nat.mul_assoc] using h (c*U*D) (by positivity)
    have lower := ih (fun t => f (c*U*t)) (dilate avoid (Nat.mul_pos hc hU))
      inherited (S.erase red) (by
      intro i hi hiT
      apply Finset.mem_erase.mpr
      refine ⟨exclude i hi hiT, hS _ (by positivity) ?_⟩
      have huN := Nat.mul_le_mul_left F hdN
      have hu := Nat.mul_le_mul (Nat.mul_le_mul_left c huN) hiT
      dsimp [U]
      simp only [Nat.mul_assoc] at hu ⊢
      omega)
    rw [Finset.card_erase_of_mem mem] at lower
    have := Finset.card_pos.mpr ⟨red, mem⟩
    omega

/-- If a particular colouring avoids all positive solutions, then for every finite
interval one of its dilations also avoids every augmented solution on the interval. -/
theorem exists_dilate_without_augmented {a b c r : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (f : ℕ → Fin r)
    (hf : ∀ x y z : ℕ, 0 < x → 0 < y → 0 < z → a*x + b*y = c*z →
      f x = f z → f y = f z → False) (R : ℕ) :
    ∃ D > 0, ¬ AugmentedSolution a b c R (fun n => f (D*n)) := by
  classical
  by_contra! h
  obtain ⟨T, _, bound⟩ := palette (R := R) (r := r) ha hb hc (r+1)
  have bad := bound f hf h Finset.univ (by simp)
  simp at bad

/-- The pointwise closure of the dilations of a positive-solution-free colouring
contains a colouring avoiding augmented solutions on every finite interval. -/
theorem exists_augmented_avoiding_limit {a b c r : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (f : ℕ → Fin r)
    (hf : ∀ x y z : ℕ, 0 < x → 0 < y → 0 < z → a*x + b*y = c*z →
      f x = f z → f y = f z → False) :
    ∃ g : ℕ → Fin r, (∀ R, ¬ AugmentedSolution a b c R g) ∧
      ∀ R : ℕ, ∃ D > 0, ∀ i ≤ R, f (D*i) = g i := by
  classical
  choose D hD safe using exists_dilate_without_augmented ha hb hc f hf
  let F (j i : ℕ) := f (D j * i)
  obtain ⟨g, φ, increasing, lim⟩ := CompactSpace.tendsto_subseq F
  have point (i : ℕ) : ∀ᶠ j in Filter.atTop, F (φ j) i = g i := by
    have h := tendsto_pi_nhds.mp lim i
    exact h.eventually (IsOpen.mem_nhds (isOpen_discrete ({g i} : Set (Fin r))) rfl)
  have agree (R : ℕ) : ∀ᶠ j in Filter.atTop, ∀ i ≤ R, F (φ j) i = g i := by
    induction R with
    | zero => simpa using point 0
    | succ R ih =>
      filter_upwards [ih, point (R+1)] with j hj hh i hi
      rcases Nat.lt_or_eq_of_le hi with h | rfl
      · exact hj i (by omega)
      · exact hh
  refine ⟨g, ?_, ?_⟩
  · intro R
    obtain ⟨j, hj, hle⟩ := ((agree R).and (Filter.eventually_ge_atTop R)).exists
    have large : R ≤ φ j := hle.trans (increasing.id_le j)
    rintro ⟨x,y,z,hz,hxR,hyR,hzR,eqn,hx,hy⟩
    apply safe (φ j)
    refine ⟨x,y,z,hz,hxR.trans large,hyR.trans large,hzR.trans large,eqn,?_,?_⟩
    · intro h
      exact (hj x hxR).trans ((hx h).trans (hj z hzR).symm)
    · intro h
      exact (hj y hyR).trans ((hy h).trans (hj z hzR).symm)
  · intro R
    obtain ⟨j, hj⟩ := (agree R).exists
    exact ⟨D (φ j), hD _, hj⟩

/-- A finite certificate allowing zero in either input forces a positive solution
in every colouring of the positive integers with the same number of colours. -/
theorem not_avoidsThree_of_augmented {a b c R r : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (h : AugmentedWitness a b c R r) :
    ¬ AvoidsThree a b (-(c : ℤ)) r := by
  rintro ⟨f, hf⟩
  have avoid : Avoids a b c r f := by
    intro x y z hx hy hz eqn hfx hfy
    apply hf x y z hx hy hz (hfx.trans hfy.symm) hfy
    have cast : (a : ℤ)*x + b*y = c*z := by exact_mod_cast eqn
    linarith
  obtain ⟨D, _, hd⟩ := exists_dilate_without_augmented ha hb hc f avoid R
  exact hd (h (fun n => f (D*n)))

/-- A finite augmented witness gives a lower bound for the least number of colours
whenever the equation admits a finite avoiding colouring. -/
theorem lt_minColours_of_augmented {a b c R r s : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (h : AugmentedWitness a b c R r)
    (hs : AvoidsColoring ![(a : ℤ), (b : ℤ), -(c : ℤ)] s) :
    r < minColours ![(a : ℤ), (b : ℤ), -(c : ℤ)] := by
  by_contra! hle
  have hm : AvoidsColoring ![(a : ℤ), (b : ℤ), -(c : ℤ)]
      (minColours ![(a : ℤ), (b : ℤ), -(c : ℤ)]) :=
    Nat.sInf_mem (s := {k | AvoidsColoring ![(a : ℤ), (b : ℤ), -(c : ℤ)] k}) ⟨s, hs⟩
  exact not_avoidsThree_of_augmented ha hb hc h
    (avoidsThree_mono hle ((avoidsColoring_iff_avoidsThree ..).mp hm))

end TruthMines.RadoBoundedness.PositiveTransfer
