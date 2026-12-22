module

public import TruthMines.Core.Complexity.ArithmeticCircuit.SignedDigitAddition.Transfer
import Mathlib.Tactic.Ring

/-!
# Exact applicability of the published two-stage algorithm

The least transfer magnitudes cover the extreme position sums.
Their sum fits the available redundancy except in exactly the cases
excluded in Parhami's theorem. This is not a restriction on other
addition algorithms or on other representations.
-/

@[expose] public section
set_option autoImplicit false
namespace TruthMines.Core.Complexity.DivisionFree.SignedDigitAddition

/-- Positive-integer ceiling, used only to select the static transfer
interval of a given digit representation. -/
def transferBound (s a : ℤ) : ℤ := (a+s-1)/s

private theorem transferBound_spec {s a : ℤ} (hs : 0<s) (ha : 0≤a) :
    let l := transferBound s a
    0≤l ∧ l≤a ∧ a≤s*l ∧ s*l≤a+s-1 := by
  let z := a+s-1
  let l := transferBound s a
  have hz : 0≤z := by dsimp [z]; omega
  have mod0 := Int.emod_nonneg z (by omega : s≠0)
  have modlt := Int.emod_lt_of_pos z hs
  have divmod := Int.emod_add_mul_ediv z s
  change z%s+s*l=z at divmod
  have zval : z=a+s-1 := rfl
  have hmin : a≤s*l := by omega
  have hmax : s*l≤z := by omega
  have h0 : 0≤l := Int.ediv_nonneg hz hs.le
  have hl : l≤a := by
    by_contra ne
    have e := mul_le_mul_of_nonneg_left (show a+1≤l by omega) hs.le
    have e' := mul_le_mul_of_nonneg_right (show (1:ℤ)≤s by omega) ha
    rw [mul_add,mul_one] at e
    rw [one_mul] at e'
    dsimp [z] at hmax
    omega
  exact ⟨h0,hl,hmin,hmax⟩

private theorem transferBound_le {s a k : ℤ} (hs : 0<s) (ha : 0≤a)
    (hk : a≤s*k) : transferBound s a≤k := by
  have h := (transferBound_spec hs ha).2.2.2
  by_contra ne
  have e := mul_le_mul_of_nonneg_left (show k+1≤transferBound s a by omega) hs.le
  rw [mul_add,mul_one] at e
  omega

private theorem necessary {r a b l u : ℤ} {t : ℤ→ℤ} (hr : 2≤r)
    (ha : 0≤a) (hb : 0≤b) (hab : r≤a+b) (h : TwoStage r a b l u t) :
    2<r ∧ 2≤redundancy r a b ∧ (a=1 ∨ b=1 → 3≤redundancy r a b) := by
  let s := r-1
  let rho := redundancy r a b
  have hs : 0<s := by dsimp [s]; omega
  have hrho : 1≤rho := by dsimp [rho,redundancy]; omega
  have together : a+b=s+rho := by dsimp [rho,redundancy,s]; omega
  obtain ⟨al,bu⟩ := twoStage_endpoints hr ha hb h
  change a≤s*l at al
  change b≤s*u at bu
  have width := twoStage_width hr ha hb hab h
  change l+u≤rho at width
  have ssum : a+b≤s*rho := calc
    a+b ≤ s*l+s*u := by omega
    _ = s*(l+u) := (mul_add ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left width hs.le
  have hs2 : 2≤s := by
    by_contra ne
    have e : s=1 := by omega
    rw [e,one_mul] at ssum
    omega
  have hrho2 : 2≤rho := by
    by_contra ne
    have e : rho=1 := by omega
    rw [e,mul_one] at ssum
    omega
  refine ⟨by dsimp [s] at hs2; omega,hrho2,?_⟩
  intro e
  change 3≤rho
  by_contra ne
  have eq : rho=2 := by omega
  have large {a0 b0 l0 u0 : ℤ} (e0 : a0=1) (e1 : a0+b0=s+rho)
      (h1 : a0≤s*l0) (h2 : b0≤s*u0) : 3≤l0+u0 := by
    have k : 1≤l0 := by
      by_contra n
      have n' := mul_nonpos_of_nonneg_of_nonpos hs.le (show l0≤0 by omega)
      omega
    have k' : 2≤u0 := by
      by_contra n
      have n' := mul_le_mul_of_nonneg_left (show u0≤1 by omega) hs.le
      rw [mul_one] at n'
      omega
    omega
  rcases e with e | e
  · have := large e together al bu
    omega
  · have := large e (by omega : b+a=s+rho) bu al
    omega

/-- On every applicable digit alphabet, a uniform rule uses the
two explicit least transfer magnitudes from the extreme sums. -/
theorem canonical_twoStage {r a b : ℤ} (hr : 2<r) (ha : 0≤a) (hb : 0≤b)
    (hρ : 2≤redundancy r a b) (hspecial : a=1 ∨ b=1 → 3≤redundancy r a b) :
    let l := transferBound (r-1) a
    let u := transferBound (r-1) b
    TwoStage r a b l u (localTransfer r a l u) := by
  let s := r-1
  let l := transferBound s a
  let u := transferBound s b
  let rho := redundancy r a b
  have hs : 0<s := by dsimp [s]; omega
  have hs2 : 2≤s := by dsimp [s]; omega
  have together : a+b=s+rho := by dsimp [rho,redundancy,s]; omega
  obtain ⟨hl0,hla,hal,hla'⟩ := transferBound_spec hs ha
  obtain ⟨hu0,hub,hbu,hub'⟩ := transferBound_spec hs hb
  change s*l≤a+s-1 at hla'
  change s*u≤b+s-1 at hub'
  refine localTransfer_valid (by omega) hl0 hla hu0 hub hal hbu ?_
  change l+u≤rho
  by_cases many : 3≤rho
  · by_contra ne
    have en : s*(rho+1)≤s*l+s*u := calc
      _ ≤ s*(l+u) := mul_le_mul_of_nonneg_left (show rho+1≤l+u by omega) hs.le
      _ = _ := mul_add ..
    have pos : 0<(rho-2)*(s-1) := mul_pos (show 0<rho-2 by omega) (show 0<s-1 by omega)
    have bound : s*l+s*u≤3*s+rho-2 := by omega
    have spread : (rho-2)*(s-1) = s*(rho+1) - (3*s+rho-2) := by ring
    rw [spread] at pos
    exact (not_lt_of_ge (en.trans bound)) (Int.sub_pos.mp pos)
  · have eq : rho=2 := by change 2≤rho at hρ; omega
    have nea : a≠1 := fun e => many (hspecial (Or.inl e))
    have neb : b≠1 := fun e => many (hspecial (Or.inr e))
    by_cases ea : a=0
    · have e1 : l≤0 := transferBound_le hs ha (by rw [ea,mul_zero])
      have e2 : u≤2 := transferBound_le hs hb (by rw [mul_two]; omega)
      omega
    · by_cases eb : b=0
      · have e1 : l≤2 := transferBound_le hs ha (by rw [mul_two]; omega)
        have e2 : u≤0 := transferBound_le hs hb (by rw [eb,mul_zero])
        omega
      · have e1 : l≤1 := transferBound_le hs ha (by rw [mul_one]; omega)
        have e2 : u≤1 := transferBound_le hs hb (by rw [mul_one]; omega)
        omega

/-- Parhami (1990), §III, Theorem 1, for both symmetric and asymmetric
generalized signed-digit representations. -/
theorem parhamiTwoStage : ParhamiTwoStage := by
  intro r a b hr ha hb hab
  constructor
  · rintro ⟨l,u,t,h⟩
    exact necessary hr ha hb hab h
  · rintro ⟨hr',hρ,hspecial⟩
    exact ⟨_,_,_,canonical_twoStage hr' ha hb hρ hspecial⟩

end TruthMines.Core.Complexity.DivisionFree.SignedDigitAddition
