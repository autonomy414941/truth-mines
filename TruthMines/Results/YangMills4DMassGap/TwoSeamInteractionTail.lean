/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.YangMills4DMassGap.TwoSeamDecayBounds
import Mathlib.Tactic

/-! # The mixed two-seam term of a common interaction representation

Each interaction has a genuine nonempty finite site support, a diameter
and common strength bound. Not reaching both cuts means that at least
one of the two seam changes has no effect on this term. The pointwise
mixed bound follows by weighted site counting. It does not hold for
uncontrolled shape-dependent interactions. -/

@[expose] public noncomputable section
open Set Finset MeasureTheory Filter
open scoped BigOperators
namespace TruthMines.Results.YangMills4DMassGap.TwoSeam

variable {Site I Ω : Type*} [Fintype Site] [Fintype I] [DecidableEq Site]

def mixedInteraction (H : I→Bool→Bool→Ω→ℝ) (i : I) (x : Ω) : ℝ :=
  H i true true x-H i true false x-H i false true x+H i false false x

omit [Fintype I] in
theorem mixedInteraction_eq_zero (H : I→Bool→Bool→Ω→ℝ) (i : I) (x : Ω)
    (h : (H i true true x=H i true false x ∧ H i false true x=H i false false x) ∨
      (H i true true x=H i false true x ∧ H i true false x=H i false false x)) :
    mixedInteraction H i x=0 := by
  unfold mixedInteraction
  rcases h with ⟨h1,h2⟩|⟨h1,h2⟩ <;> linarith

omit [Fintype I] in
theorem mixedInteraction_abs_le (H : I→Bool→Bool→Ω→ℝ) (i : I) (x : Ω) (J : ℝ)
    (h : ∀ a b, |H i a b x|≤J) : |mixedInteraction H i x|≤4*J := by
  unfold mixedInteraction
  have h1 := abs_add_le (H i true true x-H i true false x-H i false true x) (H i false false x)
  have h2 := abs_sub (H i true true x-H i true false x) (H i false true x)
  have h3 := abs_sub (H i true true x) (H i true false x)
  linarith [h true true,h true false,h false true,h false false]

theorem site_counting_bound (support : I→Finset Site) (a : I→ℝ)
    (hne : ∀ i,(support i).Nonempty) (ha : ∀ i,0≤a i) (J : ℝ)
    (hSite : ∀ x:Site, (∑ i: I, if x∈support i then a i else 0)≤J) :
    (∑ i,a i)≤(Fintype.card Site:ℝ)*J := by
  calc
    _≤∑ i:I,∑ x:Site,if x∈support i then a i else 0:=by
      apply sum_le_sum
      intro i _
      obtain ⟨x,hx⟩:=hne i
      simpa only [ite_eq_left hx] using
        (Finset.single_le_sum (s:=univ) (f:=fun y:Site=>if y∈support i then a i else 0)
          (fun y hy=>by split <;> simp_all) (mem_univ x))
    _=∑ x:Site,∑ i:I,if x∈support i then a i else 0:=Finset.sum_comm
    _≤∑ _x:Site,J:=sum_le_sum fun x _=>hSite x
    _=_:=by simp

/-- Pointwise L-infinity bound of the actual mixed sum. The lower
diameter threshold d may be the true separation minus any explicitly
required collar. In particular it is not a statement of finite-volume
consistency without the common representation. -/
theorem commonInteraction_mixed_bound
    (support : I→Finset Site) (diam J : I→ℝ) (H : I→Bool→Bool→Ω→ℝ)
    {d kappa Jk : ℝ} (hk : 0≤kappa)
    (hne : ∀ i,(support i).Nonempty) (hJ : ∀ i,0≤J i)
    (hH : ∀ i a b x, |H i a b x|≤J i)
    (hLocal : ∀ i,diam i<d→∀ x,
      (H i true true x=H i true false x ∧ H i false true x=H i false false x) ∨
      (H i true true x=H i false true x ∧ H i true false x=H i false false x))
    (hSite : ∀ x:Site, (∑ i:I,if x∈support i then Real.exp (kappa*diam i)*J i else 0)≤Jk)
    (x : Ω) :
    |∑ i,mixedInteraction H i x|≤4*(Fintype.card Site:ℝ)*Jk*Real.exp (-kappa*d) := by
  let a := fun i=> Real.exp (kappa*diam i)*J i
  have hcount := site_counting_bound support a hne
    (fun i=>mul_nonneg (Real.exp_pos _).le (hJ i)) Jk hSite
  have hpoint (i:I) : |mixedInteraction H i x|≤4*Real.exp (-kappa*d)*a i := by
    by_cases h:diam i<d
    · rw [mixedInteraction_eq_zero H i x (hLocal i h x),abs_zero]
      exact mul_nonneg (by positivity) (mul_nonneg (Real.exp_pos _).le (hJ i))
    · have hD : d≤diam i := le_of_not_gt h
      have hExp : 1≤Real.exp (-kappa*d)*Real.exp (kappa*diam i) := by
        rw [←Real.exp_add]
        exact Real.one_le_exp_iff.mpr (by linarith [mul_le_mul_of_nonneg_left hD hk])
      have hmul:=mul_le_mul_of_nonneg_right hExp (hJ i)
      have hi := mixedInteraction_abs_le H i x (J i) (fun a b=>hH i a b x)
      dsimp [a]
      nlinarith only [hmul,hi]
  calc
    _≤∑ i:I,|mixedInteraction H i x|:=Finset.abs_sum_le_sum_abs _ _
    _≤∑ i:I,4*Real.exp (-kappa*d)*a i:=sum_le_sum fun i _=>hpoint i
    _=4*Real.exp (-kappa*d)*(∑ i:I,a i):=by rw [Finset.mul_sum]
    _≤4*Real.exp (-kappa*d)*((Fintype.card Site:ℝ)*Jk):=
      mul_le_mul_of_nonneg_left hcount (by positivity)
    _=_:=by ring

variable [MeasurableSpace Ω]

omit [MeasurableSpace Ω] in
/-- Identification of the mixed coefficient from a true common
interaction decomposition of all four terminal endpoint actions. -/
theorem mixedCoefficient_eq_sum (p : Ω→Coeff) (H : I→Bool→Bool→Ω→ℝ)
    (h00 : ∀ x, action 0 0 (p x)=∑ i,H i false false x)
    (h10 : ∀ x, action 1 0 (p x)=∑ i,H i true false x)
    (h01 : ∀ x, action 0 1 (p x)=∑ i,H i false true x)
    (h11 : ∀ x, action 1 1 (p x)=∑ i,H i true true x)
    (x:Ω) : (p x).2.2.2=∑ i,mixedInteraction H i x:=by
  unfold mixedInteraction
  simp_rw [Finset.sum_add_distrib,Finset.sum_sub_distrib]
  rw [←h00,←h10,←h01,←h11]
  unfold action;ring

theorem commonInteraction_expectation_bound
    (μ : Measure Ω) [IsFiniteMeasure μ] [NeZero μ] (p : Ω→Coeff)
    (hp : Measurable p) {M : ℝ} (hb : ∀ᵐ x ∂μ, ‖p x‖≤M)
    (support : I→Finset Site) (diam J : I→ℝ) (H : I→Bool→Bool→Ω→ℝ)
    {d kappa Jk : ℝ} (hk : 0≤kappa) (hJk : 0≤Jk)
    (hne : ∀ i,(support i).Nonempty) (hJ : ∀ i,0≤J i)
    (hH : ∀ i a b x, |H i a b x|≤J i)
    (hLocal : ∀ i,diam i<d→∀ x,
      (H i true true x=H i true false x ∧ H i false true x=H i false false x) ∨
      (H i true true x=H i false true x ∧ H i true false x=H i false false x))
    (hSite : ∀ x:Site, (∑ i:I,if x∈support i then Real.exp (kappa*diam i)*J i else 0)≤Jk)
    (h00 : ∀ x, action 0 0 (p x)=∑ i,H i false false x)
    (h10 : ∀ x, action 1 0 (p x)=∑ i,H i true false x)
    (h01 : ∀ x, action 0 1 (p x)=∑ i,H i false true x)
    (h11 : ∀ x, action 1 1 (p x)=∑ i,H i true true x) :
    (∫ uv,|expectation μ p uv.1 uv.2 (fun x=>(p x).2.2.2)| ∂squareMeasure)
      ≤4*(Fintype.card Site:ℝ)*Jk*Real.exp (-kappa*d) := by
  let C := 4*(Fintype.card Site:ℝ)*Jk*Real.exp (-kappa*d)
  have hC : 0≤C := by dsimp [C];positivity
  have hW : ∀ᵐ x ∂μ, |(p x).2.2.2|≤C := Eventually.of_forall fun x=>by
    rw [mixedCoefficient_eq_sum p H h00 h10 h01 h11 x]
    exact commonInteraction_mixed_bound support diam J H hk hne hJ hH hLocal hSite x
  have hInt : Integrable (fun uv:ℝ×ℝ=>|expectation μ p uv.1 uv.2 (fun x=>(p x).2.2.2)|) squareMeasure :=
    square_integrable_of_continuous _ (mixedExpectation_continuous μ p hp hb).abs
  calc
    _≤∫ _uv:ℝ×ℝ,C ∂squareMeasure:=
      integral_mono hInt (integrable_const C) (fun uv=>mixedExpectation_abs_le μ p hp hb hC hW uv.1 uv.2)
    _=_:=by simp [C]

end TruthMines.Results.YangMills4DMassGap.TwoSeam
end
