/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.SpectralRows

/-!
# Rate estimates for interior and boundary contributions
-/

noncomputable section

namespace TruthMines.Results.TripleProductBasic

open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.RankinSelberg
open MeasureTheory Finset
open Geometry
open scoped Classical ENNReal

variable {K : Type} [Field K] [NumberField K] (v : FinPlace K)

namespace Fourier

namespace Canonical

/-!
## A common estimate after eliminating the dependent parameters

The budget keeps a square root per column. The inverse from the
actual mass estimate will be inserted only after relabeling.
-/

section

variable {v} {P : Parameters} {R : ℝ}

public lemma budget_formula (hc : P.cone (rootQ v)) (hR : 0 < R)
    (x : Base) (n : ℤ) :
    P.budget v R x (orderAt x n) =
      ‖monomial P (label x) n‖ * ∏ i, R ^ (n + (label x).k i) := by
  have hs := root_pos v
  have he := congrArg norm (monomial_eq x (orderAt x n) hc
    (Complex.ofReal_ne_zero.mpr hs.ne'))
  rw [norm_mul,norm_mul,norm_zpow,norm_zpow,Complex.norm_of_nonneg hs.le,
    norm_prod,frequency,orderAt,sub_add_cancel,zpow_neg,zpow_natCast] at he
  simp only [norm_mul,norm_pow] at he
  have hj (i) : n - (size x.T : ℤ) + x.κ i + 2*x.T i = n + (label x).k i := by
    rw [label]
    ring
  rw [Parameters.budget_eq v P hR,orderAt,← he]
  simp_rw [hj]
  rw [mul_right_comm _ _ (rootQ v ^ size x.T),mul_assoc _ _ (rootQ v ^ size x.T),
    inv_mul_cancel₀ (pow_ne_zero _ hs.ne'),mul_one]

public lemma budget_same (hc : P.cone (rootQ v)) (hR : 0 < R) {x y : Base}
    (h : (label x).k = (label y).k) (n : ℤ) :
    P.budget v R x (orderAt x n) = P.budget v R y (orderAt y n) := by
  rw [budget_formula hc hR,budget_formula hc hR,monomial,monomial,h]

@[expose] public def auxiliary (r : Raw) : Base := ⟨r.1.l,r.1.k,0,0⟩

public lemma auxiliary_eq (r : Raw) (h : r.Usable) :
    (label r.point).k = (label (auxiliary r)).k := by
  funext i
  obtain ⟨ht,hκ,_⟩ := r.orders h i
  simp only [label,auxiliary,r.column_sum]
  omega

end

/-!
## The residue saving survives the largest joint-coordinate ball
-/

section

@[expose] public def reserve (x : Base) : ℤ := (x.mass / 320 + 1 : ℕ)

variable {r : Raw} {p n : ℤ}

public lemma emitted_saving (ha : r.anchor) (hm : 0 < r.point.mass) (hp : r.emits p) :
    (r.point.mass / 160 + 1 : ℕ) ≤ (size r.point.κ : ℤ) + size r.1.l + 2*p := by
  have ht := r.mass ha.1
  have hk := r.tensor_sum ha.1
  unfold Raw.emits at hp
  split at hp
  next he =>
    have hs := r.saving ha.1 he
    unfold Raw.cost at hs
    omega
  next =>
    have := hp.1
    omega

public lemma radius_saving (ha : r.anchor) (hm : 0 < r.point.mass)
    (hp : r.emits (orderAt r.point n)) :
    2 * (upperBound r.point - n) ≤
      heightIndex (label r.point) + size r.1.l - reserve r.point := by
  have hi := r.integral ha.1
  have hd := Raw.emits_dominant ha hp
  have ht := r.column_sum
  have hk := r.tensor_sum ha.1
  have hs := emitted_saving ha hm hp
  unfold orderAt at hs hd
  rw [height_formula hi,reserve]
  let E : ℤ := size r.point.κ + (size r.point.b : ℤ) + size r.1.l -
    (r.point.mass / 320 + 1 : ℕ)
  suffices upperBound r.point ≤ n + E/2 by unfold E at this; omega
  rw [upper_iff]
  unfold E
  constructor
  · omega
  · intro i
    have h₁ := hi i
    have h₂ := hd i
    have h₃ : r.point.b i ≤ size r.point.b :=
      single_le_sum (f := r.point.b) (fun _ _ => by omega) (mem_univ i)
    have h₄ : r.point.T i ≤ size r.point.T :=
      single_le_sum (f := r.point.T) (fun _ _ => by omega) (mem_univ i)
    omega

public lemma emission_coefficient (A : Weights) (hp : r.emits p) :
    coefficient v r.point * r.outputValue v A p =
    (rootQ v : ℂ) ^ (-(size r.1.l : ℤ)) * r.modulator A := by
  have hs := Complex.ofReal_ne_zero.mpr (root_pos v).ne'
  have ht : (rootQ v : ℂ) ^ (-(size r.point.T : ℤ)) * rootQ v ^ r.shift =
      (rootQ v : ℂ) ^ (-(size r.1.l : ℤ)) := by
    rw [← zpow_natCast,← zpow_add₀ hs,r.column_sum]
    congr 1
    omega
  rw [coefficient_eq,Raw.outputValue,ite_eq_left hp,Raw.amplitude,← ht]
  conv_rhs => rw [← mul_one (_ * r.modulator A),← volume_cancel v r]
  ring

end

/-!
## Uniform geometric margin and the budget at nonnegative degree
-/

section

open Filter Topology

@[expose] public def Rate (P : Parameters) (R t : ℝ) : Prop :=
  ‖P.X‖ * R ^ 3 ≤ t ^ 16 ∧ (∀ i, ‖P.Y i‖ * R ≤ t ^ 16) ∧
  ∀ i, ‖P.Z (rootQ v) i‖ * R ^ 2 ≤ t ^ 16

variable {v} {P : Parameters} {R t : ℝ}

public lemma rate_exists (hX : ‖P.X‖ * R ^ 3 < 1)
    (hY : ∀ i, ‖P.Y i‖ * R < 1) (hZ : ∀ i, ‖P.Z (rootQ v) i‖ * R ^ 2 < 1) :
    ∃ t, 0 < t ∧ t < 1 ∧ Rate v P R t := by
  have he (a : ℝ) (ha : a < 1) : ∀ᶠ t : ℝ in 𝓝[<] 1, a ≤ t ^ 16 := by
    have hc : Continuous (fun t : ℝ => t ^ 16) := continuous_id.pow 16
    exact ((hc.continuousWithinAt (s := Set.Iio 1) (x := 1)).eventually
      (le_mem_nhds (by simpa using ha : a < (1 : ℝ)^16)))
  have hy : ∀ᶠ t : ℝ in 𝓝[<] 1, ∀ i, ‖P.Y i‖ * R ≤ t ^ 16 :=
    eventually_all.mpr fun i => he _ (hY i)
  have hz : ∀ᶠ t : ℝ in 𝓝[<] 1, ∀ i, ‖P.Z (rootQ v) i‖ * R ^ 2 ≤ t ^ 16 :=
    eventually_all.mpr fun i => he _ (hZ i)
  have ht : ∀ᶠ t : ℝ in 𝓝[<] 1, 0 < t := (lt_mem_nhds zero_lt_one).filter_mono
    nhdsWithin_le_nhds
  have hj : ∀ᶠ t : ℝ in 𝓝[<] 1, t < 1 := self_mem_nhdsWithin
  exact (ht.and (hj.and ((he _ hX).and (hy.and hz)))).exists

public lemma budget_small (hR : 0 < R) (ht : 0 < t) (hr : Rate v P R t)
    (x : Base) {p : ℤ} (hp : 0 ≤ p) :
    P.budget v R x p * rootQ v ^ (-(size x.T : ℤ)) ≤ (t^16) ^ (p.toNat + x.mass) := by
  have hs := root_pos v
  have he : P.budget v R x p * rootQ v ^ (-(size x.T : ℤ)) =
      (‖P.X‖ * R^3) ^ p.toNat *
      ∏ i, ((‖P.Y i‖*R)^x.κ i * (‖P.Z (rootQ v) i‖*R^2)^x.T i) := by
    have he (i) : ‖P.Z (rootQ v) i‖ * rootQ v * R ^ 2 =
        ‖P.Z (rootQ v) i‖ * R ^ 2 * rootQ v := by ring
    simp only [Parameters.budget,he,mul_pow,prod_mul_distrib,prod_pow_eq_pow_sum,
      zpow_neg,zpow_natCast,size]
    conv_lhs => rw [← Int.toNat_of_nonneg hp,zpow_natCast,mul_pow]
    field_simp
  rw [he,pow_add,Base.mass,← prod_pow_eq_pow_sum]
  apply mul_le_mul (pow_le_pow_left₀ (by positivity) hr.1 _) _
    (prod_nonneg fun _ _ => by positivity) (by positivity)
  apply prod_le_prod₀ (fun _ _ => by positivity)
  intro i _
  rw [pow_add]
  exact mul_le_mul (pow_le_pow_left₀ (by positivity) (hr.2.1 i) _)
    (pow_le_pow_left₀ (by positivity) (hr.2.2 i) _) (by positivity) (by positivity)

end

/-!
## Changing the allocation at the first boundary

If the original auxiliary order is too large, use the frame whose
box is already filled. This keeps every exponent nonnegative.
-/

section

variable {v} {P : Parameters} {R t : ℝ} {s : Label} {n : ℤ} {r : Raw}

private lemma reallocate {x : Base} (hx : x ∈ members s) (hy : upperBound x ≤ n)
    (hr : r.Usable) (he : label r.point = s) :
    ∃ y : Base, (label y).k = s.k ∧ (size y.T : ℤ) ≤ n ∧ size y.T ≤ size r.1.l := by
  by_cases hl : (size r.1.l : ℤ) ≤ n
  · refine ⟨auxiliary r,?_,hl,le_rfl⟩
    rw [← auxiliary_eq r hr,he]
  · have ht := (upper_iff.mp hy).1
    exact ⟨x,by rw [(mem_members.mp hx).2],ht,by omega⟩

private lemma time_bound (ha : r.anchor) (hd : r.point.dominant (orderAt r.point n))
    {y : Base} (he : (label y).k = (label r.point).k) :
    r.1.length + (orderAt r.point n).natAbs ≤ 16 * ((orderAt y n).toNat + y.mass) := by
  have h₁ := r.anchor_bound ha
  have h₂ := r.mass ha.1
  have h₃ := charge_bound (r.integral ha.1) hd
  have h₄ : degreeAt r.point (orderAt r.point n) = degreeAt y (orderAt y n) := by
    rw [charge_order,charge_order,charge,charge,he]
  unfold degreeAt at h₃ h₄
  unfold Table.length
  omega

public lemma boundary_budget (hc : P.cone (rootQ v)) (hR : 0 < R)
    (ht : 0 < t) (ht' : t < 1) (hb : Rate v P R t)
    (hn : lower s ≤ n) (hw : ∃ x ∈ members s, upperBound x ≤ n)
    (ha : r.anchor) (he : label r.point = s) :
    P.budget v R r.point (orderAt r.point n) * rootQ v ^ (-(size r.1.l : ℤ)) ≤
      t ^ r.1.length * t ^ (orderAt r.point n).natAbs := by
  obtain ⟨x,hx,hy⟩ := hw
  obtain ⟨y,hk,hn',hl⟩ := reallocate hx hy ha.1 he
  have hd := (dominant_order (r.integral ha.1)).mpr (by rwa [he] : lower (label r.point) ≤ n)
  have hp : 0 ≤ orderAt y n := sub_nonneg.mpr hn'
  have hs := root_pos v
  have hq : 0 ≤ P.budget v R r.point (orderAt r.point n) := by
    unfold Parameters.budget
    exact mul_nonneg (zpow_nonneg (by positivity) _) (prod_nonneg (fun _ _ => by positivity))
  have hk' : (label y).k = (label r.point).k := by rwa [he]
  apply (mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ (rootQ_pos v).le
    (show -(size r.1.l : ℤ) ≤ -(size y.T : ℤ) by omega)) hq).trans
  rw [budget_same hc hR hk'.symm]
  apply (budget_small hR ht hb _ hp).trans
  rw [← pow_add,← pow_mul]
  exact pow_le_pow_of_le_one ht.le ht'.le (time_bound ha hd hk')

end

end Canonical

end Fourier

end TruthMines.Results.TripleProductBasic
