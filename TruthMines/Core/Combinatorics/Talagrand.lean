module

public import TruthMines.Core.Combinatorics.LovaszLocalLemma
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Data.Finset.Max

/-!
# Talagrand's Convex-Distance Inequality and Upward `(s, c)`-Certificate Concentration

Self-contained finite-product proofs of Talagrand's convex-distance moment generating function
bound (Talagrand 1995, Theorem 4.1.1) and the Bruhn–Joos upward `(s, c)`-certificate concentration
inequality with exceptional outcomes (Bruhn–Joos 2018, Theorem 9; Hurley–de Joannis de Verclos–Kang,
`arXiv:2007.07874`, Theorem 2.2 / Appendix A):

* `talagrandF A ω`: dual quadratic convex-hull discrepancy of `ω` from `A ⊆ Π i : ι, Ω i`,
  formulated directly over finite convex weights on `A` (bypassing Hahn–Banach / Sion minimax).
* `talagrand_convex_distance_mgf`: for every nonempty `A ⊆ Π i : ι, Ω i`,
  `Finset.expect Finset.univ (fun ω => exp (talagrandF A ω / 4)) ≤ |Π i, Ω i| / |A|`.
* `HasUpwardCertificates X exc s c`: upward `(s, c)`-certificate condition outside an exceptional
  event `exc`.
* `unifProb_abs_sub_expect_ge_le_of_upwardCertificates`: two-sided concentration bound around
  `Finset.expect Finset.univ X` under `HasUpwardCertificates`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.Combinatorics.ProbabilisticCombinatorics

open Finset
open scoped Classical

section AnalyticHelpers

/-- Weighted two-point AM-GM `a^(1 - θ) * b^θ ≤ (1 - θ) * a + θ * b` for `a, b > 0` and
`θ ∈ [0, 1]`, proved directly from `Real.add_one_le_exp`. -/
private lemma weighted_geom_le_arith {a b θ : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    a ^ (1 - θ) * b ^ θ ≤ (1 - θ) * a + θ * b := by
  let L : ℝ := (1 - θ) * Real.log a + θ * Real.log b
  have hpow : a ^ (1 - θ) * b ^ θ = Real.exp L := by
    rw [Real.rpow_def_of_pos ha, Real.rpow_def_of_pos hb, ← Real.exp_add]
    unfold L
    ring_nf
  have h1 : 1 + (Real.log a - L) ≤ a * Real.exp (-L) := by
    calc
      1 + (Real.log a - L) = (Real.log a - L) + 1 := add_comm _ _
      _ ≤ Real.exp (Real.log a - L) := Real.add_one_le_exp _
      _ = Real.exp (Real.log a) * Real.exp (-L) := by rw [sub_eq_add_neg, Real.exp_add]
      _ = a * Real.exp (-L) := by rw [Real.exp_log ha]
  have h2 : 1 + (Real.log b - L) ≤ b * Real.exp (-L) := by
    calc
      1 + (Real.log b - L) = (Real.log b - L) + 1 := add_comm _ _
      _ ≤ Real.exp (Real.log b - L) := Real.add_one_le_exp _
      _ = Real.exp (Real.log b) * Real.exp (-L) := by rw [sub_eq_add_neg, Real.exp_add]
      _ = b * Real.exp (-L) := by rw [Real.exp_log hb]
  have hcomb : 1 ≤ ((1 - θ) * a + θ * b) * Real.exp (-L) := by
    have hsum : (1 - θ) * (1 + (Real.log a - L)) + θ * (1 + (Real.log b - L)) = 1 := by
      unfold L; ring
    have hm1 := mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hθ1)
    have hm2 := mul_le_mul_of_nonneg_left h2 hθ0
    linarith
  rw [hpow]
  calc
    Real.exp L = 1 * Real.exp L := (one_mul _).symm
    _ ≤ (((1 - θ) * a + θ * b) * Real.exp (-L)) * Real.exp L :=
        mul_le_mul_of_nonneg_right hcomb (le_of_lt (Real.exp_pos L))
    _ = ((1 - θ) * a + θ * b) * Real.exp (-L + L) := by rw [mul_assoc, ← Real.exp_add]
    _ = (1 - θ) * a + θ * b := by simp

/-- Finite positive Hölder inequality `∑ x, U(x)^(1 - θ) * V(x)^θ ≤ (∑ U)^(1 - θ) * (∑ V)^θ`
for `θ ∈ [0, 1]`. -/
private lemma finset_sum_rpow_mul_rpow_le {α : Type*} {s : Finset α} (hs : s.Nonempty)
    {U V : α → ℝ} (hU : ∀ x ∈ s, 0 < U x) (hV : ∀ x ∈ s, 0 < V x)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    ∑ x ∈ s, U x ^ (1 - θ) * V x ^ θ ≤ (∑ x ∈ s, U x) ^ (1 - θ) * (∑ x ∈ s, V x) ^ θ := by
  let SU : ℝ := ∑ x ∈ s, U x
  let SV : ℝ := ∑ x ∈ s, V x
  have hSU : 0 < SU := Finset.sum_pos hU hs
  have hSV : 0 < SV := Finset.sum_pos hV hs
  have hprod_pos : 0 < SU ^ (1 - θ) * SV ^ θ :=
    mul_pos (Real.rpow_pos_of_pos hSU _) (Real.rpow_pos_of_pos hSV _)
  rw [← div_le_one hprod_pos]
  have hterm : ∀ x ∈ s,
      (U x ^ (1 - θ) * V x ^ θ) / (SU ^ (1 - θ) * SV ^ θ) ≤
        (1 - θ) * (U x / SU) + θ * (V x / SV) := by
    intro x hx
    have hdiv : (U x ^ (1 - θ) * V x ^ θ) / (SU ^ (1 - θ) * SV ^ θ) =
        (U x / SU) ^ (1 - θ) * (V x / SV) ^ θ := by
      rw [Real.div_rpow (le_of_lt (hU x hx)) (le_of_lt hSU),
        Real.div_rpow (le_of_lt (hV x hx)) (le_of_lt hSV)]
      field_simp [ne_of_gt (Real.rpow_pos_of_pos hSU (1 - θ)),
        ne_of_gt (Real.rpow_pos_of_pos hSV θ)]
    rw [hdiv]
    exact weighted_geom_le_arith (div_pos (hU x hx) hSU) (div_pos (hV x hx) hSV) hθ0 hθ1
  calc
    (∑ x ∈ s, U x ^ (1 - θ) * V x ^ θ) / (SU ^ (1 - θ) * SV ^ θ)
        = ∑ x ∈ s, (U x ^ (1 - θ) * V x ^ θ) / (SU ^ (1 - θ) * SV ^ θ) := by
          simp_rw [div_eq_mul_inv, Finset.sum_mul]
    _ ≤ ∑ x ∈ s, ((1 - θ) * (U x / SU) + θ * (V x / SV)) :=
          Finset.sum_le_sum hterm
    _ = (1 - θ) * ((∑ x ∈ s, U x) / SU) + θ * ((∑ x ∈ s, V x) / SV) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
          simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
    _ = (1 - θ) * 1 + θ * 1 := by
          change (1 - θ) * (SU / SU) + θ * (SV / SV) = _
          rw [div_self (ne_of_gt hSU), div_self (ne_of_gt hSV)]
    _ = 1 := by ring

/-- Talagrand's one-variable inequality: for every `t ≥ 0`, `exp (2 * t - t ^ 2) ≤ 2 * exp t - 1`. -/
private lemma exp_two_mul_sub_sq_le (t : ℝ) (ht : 0 ≤ t) :
    Real.exp (2 * t - t ^ 2) ≤ 2 * Real.exp t - 1 := by
  let g : ℝ → ℝ := fun x => 2 * Real.exp x - 1 - Real.exp (2 * x - x ^ 2)
  have hderiv : ∀ x : ℝ,
      HasDerivAt g (2 * Real.exp x - Real.exp (2 * x - x ^ 2) * (2 - 2 * x)) x := by
    intro x
    have hd1 : HasDerivAt (fun y : ℝ => 2 * Real.exp y - 1) (2 * Real.exp x) x := by
      simpa using ((Real.hasDerivAt_exp x).const_mul 2).sub_const 1
    have hpoly : HasDerivAt (fun y : ℝ => 2 * y - y ^ 2) (2 - 2 * x) x := by
      have h1 : HasDerivAt (fun y : ℝ => 2 * y) 2 x := by
        simpa using (hasDerivAt_id x).const_mul 2
      have h2 : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
        have hmul : HasDerivAt (fun y : ℝ => y * y) (1 * x + x * 1) x :=
          (hasDerivAt_id x).mul (hasDerivAt_id x)
        convert hmul using 1 <;> [funext y; skip] <;> ring
      exact h1.sub h2
    exact hd1.sub hpoly.exp
  have hmono : MonotoneOn g (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact fun x _ => (hderiv x).differentiableAt.continuousAt.continuousWithinAt
    · exact fun x _ => (hderiv x).differentiableAt.differentiableWithinAt
    · intro x _
      rw [(hderiv x).deriv]
      have hfac : 2 * Real.exp x - Real.exp (2 * x - x ^ 2) * (2 - 2 * x) =
          2 * Real.exp x * (1 - (1 - x) * Real.exp (x - x ^ 2)) := by
        have hexp : Real.exp (2 * x - x ^ 2) = Real.exp x * Real.exp (x - x ^ 2) := by
          rw [← Real.exp_add]; ring_nf
        rw [hexp]; ring
      rw [hfac]
      have hexp_pos : 0 ≤ 2 * Real.exp x := by positivity
      have hbrack : 0 ≤ 1 - (1 - x) * Real.exp (x - x ^ 2) := by
        have h_le : 1 - x ≤ Real.exp (x ^ 2 - x) := by
          calc
            1 - x ≤ (x ^ 2 - x) + 1 := by nlinarith [sq_nonneg x]
            _ ≤ Real.exp (x ^ 2 - x) := Real.add_one_le_exp (x ^ 2 - x)
        have hmul := mul_le_mul_of_nonneg_right h_le (le_of_lt (Real.exp_pos (x - x ^ 2)))
        have hprod : Real.exp (x ^ 2 - x) * Real.exp (x - x ^ 2) = 1 := by
          rw [← Real.exp_add]
          have : (x ^ 2 - x) + (x - x ^ 2) = 0 := by ring
          rw [this, Real.exp_zero]
        linarith
      exact mul_nonneg hexp_pos hbrack
  have h0 : g 0 ≤ g t := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht
  have hg0 : g 0 = 0 := by unfold g; simp; norm_num
  unfold g at h0
  linarith

/-- Talagrand's inductive parameter choice (`Lemma 4.1.2` of Talagrand 1995):
for every `r ∈ (0, 1]`, there exists `θ ∈ [0, 1]` such that `exp ((1 - θ)² / 4) * r ^ (-θ) ≤ 2 - r`,
and moreover `exp (1 / 4) ≤ 2`. -/
private lemma exp_quarter_le_two : Real.exp (1 / 4) ≤ 2 := by
  have h1 : (3 : ℝ) / 4 ≤ Real.exp (-(1 : ℝ) / 4) := by
    linarith [Real.add_one_le_exp (-(1 : ℝ) / 4)]
  have hprod : Real.exp (1 / 4) * Real.exp (-(1 : ℝ) / 4) = 1 := by
    rw [← Real.exp_add]; norm_num
  have h2 : (3 : ℝ) / 4 * Real.exp (1 / 4) ≤ 1 := by
    nlinarith [Real.exp_pos (1 / 4)]
  linarith

private lemma exists_theta_talagrand_step {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ 1 ∧ Real.exp ((1 - θ) ^ 2 / 4) * r ^ (-θ) ≤ 2 - r := by
  by_cases hcase : r ≤ Real.exp (-(1 : ℝ) / 2)
  · refine ⟨0, le_rfl, zero_le_one, ?_⟩
    simp only [sub_zero, one_pow, neg_zero, Real.rpow_zero, mul_one]
    have hq : Real.exp (1 / 4) ≤ 4 / 3 := by
      have h1 : (3 : ℝ) / 4 ≤ Real.exp (-(1 : ℝ) / 4) := by
        linarith [Real.add_one_le_exp (-(1 : ℝ) / 4)]
      have hprod : Real.exp (1 / 4) * Real.exp (-(1 : ℝ) / 4) = 1 := by
        rw [← Real.exp_add]; norm_num
      nlinarith [Real.exp_pos (1 / 4)]
    have hh : Real.exp (-(1 : ℝ) / 2) ≤ 2 / 3 := by
      have h1 : (3 : ℝ) / 2 ≤ Real.exp (1 / 2) := by
        linarith [Real.add_one_le_exp ((1 : ℝ) / 2)]
      have hprod : Real.exp (-(1 : ℝ) / 2) * Real.exp (1 / 2) = 1 := by
        rw [← Real.exp_add]; norm_num
      nlinarith [Real.exp_pos (-(1 : ℝ) / 2)]
    linarith
  · have hgt : Real.exp (-(1 : ℝ) / 2) < r := lt_of_not_ge hcase
    have hlog_lo : -(1 : ℝ) / 2 ≤ Real.log r := by
      have := Real.log_le_log (Real.exp_pos _) (le_of_lt hgt)
      rwa [Real.log_exp] at this
    have hlog_hi : Real.log r ≤ 0 := Real.log_nonpos (le_of_lt hr0) hr1
    let θ : ℝ := 1 + 2 * Real.log r
    refine ⟨θ, by unfold θ; linarith, by unfold θ; linarith, ?_⟩
    let t : ℝ := -Real.log r
    have ht_nn : 0 ≤ t := by unfold t; linarith
    have hr_eq : r = Real.exp (-t) := by
      unfold t; simp [Real.exp_log hr0]
    have h_lhs : Real.exp ((1 - θ) ^ 2 / 4) * r ^ (-θ) = Real.exp (t - t ^ 2) := by
      rw [Real.rpow_def_of_pos hr0, ← Real.exp_add]
      congr 1
      unfold θ t
      ring
    rw [h_lhs, hr_eq]
    have hmain := exp_two_mul_sub_sq_le t ht_nn
    have hmul := mul_le_mul_of_nonneg_right hmain (le_of_lt (Real.exp_pos (-t)))
    have h1 : Real.exp (2 * t - t ^ 2) * Real.exp (-t) = Real.exp (t - t ^ 2) := by
      rw [← Real.exp_add]; congr 1; ring
    have h2 : (2 * Real.exp t - 1) * Real.exp (-t) = 2 - Real.exp (-t) := by
      have hp : Real.exp t * Real.exp (-t) = 1 := by
        rw [← Real.exp_add]; simp
      calc
        (2 * Real.exp t - 1) * Real.exp (-t) = 2 * (Real.exp t * Real.exp (-t)) - Real.exp (-t) := by ring
        _ = 2 - Real.exp (-t) := by rw [hp]; ring
    linarith

end AnalyticHelpers

section ConvexDiscrepancy

/-- `IsConvexWeight A w` asserts that `w` is a probability distribution supported on `A`. -/
def IsConvexWeight {α : Type*} (A : Finset α) (w : α → ℝ) : Prop :=
  (∀ y ∈ A, 0 ≤ w y) ∧ ∑ y ∈ A, w y = 1

/-- Quadratic coordinate Hamming discrepancy of `ω` against a weight `w` on `A`. -/
noncomputable def quadCoordDiscrepancy {ι : Type*} [Fintype ι] {Ω : ι → Type*}
    (A : Finset (Π i : ι, Ω i)) (w : (Π i : ι, Ω i) → ℝ) (ω : Π i : ι, Ω i) : ℝ :=
  ∑ i : ι, (∑ y ∈ A, if ω i ≠ y i then w y else 0) ^ 2

/-- Talagrand's dual quadratic convex-distance functional `f_A(ω)`. -/
noncomputable def talagrandF {ι : Type*} [Fintype ι] {Ω : ι → Type*}
    (A : Finset (Π i : ι, Ω i)) (ω : Π i : ι, Ω i) : ℝ :=
  sInf {z : ℝ | ∃ w : (Π i : ι, Ω i) → ℝ, IsConvexWeight A w ∧
    z = quadCoordDiscrepancy A w ω}

private lemma talagrandSet_nonempty {ι : Type*} [Fintype ι] {Ω : ι → Type*}
    {A : Finset (Π i : ι, Ω i)} (hA : A.Nonempty) (ω : Π i : ι, Ω i) :
    {z : ℝ | ∃ w : (Π i : ι, Ω i) → ℝ, IsConvexWeight A w ∧
      z = quadCoordDiscrepancy A w ω}.Nonempty := by
  rcases hA with ⟨y₀, hy₀⟩
  let w : (Π i : ι, Ω i) → ℝ := fun y => if y = y₀ then 1 else 0
  refine ⟨quadCoordDiscrepancy A w ω, w, ⟨?_, ?_⟩, rfl⟩
  · intro y _; unfold w; split_ifs <;> norm_num
  · unfold w
    rw [Finset.sum_ite_eq' A y₀ (fun _ => (1 : ℝ))]
    simp [hy₀]

private lemma talagrandSet_bddBelow {ι : Type*} [Fintype ι] {Ω : ι → Type*}
    (A : Finset (Π i : ι, Ω i)) (ω : Π i : ι, Ω i) :
    BddBelow {z : ℝ | ∃ w : (Π i : ι, Ω i) → ℝ, IsConvexWeight A w ∧
      z = quadCoordDiscrepancy A w ω} := by
  refine ⟨0, ?_⟩
  rintro z ⟨w, -, rfl⟩
  exact Finset.sum_nonneg fun i _ => sq_nonneg _

lemma talagrandF_nonneg {ι : Type*} [Fintype ι] {Ω : ι → Type*}
    (A : Finset (Π i : ι, Ω i)) (ω : Π i : ι, Ω i) :
    0 ≤ talagrandF A ω := by
  unfold talagrandF
  apply Real.sInf_nonneg
  rintro z ⟨w, -, rfl⟩
  exact Finset.sum_nonneg fun i _ => sq_nonneg _

lemma talagrandF_le_of_weight {ι : Type*} [Fintype ι] {Ω : ι → Type*}
    {A : Finset (Π i : ι, Ω i)} {w : (Π i : ι, Ω i) → ℝ}
    (hw : IsConvexWeight A w) (ω : Π i : ι, Ω i) :
    talagrandF A ω ≤ quadCoordDiscrepancy A w ω :=
  csInf_le (talagrandSet_bddBelow A ω) ⟨w, hw, rfl⟩

lemma le_talagrandF_of_forall_weight {ι : Type*} [Fintype ι] {Ω : ι → Type*}
    {A : Finset (Π i : ι, Ω i)} (hA : A.Nonempty) (ω : Π i : ι, Ω i) {c : ℝ}
    (hc : ∀ w, IsConvexWeight A w → c ≤ quadCoordDiscrepancy A w ω) :
    c ≤ talagrandF A ω := by
  apply le_csInf (talagrandSet_nonempty hA ω)
  rintro _ ⟨w, hw, rfl⟩
  exact hc w hw

private lemma exists_weight_lt_talagrandF_add {ι : Type*} [Fintype ι] {Ω : ι → Type*}
    {A : Finset (Π i : ι, Ω i)} (hA : A.Nonempty) (ω : Π i : ι, Ω i) {ε : ℝ} (hε : 0 < ε) :
    ∃ w : (Π i : ι, Ω i) → ℝ, IsConvexWeight A w ∧
      quadCoordDiscrepancy A w ω < talagrandF A ω + ε := by
  rcases (csInf_lt_iff (talagrandSet_bddBelow A ω) (talagrandSet_nonempty hA ω)).mp
    (lt_add_of_pos_right (talagrandF A ω) hε) with ⟨z, ⟨w, hw, rfl⟩, hz⟩
  exact ⟨w, hw, hz⟩

/-- Single-coordinate splitting equivalence `(Π i : ι, Ω i) ≃ (Π j : {i // i ≠ i₀}, Ω j.1) × Ω i₀`. -/
private def piRemoveOneEquiv {ι : Type*} [DecidableEq ι] {Ω : ι → Type*} (i₀ : ι) :
    (Π i : ι, Ω i) ≃ (Π j : {i : ι // i ≠ i₀}, Ω j.1) × Ω i₀ where
  toFun ω := (fun j => ω j.1, ω i₀)
  invFun p i := if h : i = i₀ then h ▸ p.2 else p.1 ⟨i, h⟩
  left_inv ω := by
    funext i
    by_cases h : i = i₀
    · subst h; simp
    · simp [h]
  right_inv p := by
    rcases p with ⟨u, x⟩
    apply Prod.ext
    · funext j
      simp [j.2]
    · simp

private lemma piRemoveOneEquiv_symm_ne {ι : Type*} [DecidableEq ι] {Ω : ι → Type*}
    (i₀ : ι) (u : Π j : {i : ι // i ≠ i₀}, Ω j.1) (x : Ω i₀) (j : {i : ι // i ≠ i₀}) :
    ((piRemoveOneEquiv i₀).symm (u, x)) j.1 = u j :=
  congrFun (congrArg Prod.fst ((piRemoveOneEquiv i₀).apply_symm_apply (u, x))) j

private lemma piRemoveOneEquiv_symm_self {ι : Type*} [DecidableEq ι] {Ω : ι → Type*}
    (i₀ : ι) (u : Π j : {i : ι // i ≠ i₀}, Ω j.1) (x : Ω i₀) :
    ((piRemoveOneEquiv i₀).symm (u, x)) i₀ = x :=
  congrArg Prod.snd ((piRemoveOneEquiv i₀).apply_symm_apply (u, x))

private lemma fintype_sum_eq_add_sum_ne {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i₀ : ι) (f : ι → ℝ) :
    (∑ i : ι, f i) = f i₀ + ∑ j : {i : ι // i ≠ i₀}, f j.1 := by
  rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ i₀)]
  congr 1
  have hfilter : Finset.univ.erase i₀ = Finset.univ.filter (fun i : ι => i ≠ i₀) := by
    ext i; simp [and_comm]
  rw [hfilter, ← Finset.sum_subtype (Finset.univ.filter fun i : ι => i ≠ i₀)
    (fun _ => Finset.mem_filter.trans ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩) f]

/-- **Talagrand's Convex-Distance Moment Generating Function Bound** (Talagrand 1995, Theorem 4.1.1):
on any finite uniform product space `Π i : ι, Ω i`, every nonempty `A : Finset (Π i : ι, Ω i)`
satisfies `𝔼[exp(f_A(ω) / 4)] ≤ |Π i, Ω i| / |A|`. -/
theorem talagrand_convex_distance_mgf :
    ∀ (n : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι]
      {Ω : ι → Type*} [∀ i, Fintype (Ω i)] [∀ i, Nonempty (Ω i)],
      Fintype.card ι = n →
      ∀ (A : Finset (Π i : ι, Ω i)), A.Nonempty →
        Finset.expect Finset.univ (fun ω => Real.exp (talagrandF A ω / 4)) ≤
          (Fintype.card (Π i : ι, Ω i) : ℝ) / (A.card : ℝ)
  | 0, ι, _, _, Ω, _, _, hcard0, A, hA => by
    have hEmpty : IsEmpty ι := Fintype.card_eq_zero_iff.mp hcard0
    have hcard_pi : Fintype.card (Π i : ι, Ω i) = 1 := by simp
    have hA_le : A.card ≤ 1 := by
      calc
        A.card ≤ Fintype.card (Π i : ι, Ω i) := Finset.card_le_univ A
        _ = 1 := hcard_pi
    have hA_pos : 0 < A.card := hA.card_pos
    have hA_card : A.card = 1 := le_antisymm hA_le hA_pos
    have hf0 : ∀ ω : Π i : ι, Ω i, talagrandF A ω = 0 := by
      intro ω
      rcases hA with ⟨y₀, hy₀⟩
      let w : (Π i : ι, Ω i) → ℝ := fun y => if y = y₀ then 1 else 0
      have hw : IsConvexWeight A w := by
        refine ⟨fun y _ => by unfold w; split_ifs <;> norm_num, ?_⟩
        unfold w; rw [Finset.sum_ite_eq' A y₀ (fun _ => (1 : ℝ))]; simp [hy₀]
      have hle := talagrandF_le_of_weight hw ω
      have hq0 : quadCoordDiscrepancy A w ω = 0 := by
        unfold quadCoordDiscrepancy
        simp
      linarith [talagrandF_nonneg A ω]
    apply le_of_eq
    calc
      Finset.expect Finset.univ (fun ω : Π i : ι, Ω i => Real.exp (talagrandF A ω / 4))
          = Finset.expect Finset.univ (fun _ : Π i : ι, Ω i => (1 : ℝ)) := by
            apply Finset.expect_congr rfl
            intro ω _; simp [hf0 ω]
      _ = 1 := Fintype.expect_const 1
      _ = (Fintype.card (Π i : ι, Ω i) : ℝ) / (A.card : ℝ) := by
            rw [hcard_pi, hA_card]; norm_num
  | n + 1, ι, _, _, Ω, _, _, hcard_succ, A, hA => by
    have hpos_ι : 0 < Fintype.card ι := by omega
    obtain ⟨i₀⟩ := Fintype.card_pos_iff.mp hpos_ι
    let ι' := {i : ι // i ≠ i₀}
    let Ω' : ι' → Type _ := fun j => Ω j.1
    let Ω₀ := Ω i₀
    have hcard_ι' : Fintype.card ι' = n := by
      have heq := Fintype.card_subtype_compl (fun i : ι => i = i₀)
      have h1 : Fintype.card {i : ι // i = i₀} = 1 := Fintype.card_unique
      change Fintype.card {i : ι // ¬ i = i₀} = n
      omega
    let e := piRemoveOneEquiv (Ω := Ω) i₀
    let slice (x : Ω₀) : Finset (Π j : ι', Ω' j) :=
      Finset.univ.filter (fun u => e.symm (u, x) ∈ A)
    let B : Finset (Π j : ι', Ω' j) :=
      Finset.univ.filter (fun u => ∃ x : Ω₀, e.symm (u, x) ∈ A)
    have hB_nonempty : B.Nonempty := by
      rcases hA with ⟨y, hy⟩
      refine ⟨(e y).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (e y).2, ?_⟩⟩
      simpa using hy
    have hslice_sub : ∀ x : Ω₀, slice x ⊆ B := by
      intro x u hu
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ u, x, (Finset.mem_filter.mp hu).2⟩
    have hA_card_sum : (∑ x : Ω₀, ((slice x).card : ℝ)) = (A.card : ℝ) := by
      norm_cast
      have hbij : A.card = (Finset.univ.biUnion fun x : Ω₀ => (slice x).map
          ⟨fun u => (u, x), fun u₁ u₂ h => (Prod.mk.inj h).1⟩).card := by
        refine Finset.card_bij (fun y _ => e y) ?_ ?_ ?_
        · intro y hy
          rw [Finset.mem_biUnion]
          refine ⟨(e y).2, Finset.mem_univ _, Finset.mem_map.mpr ⟨(e y).1, ?_, Prod.mk.eta⟩⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hy⟩
        · intro y₁ _ y₂ _ heq; exact e.injective heq
        · intro p hp
          rw [Finset.mem_biUnion] at hp
          rcases hp with ⟨x, -, hp_map⟩
          rcases Finset.mem_map.mp hp_map with ⟨u, hu, rfl⟩
          exact ⟨e.symm (u, x), (Finset.mem_filter.mp hu).2, e.apply_symm_apply (u, x)⟩
      rw [hbij, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun x _ => (Finset.card_map _).symm
      · intro x₁ _ x₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        rcases Finset.mem_map.mp hp1 with ⟨u₁, -, rfl⟩
        rcases Finset.mem_map.mp hp2 with ⟨u₂, -, heq⟩
        exact hne (Prod.mk.inj heq).2.symm
    -- Lift any convex weight on `B` to `A` and any convex weight on `slice x` to `A`:
    have hf_proj : ∀ (u : Π j : ι', Ω' j) (x : Ω₀),
        talagrandF A (e.symm (u, x)) ≤ talagrandF B u + 1 := by
      intro u x
      apply le_of_forall_pos_le_add
      intro ε hε
      rcases exists_weight_lt_talagrandF_add hB_nonempty u hε with ⟨wB, hwB, hltB⟩
      -- Choose a witness `x_wit v` for each `v ∈ B`:
      let liftB : (Π j : ι', Ω' j) → Π i : ι, Ω i := fun v =>
        if hv : v ∈ B then e.symm (v, Classical.choose (Finset.mem_filter.mp hv).2)
        else Classical.arbitrary _
      have hliftB_mem : ∀ v ∈ B, liftB v ∈ A := by
        intro v hv
        dsimp only [liftB]; rw [dite_eq_left_of_eq_true (eq_true hv)]
        exact Classical.choose_spec (Finset.mem_filter.mp hv).2
      have hliftB_fst : ∀ v ∈ B, (e (liftB v)).1 = v := by
        intro v hv
        dsimp only [liftB]; rw [dite_eq_left_of_eq_true (eq_true hv), e.apply_symm_apply]
      have hliftB_inj : Set.InjOn liftB B := by
        intro v₁ hv₁ v₂ hv₂ heq
        have := congrArg (fun y => (e y).1) heq
        rwa [hliftB_fst v₁ hv₁, hliftB_fst v₂ hv₂] at this
      let w₁ : (Π i : ι, Ω i) → ℝ := fun y =>
        if y ∈ B.image liftB then wB (e y).1 else 0
      have hw₁_sum : ∀ Φ : (Π i : ι, Ω i) → ℝ,
          ∑ y ∈ A, w₁ y * Φ y = ∑ v ∈ B, wB v * Φ (liftB v) := by
        intro Φ
        have hsub : B.image liftB ⊆ A := by
          intro y hy
          rcases Finset.mem_image.mp hy with ⟨v, hv, rfl⟩
          exact hliftB_mem v hv
        have hzero : ∀ y ∈ A, y ∉ B.image liftB → w₁ y * Φ y = 0 := by
          intro y _ hy
          dsimp only [w₁]; rw [ite_eq_right_iff.mpr fun h => (hy h).elim, zero_mul]
        rw [← Finset.sum_subset hsub hzero, Finset.sum_image hliftB_inj]
        refine Finset.sum_congr rfl fun v hv => ?_
        have hmem : liftB v ∈ B.image liftB := Finset.mem_image_of_mem liftB hv
        dsimp only [w₁]; rw [ite_eq_left_iff.mpr fun h => (h hmem).elim, hliftB_fst v hv]
      have hw₁ : IsConvexWeight A w₁ := by
        refine ⟨fun y _ => ?_, ?_⟩
        · unfold w₁
          split_ifs with hy
          · rcases Finset.mem_image.mp hy with ⟨v, hv, rfl⟩
            rw [hliftB_fst v hv]; exact hwB.1 v hv
          · exact le_rfl
        · simpa using (hw₁_sum fun _ => 1).trans (by simpa using hwB.2)
      -- Split `quadCoordDiscrepancy A w₁ (e.symm (u, x))` into `i₀` and `ι'`:
      have hq_le : quadCoordDiscrepancy A w₁ (e.symm (u, x)) ≤ quadCoordDiscrepancy B wB u + 1 := by
        unfold quadCoordDiscrepancy
        rw [fintype_sum_eq_add_sum_ne i₀]
        have hi₀ : (∑ y ∈ A, if (e.symm (u, x)) i₀ ≠ y i₀ then w₁ y else 0) ^ 2 ≤ 1 := by
          have h0 : 0 ≤ ∑ y ∈ A, if (e.symm (u, x)) i₀ ≠ y i₀ then w₁ y else 0 :=
            Finset.sum_nonneg fun y hy => by split_ifs <;> [exact hw₁.1 y hy; exact le_rfl]
          have h1 : (∑ y ∈ A, if (e.symm (u, x)) i₀ ≠ y i₀ then w₁ y else 0) ≤ 1 := by
            calc
              (∑ y ∈ A, if (e.symm (u, x)) i₀ ≠ y i₀ then w₁ y else 0)
                  ≤ ∑ y ∈ A, w₁ y := Finset.sum_le_sum fun y hy => by
                    split_ifs <;> [exact le_rfl; exact hw₁.1 y hy]
              _ = 1 := hw₁.2
          nlinarith
        have hrest : (∑ j : ι', (∑ y ∈ A, if (e.symm (u, x)) j.1 ≠ y j.1 then w₁ y else 0) ^ 2) =
            ∑ j : ι', (∑ v ∈ B, if u j ≠ v j then wB v else 0) ^ 2 := by
          refine Finset.sum_congr rfl fun j _ => ?_
          congr 1
          have he_u : (e.symm (u, x)) j.1 = u j := piRemoveOneEquiv_symm_ne i₀ u x j
          have hrew : (∑ y ∈ A, if (e.symm (u, x)) j.1 ≠ y j.1 then w₁ y else 0) =
              ∑ y ∈ A, w₁ y * (if u j ≠ y j.1 then 1 else 0) := by
            refine Finset.sum_congr rfl fun y _ => ?_
            rw [he_u]; split_ifs <;> ring
          rw [hrew, hw₁_sum]
          refine Finset.sum_congr rfl fun v hv => ?_
          have hlv : (liftB v) j.1 = v j := by
            have := congrFun (hliftB_fst v hv) j
            simpa [e, piRemoveOneEquiv] using this
          rw [hlv]; split_ifs <;> ring
        linarith
      linarith [talagrandF_le_of_weight hw₁ (e.symm (u, x))]
    -- Joint convex bound when `(slice x).Nonempty`:
    have hf_both : ∀ (u : Π j : ι', Ω' j) (x : Ω₀) (θ : ℝ),
        (slice x).Nonempty → 0 ≤ θ → θ ≤ 1 →
        talagrandF A (e.symm (u, x)) ≤
          (1 - θ) * talagrandF B u + θ * talagrandF (slice x) u + (1 - θ) ^ 2 := by
      intro u x θ hSx hθ0 hθ1
      apply le_of_forall_pos_le_add
      intro ε hε
      rcases exists_weight_lt_talagrandF_add hB_nonempty u (half_pos hε) with ⟨wB, hwB, hltB⟩
      rcases exists_weight_lt_talagrandF_add hSx u (half_pos hε) with ⟨wS, hwS, hltS⟩
      let liftB : (Π j : ι', Ω' j) → Π i : ι, Ω i := fun v =>
        if hv : v ∈ B then e.symm (v, Classical.choose (Finset.mem_filter.mp hv).2)
        else Classical.arbitrary _
      have hliftB_mem : ∀ v ∈ B, liftB v ∈ A := by
        intro v hv; dsimp only [liftB]; rw [dite_eq_left_of_eq_true (eq_true hv)]
        exact Classical.choose_spec (Finset.mem_filter.mp hv).2
      have hliftB_fst : ∀ v ∈ B, (e (liftB v)).1 = v := by
        intro v hv; dsimp only [liftB]; rw [dite_eq_left_of_eq_true (eq_true hv), e.apply_symm_apply]
      have hliftB_inj : Set.InjOn liftB B := by
        intro v₁ hv₁ v₂ hv₂ heq
        have := congrArg (fun y => (e y).1) heq
        rwa [hliftB_fst v₁ hv₁, hliftB_fst v₂ hv₂] at this
      let w₁ : (Π i : ι, Ω i) → ℝ := fun y =>
        if y ∈ B.image liftB then wB (e y).1 else 0
      have hw₁_sum : ∀ Φ : (Π i : ι, Ω i) → ℝ,
          ∑ y ∈ A, w₁ y * Φ y = ∑ v ∈ B, wB v * Φ (liftB v) := by
        intro Φ
        have hsub : B.image liftB ⊆ A := fun y hy => by
          rcases Finset.mem_image.mp hy with ⟨v, hv, rfl⟩; exact hliftB_mem v hv
        have hzero : ∀ y ∈ A, y ∉ B.image liftB → w₁ y * Φ y = 0 := fun y _ hy => by
          dsimp only [w₁]; rw [ite_eq_right_iff.mpr fun h => (hy h).elim, zero_mul]
        rw [← Finset.sum_subset hsub hzero, Finset.sum_image hliftB_inj]
        refine Finset.sum_congr rfl fun v hv => ?_
        have hmem : liftB v ∈ B.image liftB := Finset.mem_image_of_mem liftB hv
        dsimp only [w₁]; rw [ite_eq_left_iff.mpr fun h => (h hmem).elim, hliftB_fst v hv]
      let liftS : (Π j : ι', Ω' j) → Π i : ι, Ω i := fun v => e.symm (v, x)
      have hliftS_mem : ∀ v ∈ slice x, liftS v ∈ A :=
        fun v hv => (Finset.mem_filter.mp hv).2
      have hliftS_inj : Set.InjOn liftS (slice x) := by
        intro v₁ _ v₂ _ heq
        exact (Prod.mk.inj (e.symm.injective heq)).1
      let w₀ : (Π i : ι, Ω i) → ℝ := fun y =>
        if y ∈ (slice x).image liftS then wS (e y).1 else 0
      have hw₀_sum : ∀ Φ : (Π i : ι, Ω i) → ℝ,
          ∑ y ∈ A, w₀ y * Φ y = ∑ v ∈ slice x, wS v * Φ (liftS v) := by
        intro Φ
        have hsub : (slice x).image liftS ⊆ A := fun y hy => by
          rcases Finset.mem_image.mp hy with ⟨v, hv, rfl⟩; exact hliftS_mem v hv
        have hzero : ∀ y ∈ A, y ∉ (slice x).image liftS → w₀ y * Φ y = 0 := fun y _ hy => by
          dsimp only [w₀]; rw [ite_eq_right_iff.mpr fun h => (hy h).elim, zero_mul]
        rw [← Finset.sum_subset hsub hzero, Finset.sum_image hliftS_inj]
        refine Finset.sum_congr rfl fun v hv => ?_
        have hfst : (e (liftS v)).1 = v := by simp [liftS]
        have hmem : liftS v ∈ (slice x).image liftS := Finset.mem_image_of_mem liftS hv
        dsimp only [w₀]; rw [ite_eq_left_iff.mpr fun h => (h hmem).elim, hfst]
      let w : (Π i : ι, Ω i) → ℝ := fun y => (1 - θ) * w₁ y + θ * w₀ y
      have hw₁_nn : ∀ y ∈ A, 0 ≤ w₁ y := fun y _ => by
        unfold w₁; split_ifs with hy
        · rcases Finset.mem_image.mp hy with ⟨v, hv, rfl⟩
          rw [hliftB_fst v hv]; exact hwB.1 v hv
        · exact le_rfl
      have hw₀_nn : ∀ y ∈ A, 0 ≤ w₀ y := fun y _ => by
        unfold w₀; split_ifs with hy
        · rcases Finset.mem_image.mp hy with ⟨v, hv, rfl⟩
          have hfst : (e (liftS v)).1 = v := by simp [liftS]
          rw [hfst]; exact hwS.1 v hv
        · exact le_rfl
      have hw : IsConvexWeight A w := by
        refine ⟨fun y hy => by
          unfold w
          exact add_nonneg (mul_nonneg (sub_nonneg.mpr hθ1) (hw₁_nn y hy))
            (mul_nonneg hθ0 (hw₀_nn y hy)), ?_⟩
        unfold w
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        have hs1 : ∑ y ∈ A, w₁ y = 1 := by
          simpa using (hw₁_sum fun _ => 1).trans (by simpa using hwB.2)
        have hs0 : ∑ y ∈ A, w₀ y = 1 := by
          simpa using (hw₀_sum fun _ => 1).trans (by simpa using hwS.2)
        rw [hs1, hs0]; ring
      have hq_le : quadCoordDiscrepancy A w (e.symm (u, x)) ≤
          (1 - θ) * quadCoordDiscrepancy B wB u + θ * quadCoordDiscrepancy (slice x) wS u +
            (1 - θ) ^ 2 := by
        unfold quadCoordDiscrepancy
        rw [fintype_sum_eq_add_sum_ne i₀]
        have hi₀ : (∑ y ∈ A, if (e.symm (u, x)) i₀ ≠ y i₀ then w y else 0) ^ 2 ≤ (1 - θ) ^ 2 := by
          have hrew : (∑ y ∈ A, if (e.symm (u, x)) i₀ ≠ y i₀ then w y else 0) =
              (1 - θ) * (∑ y ∈ A, w₁ y * if (e.symm (u, x)) i₀ ≠ y i₀ then 1 else 0) +
              θ * (∑ y ∈ A, w₀ y * if (e.symm (u, x)) i₀ ≠ y i₀ then 1 else 0) := by
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun y _ => ?_
            dsimp only [w]
            split_ifs <;> ring
          have hS0 : (∑ y ∈ A, w₀ y * if (e.symm (u, x)) i₀ ≠ y i₀ then 1 else 0) = 0 := by
            rw [hw₀_sum]
            refine Finset.sum_eq_zero fun v _ => ?_
            have hx_eq : (e.symm (u, x)) i₀ = (liftS v) i₀ := by
              change ((piRemoveOneEquiv i₀).symm (u, x)) i₀ = ((piRemoveOneEquiv i₀).symm (v, x)) i₀
              rw [piRemoveOneEquiv_symm_self, piRemoveOneEquiv_symm_self]
            rw [hx_eq]; simp
          have hB1 : (∑ y ∈ A, w₁ y * if (e.symm (u, x)) i₀ ≠ y i₀ then 1 else 0) ≤ 1 := by
            calc
              (∑ y ∈ A, w₁ y * if (e.symm (u, x)) i₀ ≠ y i₀ then 1 else 0)
                  ≤ ∑ y ∈ A, w₁ y := Finset.sum_le_sum fun y hy => by
                    split_ifs with h <;> [linarith [hw₁_nn y hy]; simpa using hw₁_nn y hy]
              _ = 1 := by simpa using (hw₁_sum fun _ => 1).trans (by simpa using hwB.2)
          have hsum_nn : 0 ≤ ∑ y ∈ A, if (e.symm (u, x)) i₀ ≠ y i₀ then w y else 0 :=
            Finset.sum_nonneg fun y hy => by split_ifs <;> [exact hw.1 y hy; exact le_rfl]
          have hsum_le : (∑ y ∈ A, if (e.symm (u, x)) i₀ ≠ y i₀ then w y else 0) ≤ 1 - θ := by
            rw [hrew, hS0, mul_zero, add_zero]
            exact mul_le_of_le_one_right (sub_nonneg.mpr hθ1) hB1
          nlinarith
        have hrest : (∑ j : ι', (∑ y ∈ A, if (e.symm (u, x)) j.1 ≠ y j.1 then w y else 0) ^ 2) ≤
            (1 - θ) * (∑ j : ι', (∑ v ∈ B, if u j ≠ v j then wB v else 0) ^ 2) +
            θ * (∑ j : ι', (∑ v ∈ slice x, if u j ≠ v j then wS v else 0) ^ 2) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun j _ => ?_
          have he_u : (e.symm (u, x)) j.1 = u j := piRemoveOneEquiv_symm_ne i₀ u x j
          have hdecomp : (∑ y ∈ A, if (e.symm (u, x)) j.1 ≠ y j.1 then w y else 0) =
              (1 - θ) * (∑ v ∈ B, if u j ≠ v j then wB v else 0) +
              θ * (∑ v ∈ slice x, if u j ≠ v j then wS v else 0) := by
            have h1 : (∑ y ∈ A, if (e.symm (u, x)) j.1 ≠ y j.1 then w y else 0) =
                (1 - θ) * (∑ y ∈ A, w₁ y * if u j ≠ y j.1 then 1 else 0) +
                θ * (∑ y ∈ A, w₀ y * if u j ≠ y j.1 then 1 else 0) := by
              rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun y _ => ?_
              rw [he_u]
              dsimp only [w]
              split_ifs <;> ring
            rw [h1, hw₁_sum, hw₀_sum]
            congr 2
            · refine Finset.sum_congr rfl fun v hv => ?_
              have hlv : (liftB v) j.1 = v j :=
                congrFun (hliftB_fst v hv) j
              rw [hlv]; split_ifs <;> ring
            · refine Finset.sum_congr rfl fun v _ => ?_
              have hlv : (liftS v) j.1 = v j := piRemoveOneEquiv_symm_ne i₀ v x j
              rw [hlv]; split_ifs <;> ring
          rw [hdecomp]
          set Uj := ∑ v ∈ B, if u j ≠ v j then wB v else 0
          set Vj := ∑ v ∈ slice x, if u j ≠ v j then wS v else 0
          have hconv : (1 - θ) * Uj ^ 2 + θ * Vj ^ 2 - ((1 - θ) * Uj + θ * Vj) ^ 2 =
              θ * (1 - θ) * (Uj - Vj) ^ 2 := by ring
          have hnn : 0 ≤ θ * (1 - θ) * (Uj - Vj) ^ 2 :=
            mul_nonneg (mul_nonneg hθ0 (sub_nonneg.mpr hθ1)) (sq_nonneg _)
          linarith
        linarith
      have hf_le := talagrandF_le_of_weight hw (e.symm (u, x))
      have hε_bound : (1 - θ) * quadCoordDiscrepancy B wB u +
          θ * quadCoordDiscrepancy (slice x) wS u ≤
          (1 - θ) * (talagrandF B u + ε / 2) + θ * (talagrandF (slice x) u + ε / 2) :=
        add_le_add
          (mul_le_mul_of_nonneg_left (le_of_lt hltB) (sub_nonneg.mpr hθ1))
          (mul_le_mul_of_nonneg_left (le_of_lt hltS) hθ0)
      linarith
    -- Now apply the induction hypothesis on `ι'` (`card ι' = n`):
    have ihB : Finset.expect Finset.univ (fun u : Π j : ι', Ω' j => Real.exp (talagrandF B u / 4)) ≤
        (Fintype.card (Π j : ι', Ω' j) : ℝ) / (B.card : ℝ) :=
      talagrand_convex_distance_mgf n hcard_ι' B hB_nonempty
    let cU : ℝ := (Fintype.card (Π j : ι', Ω' j) : ℝ)
    let c₀ : ℝ := (Fintype.card Ω₀ : ℝ)
    have hcU_pos : 0 < cU := Nat.cast_pos.mpr Fintype.card_pos
    have hc₀_pos : 0 < c₀ := Nat.cast_pos.mpr Fintype.card_pos
    have hB_pos : (0 : ℝ) < (B.card : ℝ) := Nat.cast_pos.mpr hB_nonempty.card_pos
    -- Bound the `u`-average for each fixed `x : Ω₀`:
    have hslice_bound : ∀ x : Ω₀,
        (∑ u : Π j : ι', Ω' j, Real.exp (talagrandF A (e.symm (u, x)) / 4)) / cU ≤
          (cU / (B.card : ℝ)) * (2 - ((slice x).card : ℝ) / (B.card : ℝ)) := by
      intro x
      by_cases hSx : (slice x).Nonempty
      · let rx : ℝ := ((slice x).card : ℝ) / (B.card : ℝ)
        have hrx0 : 0 < rx := div_pos (Nat.cast_pos.mpr hSx.card_pos) hB_pos
        have hrx1 : rx ≤ 1 :=
          (div_le_one hB_pos).mpr (Nat.cast_le.mpr (Finset.card_le_card (hslice_sub x)))
        rcases exists_theta_talagrand_step hrx0 hrx1 with ⟨θ, hθ0, hθ1, hθ_bound⟩
        have ihS : Finset.expect Finset.univ (fun u : Π j : ι', Ω' j => Real.exp (talagrandF (slice x) u / 4)) ≤
            cU / ((slice x).card : ℝ) :=
          talagrand_convex_distance_mgf n hcard_ι' (slice x) hSx
        have hpoint : ∀ u : Π j : ι', Ω' j,
            Real.exp (talagrandF A (e.symm (u, x)) / 4) ≤
              Real.exp ((1 - θ) ^ 2 / 4) *
                (Real.exp (talagrandF B u / 4) ^ (1 - θ) *
                  Real.exp (talagrandF (slice x) u / 4) ^ θ) := by
          intro u
          have hfb := hf_both u x θ hSx hθ0 hθ1
          have hexp_le : Real.exp (talagrandF A (e.symm (u, x)) / 4) ≤
              Real.exp (((1 - θ) * talagrandF B u + θ * talagrandF (slice x) u + (1 - θ) ^ 2) / 4) :=
            Real.exp_le_exp.mpr (by linarith)
          refine le_trans hexp_le (le_of_eq ?_)
          rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.rpow_def_of_pos (Real.exp_pos _),
            Real.log_exp, Real.log_exp, ← Real.exp_add, ← Real.exp_add]
          congr 1; ring
        have hhold := finset_sum_rpow_mul_rpow_le (s := (Finset.univ : Finset (Π j : ι', Ω' j)))
          Finset.univ_nonempty
          (fun u _ => Real.exp_pos (talagrandF B u / 4))
          (fun u _ => Real.exp_pos (talagrandF (slice x) u / 4)) hθ0 hθ1
        have hsum_le : (∑ u : Π j : ι', Ω' j, Real.exp (talagrandF A (e.symm (u, x)) / 4)) ≤
            Real.exp ((1 - θ) ^ 2 / 4) *
              ((∑ u, Real.exp (talagrandF B u / 4)) ^ (1 - θ) *
                (∑ u, Real.exp (talagrandF (slice x) u / 4)) ^ θ) := by
          calc
            (∑ u, Real.exp (talagrandF A (e.symm (u, x)) / 4))
                ≤ ∑ u, Real.exp ((1 - θ) ^ 2 / 4) *
                    (Real.exp (talagrandF B u / 4) ^ (1 - θ) *
                      Real.exp (talagrandF (slice x) u / 4) ^ θ) :=
                  Finset.sum_le_sum fun u _ => hpoint u
            _ = Real.exp ((1 - θ) ^ 2 / 4) *
                  ∑ u, Real.exp (talagrandF B u / 4) ^ (1 - θ) *
                    Real.exp (talagrandF (slice x) u / 4) ^ θ := by
                  rw [← Finset.mul_sum]
            _ ≤ _ := mul_le_mul_of_nonneg_left hhold (le_of_lt (Real.exp_pos _))
        have hdiv_cU : ((∑ u, Real.exp (talagrandF B u / 4)) ^ (1 - θ) *
            (∑ u, Real.exp (talagrandF (slice x) u / 4)) ^ θ) / cU =
            (Finset.expect Finset.univ (fun u => Real.exp (talagrandF B u / 4))) ^ (1 - θ) *
              (Finset.expect Finset.univ (fun u => Real.exp (talagrandF (slice x) u / 4))) ^ θ := by
          simp only [Fintype.expect_eq_sum_div_card]
          change _ / cU = (_ / cU) ^ (1 - θ) * (_ / cU) ^ θ
          rw [Real.div_rpow (Finset.sum_nonneg fun u _ => le_of_lt (Real.exp_pos _)) (le_of_lt hcU_pos),
            Real.div_rpow (Finset.sum_nonneg fun u _ => le_of_lt (Real.exp_pos _)) (le_of_lt hcU_pos)]
          have hcU_pow : cU ^ (1 - θ) * cU ^ θ = cU := by
            rw [← Real.rpow_add hcU_pos]; simp
          rw [div_mul_div_comm, hcU_pow]
        have hrpow_ih :
            (Finset.expect Finset.univ (fun u => Real.exp (talagrandF B u / 4))) ^ (1 - θ) *
              (Finset.expect Finset.univ (fun u => Real.exp (talagrandF (slice x) u / 4))) ^ θ ≤
            (cU / (B.card : ℝ)) ^ (1 - θ) * (cU / ((slice x).card : ℝ)) ^ θ := by
          exact mul_le_mul
            (Real.rpow_le_rpow (Finset.expect_nonneg fun _ _ => le_of_lt (Real.exp_pos _)) ihB (sub_nonneg.mpr hθ1))
            (Real.rpow_le_rpow (Finset.expect_nonneg fun _ _ => le_of_lt (Real.exp_pos _)) ihS hθ0)
            (Real.rpow_nonneg (Finset.expect_nonneg fun _ _ => le_of_lt (Real.exp_pos _)) _)
            (Real.rpow_nonneg (by positivity) _)
        have halg_rx : (cU / (B.card : ℝ)) ^ (1 - θ) * (cU / ((slice x).card : ℝ)) ^ θ =
            (cU / (B.card : ℝ)) * rx ^ (-θ) := by
          have hS_pos : (0 : ℝ) < ((slice x).card : ℝ) := Nat.cast_pos.mpr hSx.card_pos
          have hratio : cU / ((slice x).card : ℝ) = (cU / (B.card : ℝ)) * rx⁻¹ := by
            unfold rx; field_simp [ne_of_gt hB_pos, ne_of_gt hS_pos]
          rw [hratio, Real.mul_rpow (by positivity) (by positivity), ← mul_assoc,
            ← Real.rpow_add (div_pos hcU_pos hB_pos)]
          have h1 : (1 - θ) + θ = 1 := by ring
          rw [h1, Real.rpow_one, Real.inv_rpow (le_of_lt hrx0), Real.rpow_neg (le_of_lt hrx0)]
        calc
          (∑ u, Real.exp (talagrandF A (e.symm (u, x)) / 4)) / cU
              ≤ Real.exp ((1 - θ) ^ 2 / 4) *
                  (((∑ u, Real.exp (talagrandF B u / 4)) ^ (1 - θ) *
                    (∑ u, Real.exp (talagrandF (slice x) u / 4)) ^ θ) / cU) := by
                rw [← mul_div_assoc]
                exact div_le_div_of_nonneg_right hsum_le (le_of_lt hcU_pos)
          _ = Real.exp ((1 - θ) ^ 2 / 4) *
                ((Finset.expect Finset.univ (fun u => Real.exp (talagrandF B u / 4))) ^ (1 - θ) *
                  (Finset.expect Finset.univ (fun u => Real.exp (talagrandF (slice x) u / 4))) ^ θ) := by
                rw [hdiv_cU]
          _ ≤ Real.exp ((1 - θ) ^ 2 / 4) *
                ((cU / (B.card : ℝ)) * rx ^ (-θ)) := by
                rw [← halg_rx]
                exact mul_le_mul_of_nonneg_left hrpow_ih (le_of_lt (Real.exp_pos _))
          _ = (cU / (B.card : ℝ)) * (Real.exp ((1 - θ) ^ 2 / 4) * rx ^ (-θ)) := by ring
          _ ≤ (cU / (B.card : ℝ)) * (2 - rx) :=
                mul_le_mul_of_nonneg_left hθ_bound (by positivity)
      · have hemp : slice x = ∅ := Finset.not_nonempty_iff_eq_empty.mp hSx
        rw [hemp, Finset.card_empty, Nat.cast_zero, zero_div, sub_zero]
        have hpoint : ∀ u : Π j : ι', Ω' j,
            Real.exp (talagrandF A (e.symm (u, x)) / 4) ≤
              Real.exp (1 / 4) * Real.exp (talagrandF B u / 4) := by
          intro u
          rw [← Real.exp_add]
          exact Real.exp_le_exp.mpr (by linarith [hf_proj u x])
        calc
          (∑ u, Real.exp (talagrandF A (e.symm (u, x)) / 4)) / cU
              ≤ (Real.exp (1 / 4) * ∑ u, Real.exp (talagrandF B u / 4)) / cU := by
                rw [Finset.mul_sum]
                exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun u _ => hpoint u) (le_of_lt hcU_pos)
          _ = Real.exp (1 / 4) * Finset.expect Finset.univ (fun u => Real.exp (talagrandF B u / 4)) := by
                simp only [Fintype.expect_eq_sum_div_card]; change _ = Real.exp (1 / 4) * (_ / cU); ring
          _ ≤ 2 * (cU / (B.card : ℝ)) :=
                mul_le_mul exp_quarter_le_two ihB
                  (Finset.expect_nonneg fun _ _ => le_of_lt (Real.exp_pos _)) (by norm_num)
          _ = (cU / (B.card : ℝ)) * 2 := mul_comm _ _
    -- Now average `hslice_bound x` over `x : Ω₀`:
    have hcard_tot : (Fintype.card (Π i : ι, Ω i) : ℝ) = cU * c₀ := by
      have hc : Fintype.card (Π i : ι, Ω i) = Fintype.card (Π j : ι', Ω' j) * Fintype.card Ω₀ := by
        rw [Fintype.card_congr e, Fintype.card_prod]
      unfold cU c₀; exact_mod_cast hc
    have hexp_rewrite :
        Finset.expect Finset.univ (fun ω : Π i : ι, Ω i => Real.exp (talagrandF A ω / 4)) =
          (∑ x : Ω₀, (∑ u : Π j : ι', Ω' j, Real.exp (talagrandF A (e.symm (u, x)) / 4)) / cU) / c₀ := by
      simp only [Fintype.expect_eq_sum_div_card]
      rw [hcard_tot, ← e.symm.sum_comp, Fintype.sum_prod_type_right]
      simp_rw [div_eq_mul_inv]
      rw [← Finset.sum_mul]
      ring
    have hA_pos_real : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hA.card_pos
    let q : ℝ := (A.card : ℝ) / (c₀ * (B.card : ℝ))
    have hq_pos : 0 < q := by unfold q; positivity
    have h2mq : 2 - q ≤ 1 / q := by
      rw [le_div_iff₀ hq_pos]
      have : 1 - (2 - q) * q = (1 - q) ^ 2 := by ring
      nlinarith [sq_nonneg (1 - q)]
    calc
      Finset.expect Finset.univ (fun ω : Π i : ι, Ω i => Real.exp (talagrandF A ω / 4))
          = (∑ x : Ω₀, (∑ u, Real.exp (talagrandF A (e.symm (u, x)) / 4)) / cU) / c₀ :=
            hexp_rewrite
      _ ≤ (∑ x : Ω₀, (cU / (B.card : ℝ)) * (2 - ((slice x).card : ℝ) / (B.card : ℝ))) / c₀ :=
            div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => hslice_bound x) (le_of_lt hc₀_pos)
      _ = (cU / (B.card : ℝ)) * (2 - q) := by
            rw [← Finset.mul_sum]
            have hsum_2 : (∑ x : Ω₀, (2 - ((slice x).card : ℝ) / (B.card : ℝ))) =
                2 * c₀ - (A.card : ℝ) / (B.card : ℝ) := by
              rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
              simp_rw [div_eq_mul_inv]
              rw [← Finset.sum_mul, hA_card_sum]
              unfold c₀; ring
            rw [hsum_2]
            unfold q
            field_simp [ne_of_gt hc₀_pos, ne_of_gt hB_pos]
      _ ≤ (cU / (B.card : ℝ)) * (1 / q) :=
            mul_le_mul_of_nonneg_left h2mq (by positivity)
      _ = (Fintype.card (Π i : ι, Ω i) : ℝ) / (A.card : ℝ) := by
            rw [hcard_tot]
            unfold q
            field_simp [ne_of_gt hc₀_pos, ne_of_gt hB_pos, ne_of_gt hA_pos_real]

end ConvexDiscrepancy

section UpwardCertificates

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {Ω : ι → Type*} [∀ i, Fintype (Ω i)] [∀ i, Nonempty (Ω i)]

/-- `HasUpwardCertificates X exc s c` asserts that outside the exceptional event `exc`, every
outcome `ω` admits a coordinate witness set `I` of size at most `s` such that decreasing `X` by at
least `u > 0` to another unexceptional outcome `ω'` requires modifying at least `u / c` coordinates
in `I`. -/
def HasUpwardCertificates (X : (Π i : ι, Ω i) → ℝ) (exc : (Π i : ι, Ω i) → Prop)
    (s : ℕ) (c : ℝ) : Prop :=
  ∀ ω : Π i : ι, Ω i, ¬ exc ω →
    ∃ I : Finset ι, I.card ≤ s ∧
      ∀ (ω' : Π i : ι, Ω i) (u : ℝ), ¬ exc ω' → 0 < u →
        X ω' ≤ X ω - u →
        u / c ≤ ((I.filter fun i => ω i ≠ ω' i).card : ℝ)

/-- Finite Cauchy–Schwarz `(∑ i ∈ I, f i)² ≤ |I| * ∑ i ∈ I, (f i)²`. -/
private lemma sq_sum_le_card_mul_sum_sq {α : Type*} (I : Finset α) (f : α → ℝ) :
    (∑ i ∈ I, f i) ^ 2 ≤ (I.card : ℝ) * ∑ i ∈ I, (f i) ^ 2 := by
  have hdouble : 0 ≤ ∑ i ∈ I, ∑ j ∈ I, (f i - f j) ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  have hexpand : (∑ i ∈ I, ∑ j ∈ I, (f i - f j) ^ 2) =
      2 * (I.card : ℝ) * (∑ i ∈ I, (f i) ^ 2) - 2 * (∑ i ∈ I, f i) ^ 2 := by
    have hterm : ∀ i, (∑ j ∈ I, (f i - f j) ^ 2) =
        (I.card : ℝ) * (f i) ^ 2 - (2 * (∑ j ∈ I, f j)) * f i + ∑ j ∈ I, (f j) ^ 2 := by
      intro i
      have h1 : ∀ j, (f i - f j) ^ 2 = (f i) ^ 2 - (2 * f i) * f j + (f j) ^ 2 := fun j => by ring
      simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        nsmul_eq_mul, ← Finset.mul_sum]
      ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, nsmul_eq_mul]
    ring
  linarith

/-- Two-set product probability bound from upward `(s, c)`-certificates:
for any threshold `b : ℝ` and shift `u > 0`,
`ℙ(¬ exc ∧ X ≥ b + u) * ℙ(¬ exc ∧ X ≤ b) ≤ exp(- u² / (4 c² s))`. -/
theorem unifProb_upward_product_le {X : (Π i : ι, Ω i) → ℝ}
    {exc : (Π i : ι, Ω i) → Prop} {s : ℕ} {c b u : ℝ}
    (hs : 0 < s) (hc : 0 < c) (hu : 0 < u)
    (hcert : HasUpwardCertificates X exc s c) :
    unifProb (fun ω => ¬ exc ω ∧ b + u ≤ X ω) *
      unifProb (fun ω => ¬ exc ω ∧ X ω ≤ b) ≤
      Real.exp (-(u ^ 2 / (4 * c ^ 2 * (s : ℝ)))) := by
  let A : Finset (Π i : ι, Ω i) := Finset.univ.filter (fun y => ¬ exc y ∧ X y ≤ b)
  by_cases hA : A.Nonempty
  · have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs
    -- Every `ω` with `¬ exc ω ∧ b + u ≤ X ω` satisfies `u² / (c² * s) ≤ talagrandF A ω`:
    have hf_lo : ∀ ω : Π i : ι, Ω i, ¬ exc ω → b + u ≤ X ω →
        u ^ 2 / (c ^ 2 * (s : ℝ)) ≤ talagrandF A ω := by
      intro ω hne hXω
      rcases hcert ω hne with ⟨I, hIs, hI⟩
      apply le_talagrandF_of_forall_weight hA ω
      intro w hw
      have hlin : u / c ≤ ∑ i ∈ I, ∑ y ∈ A, if ω i ≠ y i then w y else 0 := by
        rw [Finset.sum_comm]
        calc
          u / c = ∑ y ∈ A, w y * (u / c) := by
                rw [← Finset.sum_mul, hw.2, one_mul]
          _ ≤ ∑ y ∈ A, w y * ((I.filter fun i => ω i ≠ y i).card : ℝ) := by
                refine Finset.sum_le_sum fun y hy => ?_
                rcases (Finset.mem_filter.mp hy).2 with ⟨hney, hXy⟩
                exact mul_le_mul_of_nonneg_left
                  (hI y u hney hu (by linarith)) (hw.1 y hy)
          _ = ∑ y ∈ A, ∑ i ∈ I, if ω i ≠ y i then w y else 0 := by
                refine Finset.sum_congr rfl fun y _ => ?_
                have hc_card : ((I.filter fun i => ω i ≠ y i).card : ℝ) =
                    ∑ i ∈ I, if ω i ≠ y i then (1 : ℝ) else 0 := by
                  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
                rw [hc_card, Finset.mul_sum]
                refine Finset.sum_congr rfl fun i _ => ?_
                split_ifs <;> ring
      have hsq_lin : (u / c) ^ 2 ≤ (∑ i ∈ I, ∑ y ∈ A, if ω i ≠ y i then w y else 0) ^ 2 := by
        have hpos : 0 ≤ u / c := by positivity
        nlinarith
      have hcs := sq_sum_le_card_mul_sum_sq I (fun i => ∑ y ∈ A, if ω i ≠ y i then w y else 0)
      have hsub_I : (∑ i ∈ I, (∑ y ∈ A, if ω i ≠ y i then w y else 0) ^ 2) ≤
          quadCoordDiscrepancy A w ω := by
        unfold quadCoordDiscrepancy
        exact Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
      have hIs_real : (I.card : ℝ) ≤ (s : ℝ) := Nat.cast_le.mpr hIs
      have hmul_s : (u / c) ^ 2 ≤ (s : ℝ) * quadCoordDiscrepancy A w ω := by
        calc
          (u / c) ^ 2 ≤ (I.card : ℝ) * ∑ i ∈ I, (∑ y ∈ A, if ω i ≠ y i then w y else 0) ^ 2 :=
              le_trans hsq_lin hcs
          _ ≤ (s : ℝ) * ∑ i ∈ I, (∑ y ∈ A, if ω i ≠ y i then w y else 0) ^ 2 :=
              mul_le_mul_of_nonneg_right hIs_real (Finset.sum_nonneg fun _ _ => sq_nonneg _)
          _ ≤ (s : ℝ) * quadCoordDiscrepancy A w ω :=
              mul_le_mul_of_nonneg_left hsub_I (le_of_lt hs_pos)
      rw [div_le_iff₀ (by positivity)]
      calc
        u ^ 2 = (u / c) ^ 2 * c ^ 2 := by field_simp [ne_of_gt hc]
        _ ≤ ((s : ℝ) * quadCoordDiscrepancy A w ω) * c ^ 2 :=
            mul_le_mul_of_nonneg_right hmul_s (by positivity)
        _ = quadCoordDiscrepancy A w ω * (c ^ 2 * (s : ℝ)) := by ring
    -- Apply Markov to `exp(talagrandF A ω / 4)` and `talagrand_convex_distance_mgf`:
    let target : ℝ := Real.exp (u ^ 2 / (4 * c ^ 2 * (s : ℝ)))
    have hmarkov :
        target * unifProb (fun ω => ¬ exc ω ∧ b + u ≤ X ω) ≤
          Finset.expect Finset.univ (fun ω => Real.exp (talagrandF A ω / 4)) := by
      calc
        target * unifProb (fun ω => ¬ exc ω ∧ b + u ≤ X ω)
            = Finset.expect Finset.univ (fun ω => target * if ¬ exc ω ∧ b + u ≤ X ω then 1 else 0) := by
              unfold unifProb
              rw [Finset.mul_expect]
              apply Finset.expect_congr rfl
              intro ω _
              by_cases h1 : exc ω <;> by_cases h2 : b + u ≤ X ω <;> simp [h1, h2]
        _ ≤ Finset.expect Finset.univ (fun ω => Real.exp (talagrandF A ω / 4)) := by
              apply Finset.expect_le_expect
              intro ω _
              split_ifs with h
              · rw [mul_one]
                unfold target
                apply Real.exp_le_exp.mpr
                have := hf_lo ω h.1 h.2
                have hdiv : u ^ 2 / (4 * c ^ 2 * (s : ℝ)) = (u ^ 2 / (c ^ 2 * (s : ℝ))) / 4 := by ring
                rw [hdiv]; linarith
              · rw [mul_zero]; exact le_of_lt (Real.exp_pos _)
    have hmgf := talagrand_convex_distance_mgf (Fintype.card ι) rfl A hA
    have hprobA : unifProb (fun ω => ¬ exc ω ∧ X ω ≤ b) =
        (A.card : ℝ) / (Fintype.card (Π i : ι, Ω i) : ℝ) := by
      exact unifProb_eq_card_filter_div (fun y => ¬ exc y ∧ X y ≤ b) inferInstance
    have hprod1 :
        target * (unifProb (fun ω => ¬ exc ω ∧ b + u ≤ X ω) *
          unifProb (fun ω => ¬ exc ω ∧ X ω ≤ b)) ≤ 1 := by
      have hA_ne : (A.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hA.card_pos)
      have hpi_ne : (Fintype.card (Π i : ι, Ω i) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt Fintype.card_pos)
      calc
        target * (unifProb (fun ω => ¬ exc ω ∧ b + u ≤ X ω) *
            unifProb (fun ω => ¬ exc ω ∧ X ω ≤ b))
            = (target * unifProb (fun ω => ¬ exc ω ∧ b + u ≤ X ω)) *
                ((A.card : ℝ) / (Fintype.card (Π i : ι, Ω i) : ℝ)) := by
              rw [hprobA]; ring
        _ ≤ ((Fintype.card (Π i : ι, Ω i) : ℝ) / (A.card : ℝ)) *
              ((A.card : ℝ) / (Fintype.card (Π i : ι, Ω i) : ℝ)) :=
              mul_le_mul_of_nonneg_right (le_trans hmarkov hmgf) (by positivity)
        _ = 1 := by field_simp [hA_ne, hpi_ne]
    calc
      unifProb (fun ω => ¬ exc ω ∧ b + u ≤ X ω) *
          unifProb (fun ω => ¬ exc ω ∧ X ω ≤ b)
          = 1 * (unifProb (fun ω => ¬ exc ω ∧ b + u ≤ X ω) *
              unifProb (fun ω => ¬ exc ω ∧ X ω ≤ b)) := (one_mul _).symm
      _ = (Real.exp (-(u ^ 2 / (4 * c ^ 2 * (s : ℝ)))) * target) *
            (unifProb (fun ω => ¬ exc ω ∧ b + u ≤ X ω) *
              unifProb (fun ω => ¬ exc ω ∧ X ω ≤ b)) := by
            unfold target; rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      _ = Real.exp (-(u ^ 2 / (4 * c ^ 2 * (s : ℝ)))) *
            (target * (unifProb (fun ω => ¬ exc ω ∧ b + u ≤ X ω) *
              unifProb (fun ω => ¬ exc ω ∧ X ω ≤ b))) := by ring
      _ ≤ Real.exp (-(u ^ 2 / (4 * c ^ 2 * (s : ℝ)))) * 1 :=
            mul_le_mul_of_nonneg_left hprod1 (le_of_lt (Real.exp_pos _))
      _ = Real.exp (-(u ^ 2 / (4 * c ^ 2 * (s : ℝ)))) := mul_one _
  · have hemp : A = ∅ := Finset.not_nonempty_iff_eq_empty.mp hA
    have hprob0 : unifProb (fun y => ¬ exc y ∧ X y ≤ b) = 0 := by
      rw [unifProb_eq_card_filter_div (fun y => ¬ exc y ∧ X y ≤ b) inferInstance]
      change (A.card : ℝ) / _ = 0
      rw [hemp]; simp
    rw [hprob0, mul_zero]
    exact le_of_lt (Real.exp_pos _)

/-- Existence of a sample-value median `b` of `X` on `Π i : ι, Ω i`. -/
private lemma exists_sample_median (X : (Π i : ι, Ω i) → ℝ) :
    ∃ b ∈ Finset.univ.image X,
      (1 : ℝ) / 2 ≤ unifProb (fun ω => X ω ≤ b) ∧
      (1 : ℝ) / 2 ≤ unifProb (fun ω => b ≤ X ω) := by
  let V : Finset ℝ := Finset.univ.image X
  have hV : V.Nonempty := Finset.univ_nonempty.image X
  let vmax : ℝ := V.max' hV
  have hvmax_prob : unifProb (fun ω => X ω ≤ vmax) = 1 := by
    rw [← unifProb_true (Ω := Ω)]
    apply unifProb_congr
    intro ω
    exact ⟨fun _ => trivial, fun _ => Finset.le_max' V (X ω) (Finset.mem_image_of_mem X (Finset.mem_univ ω))⟩
  let Vhalf : Finset ℝ := V.filter (fun v => (1 : ℝ) / 2 ≤ unifProb (fun ω => X ω ≤ v))
  have hVhalf : Vhalf.Nonempty :=
    ⟨vmax, Finset.mem_filter.mpr ⟨Finset.max'_mem V hV, by rw [hvmax_prob]; norm_num⟩⟩
  let b : ℝ := Vhalf.min' hVhalf
  have hb_mem : b ∈ Vhalf := Finset.min'_mem Vhalf hVhalf
  refine ⟨b, (Finset.mem_filter.mp hb_mem).1, (Finset.mem_filter.mp hb_mem).2, ?_⟩
  let Slt : Finset (Π i : ι, Ω i) := Finset.univ.filter (fun ω => X ω < b)
  by_cases hSlt : Slt.Nonempty
  · let Vlt : Finset ℝ := Slt.image X
    have hVlt : Vlt.Nonempty := hSlt.image X
    let v' : ℝ := Vlt.max' hVlt
    have hv'_mem : v' ∈ Vlt := Finset.max'_mem Vlt hVlt
    rcases Finset.mem_image.mp hv'_mem with ⟨ω', hω', hXω'_eq⟩
    have hv'_lt_b : v' < b := hXω'_eq ▸ (Finset.mem_filter.mp hω').2
    have hv'_in_V : v' ∈ V := hXω'_eq ▸ Finset.mem_image_of_mem X (Finset.mem_univ ω')
    have hv'_notin : v' ∉ Vhalf := by
      intro hmem
      exact not_le_of_gt hv'_lt_b (Finset.min'_le Vhalf v' hmem)
    have hprob_lt : unifProb (fun ω => X ω ≤ v') < (1 : ℝ) / 2 := by
      by_contra hge
      exact hv'_notin (Finset.mem_filter.mpr ⟨hv'_in_V, le_of_not_gt hge⟩)
    have heq_lt : unifProb (fun ω => ¬ b ≤ X ω) = unifProb (fun ω => X ω ≤ v') := by
      apply unifProb_congr
      intro ω
      rw [not_le]
      constructor
      · intro hlt
        exact Finset.le_max' Vlt (X ω)
          (Finset.mem_image_of_mem X (Finset.mem_filter.mpr ⟨Finset.mem_univ ω, hlt⟩))
      · intro hle
        exact lt_of_le_of_lt hle hv'_lt_b
    linarith [unifProb_add_compl (Ω := Ω) (fun ω => b ≤ X ω)]
  · have hall : ∀ ω, b ≤ X ω := by
      intro ω
      by_contra hnot
      exact hSlt ⟨ω, Finset.mem_filter.mpr ⟨Finset.mem_univ ω, lt_of_not_ge hnot⟩⟩
    have h1 : unifProb (fun ω => b ≤ X ω) = 1 := by
      rw [← unifProb_true (Ω := Ω)]
      exact unifProb_congr fun ω => ⟨fun _ => trivial, fun _ => hall ω⟩
    linarith

/-- Two-sided deviation bound around a median `b`: if `ℙ(exc) ≤ 1 / 4`, then for every `u > 0`,
`ℙ(|X - b| ≥ u) ≤ 8 * exp(- u² / (4 c² s)) + 2 * ℙ(exc)`. -/
private lemma unifProb_abs_sub_median_ge_le {X : (Π i : ι, Ω i) → ℝ}
    {exc : (Π i : ι, Ω i) → Prop} {s : ℕ} {c b u : ℝ}
    (hs : 0 < s) (hc : 0 < c) (hu : 0 < u)
    (hcert : HasUpwardCertificates X exc s c)
    (hexc : unifProb exc ≤ 1 / 4)
    (hb_le : (1 : ℝ) / 2 ≤ unifProb (fun ω => X ω ≤ b))
    (hb_ge : (1 : ℝ) / 2 ≤ unifProb (fun ω => b ≤ X ω)) :
    unifProb (fun ω => u ≤ |X ω - b|) ≤
      8 * Real.exp (-(u ^ 2 / (4 * c ^ 2 * (s : ℝ)))) + 2 * unifProb exc := by
  -- Lower bound `ℙ(¬ exc ∧ X ≤ b) ≥ 1 / 4` and `ℙ(¬ exc ∧ b ≤ X) ≥ 1 / 4`:
  have hlow1 : (1 : ℝ) / 4 ≤ unifProb (fun ω => ¬ exc ω ∧ X ω ≤ b) := by
    have hcov : unifProb (fun ω => X ω ≤ b) ≤
        unifProb exc + unifProb (fun ω => ¬ exc ω ∧ X ω ≤ b) := by
      calc
        unifProb (fun ω => X ω ≤ b)
            ≤ unifProb (fun ω => exc ω ∨ (¬ exc ω ∧ X ω ≤ b)) :=
              unifProb_mono fun ω h => by by_cases he : exc ω <;> [exact Or.inl he; exact Or.inr ⟨he, h⟩]
        _ ≤ unifProb exc + unifProb (fun ω => ¬ exc ω ∧ X ω ≤ b) := unifProb_or_le _ _
    linarith
  have hlow2 : (1 : ℝ) / 4 ≤ unifProb (fun ω => ¬ exc ω ∧ b ≤ X ω) := by
    have hcov : unifProb (fun ω => b ≤ X ω) ≤
        unifProb exc + unifProb (fun ω => ¬ exc ω ∧ b ≤ X ω) := by
      calc
        unifProb (fun ω => b ≤ X ω)
            ≤ unifProb (fun ω => exc ω ∨ (¬ exc ω ∧ b ≤ X ω)) :=
              unifProb_mono fun ω h => by by_cases he : exc ω <;> [exact Or.inl he; exact Or.inr ⟨he, h⟩]
        _ ≤ unifProb exc + unifProb (fun ω => ¬ exc ω ∧ b ≤ X ω) := unifProb_or_le _ _
    linarith
  -- Upper tail `b + u ≤ X ω`:
  have hprod_up := unifProb_upward_product_le (b := b) hs hc hu hcert
  have hup : unifProb (fun ω => ¬ exc ω ∧ b + u ≤ X ω) ≤
      4 * Real.exp (-(u ^ 2 / (4 * c ^ 2 * (s : ℝ)))) := by
    have := mul_le_mul_of_nonneg_left hlow1 (unifProb_nonneg (fun ω => ¬ exc ω ∧ b + u ≤ X ω))
    linarith
  -- Lower tail `X ω ≤ b - u` (applying `unifProb_upward_product_le` at `b' = b - u`):
  have hprod_dn := unifProb_upward_product_le (b := b - u) hs hc hu hcert
  have hsub_add : ∀ ω, (b - u) + u ≤ X ω ↔ b ≤ X ω := fun ω => by constructor <;> intro h <;> linarith
  have heq_dn : unifProb (fun ω => ¬ exc ω ∧ (b - u) + u ≤ X ω) =
      unifProb (fun ω => ¬ exc ω ∧ b ≤ X ω) :=
    unifProb_congr fun ω => and_congr_right fun _ => hsub_add ω
  rw [heq_dn] at hprod_dn
  have hdn : unifProb (fun ω => ¬ exc ω ∧ X ω ≤ b - u) ≤
      4 * Real.exp (-(u ^ 2 / (4 * c ^ 2 * (s : ℝ)))) := by
    have := mul_le_mul_of_nonneg_right hlow2 (unifProb_nonneg (fun ω => ¬ exc ω ∧ X ω ≤ b - u))
    linarith
  -- Union bound over `exc`, `¬ exc ∧ b + u ≤ X`, and `¬ exc ∧ X ≤ b - u`:
  calc
    unifProb (fun ω => u ≤ |X ω - b|)
        ≤ unifProb (fun ω => exc ω ∨ ((¬ exc ω ∧ b + u ≤ X ω) ∨ (¬ exc ω ∧ X ω ≤ b - u))) := by
          apply unifProb_mono
          intro ω h
          by_cases he : exc ω
          · exact Or.inl he
          · right
            rcases le_or_gt (b + u) (X ω) with h1 | h1
            · exact Or.inl ⟨he, h1⟩
            · right
              refine ⟨he, ?_⟩
              rcases le_or_gt (X ω) b with h2 | h2
              · rw [abs_of_nonpos (by linarith)] at h; linarith
              · rw [abs_of_pos (by linarith)] at h; linarith
    _ ≤ unifProb exc + (unifProb (fun ω => ¬ exc ω ∧ b + u ≤ X ω) +
          unifProb (fun ω => ¬ exc ω ∧ X ω ≤ b - u)) :=
          le_trans (unifProb_or_le _ _) (add_le_add_right (unifProb_or_le _ _) _)
    _ ≤ 8 * Real.exp (-(u ^ 2 / (4 * c ^ 2 * (s : ℝ)))) + 2 * unifProb exc := by
          linarith [unifProb_nonneg exc]

/-- **Bruhn–Joos / Talagrand Upward `(s, c)`-Certificate Concentration Inequality**
(`arXiv:2007.07874`, Theorem 2.2 / Theorem A.1):
for any `X : (Π i : ι, Ω i) → ℝ` with `0 ≤ X ω ≤ M` satisfying `HasUpwardCertificates X exc s c`,
`ℙ(exc) ≤ 1 / 4`, and median-to-mean slack
`M * (8 * exp(- t² / (64 c² s)) + 2 * ℙ(exc)) ≤ t / 4`,
we have
`ℙ(|X - 𝔼[X]| ≥ t) ≤ 8 * exp(- t² / (16 c² s)) + 2 * ℙ(exc)`. -/
theorem unifProb_abs_sub_expect_ge_le_of_upwardCertificates
    {X : (Π i : ι, Ω i) → ℝ} {exc : (Π i : ι, Ω i) → Prop}
    {s : ℕ} {c M t : ℝ}
    (hs : 0 < s) (hc : 0 < c) (ht : 0 < t)
    (hX_lo : ∀ ω, 0 ≤ X ω) (hX_hi : ∀ ω, X ω ≤ M)
    (hcert : HasUpwardCertificates X exc s c)
    (hexc : unifProb exc ≤ 1 / 4)
    (hslack : M * (8 * Real.exp (-(t ^ 2 / (64 * c ^ 2 * (s : ℝ)))) + 2 * unifProb exc) ≤ t / 4) :
    unifProb (fun ω => t ≤ |X ω - Finset.expect Finset.univ X|) ≤
      8 * Real.exp (-(t ^ 2 / (16 * c ^ 2 * (s : ℝ)))) + 2 * unifProb exc := by
  rcases exists_sample_median X with ⟨b, hbV, hb_le, hb_ge⟩
  rcases Finset.mem_image.mp hbV with ⟨ω_b, -, rfl⟩
  have hb_lo : 0 ≤ X ω_b := hX_lo ω_b
  have hb_hi : X ω_b ≤ M := hX_hi ω_b
  have hM_nn : 0 ≤ M := le_trans hb_lo hb_hi
  -- Bound `|𝔼[X] - b| ≤ t / 2` via single-threshold splitting at `t / 4`:
  have hpoint_mean : ∀ ω : Π i : ι, Ω i,
      |X ω - X ω_b| ≤ t / 4 + M * if t / 4 ≤ |X ω - X ω_b| then 1 else 0 := by
    intro ω
    split_ifs with h
    · have habs : |X ω - X ω_b| ≤ M := abs_sub_le_iff.mpr ⟨by linarith [hX_hi ω], by linarith [hX_lo ω]⟩
      linarith
    · rw [mul_zero, add_zero]
      exact le_of_lt (lt_of_not_ge h)
  have hmed_tail4 := unifProb_abs_sub_median_ge_le hs hc (by positivity : 0 < t / 4)
    hcert hexc hb_le hb_ge
  have hexp64 : (t / 4) ^ 2 / (4 * c ^ 2 * (s : ℝ)) = t ^ 2 / (64 * c ^ 2 * (s : ℝ)) := by ring
  rw [hexp64] at hmed_tail4
  have hmean_diff : |Finset.expect Finset.univ X - X ω_b| ≤ t / 2 := by
    calc
      |Finset.expect Finset.univ X - X ω_b|
          = |Finset.expect Finset.univ (fun ω => X ω - X ω_b)| := by
            rw [Finset.expect_sub_distrib, Fintype.expect_const]
      _ ≤ Finset.expect Finset.univ (fun ω => |X ω - X ω_b|) := Finset.abs_expect_le Finset.univ _
      _ ≤ Finset.expect Finset.univ (fun ω => t / 4 + M * if t / 4 ≤ |X ω - X ω_b| then 1 else 0) :=
            Finset.expect_le_expect (fun ω _ => hpoint_mean ω)
      _ = t / 4 + M * unifProb (fun ω => t / 4 ≤ |X ω - X ω_b|) := by
            rw [Finset.expect_add_distrib, Fintype.expect_const, ← Finset.mul_expect, expect_indicator]
      _ ≤ t / 4 + M * (8 * Real.exp (-(t ^ 2 / (64 * c ^ 2 * (s : ℝ)))) + 2 * unifProb exc) :=
            add_le_add_right (mul_le_mul_of_nonneg_left hmed_tail4 hM_nn) _
      _ ≤ t / 2 := by linarith
  -- Hence `t ≤ |X ω - 𝔼[X]| → t / 2 ≤ |X ω - b|`:
  have hmed_tail2 := unifProb_abs_sub_median_ge_le hs hc (by positivity : 0 < t / 2)
    hcert hexc hb_le hb_ge
  have hexp16 : (t / 2) ^ 2 / (4 * c ^ 2 * (s : ℝ)) = t ^ 2 / (16 * c ^ 2 * (s : ℝ)) := by ring
  rw [hexp16] at hmed_tail2
  refine le_trans (unifProb_mono fun ω h => ?_) hmed_tail2
  have htri : |X ω - Finset.expect Finset.univ X| ≤ |X ω - X ω_b| + |Finset.expect Finset.univ X - X ω_b| := by
    have : X ω - Finset.expect Finset.univ X = (X ω - X ω_b) - (Finset.expect Finset.univ X - X ω_b) := by ring
    rw [this]
    exact abs_sub _ _
  linarith

end UpwardCertificates

end TruthMines.Core.Combinatorics.ProbabilisticCombinatorics
