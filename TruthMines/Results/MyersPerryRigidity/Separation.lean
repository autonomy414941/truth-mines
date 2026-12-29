module
public import TruthMines.Results.MyersPerryRigidity.Continuation
public import TruthMines.Results.MyersPerryRigidity.ScalarCalculus
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Strict quadratic separation for the regular Carleman estimate.
A direct proof with two null directions and compactness, also when the
stationarity and level constraints are dependent. -/

@[expose] public noncomputable section
open TruthMines.Results.FiveDimDegenerateHawkingRigidity
open TruthMines.Results.FiveDimDegenerateHawkingRigidity.IKFive
open scoped ContDiff
open Set
namespace TruthMines.Results.MyersPerryRigidity


namespace Multiplier
namespace Separation

/-- Two null directions with opposite signs of the slope. Evaluating
the second form there cancels its mixed coefficient. -/
private theorem opposite {a b c g h d : ℝ} (hg : 0 < g) (hh : 0 < h)
    (hyp : ∀ t : ℝ, g + 2*d*t - h*t^2 = 0 → 0 < a + 2*b*t + c*t^2) :
    ∃ u : ℝ, 0 < a + u*g ∧ 0 < c + u*(-h) := by
  let s := Real.sqrt (d^2 + g*h)
  have hs : s^2 = d^2 + g*h := Real.sq_sqrt (by positivity)
  have hn : 0 ≤ s := Real.sqrt_nonneg _
  have hlt : d^2 < s^2 := by linarith [mul_pos hg hh]
  let p := (d+s)/h
  let n := (d-s)/h
  have hp : 0 < p := div_pos (by nlinarith) hh
  have hm : n < 0 := div_neg_of_neg_of_pos (by nlinarith) hh
  have hrp : g + 2*d*p - h*p^2 = 0 := by
    dsimp [p]
    field_simp
    nlinarith
  have hrn : g + 2*d*n - h*n^2 = 0 := by
    dsimp [n]
    field_simp
    nlinarith
  have hpn : p*n*h = -g := by
    dsimp [p,n]
    field_simp
    nlinarith
  have hpos : 0 < (p-n)*(a-p*n*c) := by
    rw [show (p-n)*(a-p*n*c) =
      -n*(a+2*b*p+c*p^2) + p*(a+2*b*n+c*n^2) by ring]
    exact add_pos (mul_pos (neg_pos.mpr hm) (hyp p hrp)) (mul_pos hp (hyp n hrn))
  have hmid := pos_of_mul_pos_right hpos (by linarith : 0 ≤ p-n)
  have hsum : 0 < a*h+c*g := by
    rw [show a*h+c*g = (a-p*n*c)*h by linear_combination c*hpn]
    exact mul_pos hmid hh
  refine ⟨(c/h-a/g)/2, ?_, ?_⟩ <;> field_simp <;> linarith

variable {A Q : Vec5 → ℝ}

/-- Quadratic expansion on every affine line. -/
def OnLines (f : Vec5 → ℝ) : Prop :=
  ∀ x y : Vec5, ∃ b : ℝ, ∀ t : ℝ,
    f (x + t • y) = f x + 2*b*t + f y*t^2

private theorem slopes (hA : OnLines A) (hQ : OnLines Q)
    (hs : ∀ (t : ℝ) x, Q (t • x) = t^2 * Q x)
    (hn : ∀ x, x ≠ 0 → Q x = 0 → 0 < A x)
    {x y : Vec5} (hx : 0 < Q x) (hy : Q y < 0) :
    ∃ u : ℝ, 0 < A x + u*Q x ∧ 0 < A y + u*Q y := by
  obtain ⟨b,hb⟩ := hA x y
  obtain ⟨d,hd⟩ := hQ x y
  have ho := opposite (a := A x) (b := b) (c := A y) (d := d) hx (neg_pos.mpr hy)
  simp only [neg_neg] at ho
  refine ho fun t ht => ?_
  rw [← hb]
  apply hn
  · intro hc
    have he : x = (-t) • y := by rw [neg_smul]; exact eq_neg_of_add_eq_zero_left hc
    rw [he,hs] at hx
    exact hx.not_ge (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hy.le)
  · rw [hd]
    linarith

private theorem grow {a q t u : ℝ} (ht : 0 < a+t*q) (h : t ≤ u) (hq : 0 ≤ q) :
    0 < a+u*q := ht.trans_le (by gcongr)

private theorem shrink {a q t u : ℝ} (ht : 0 < a+t*q) (h : u ≤ t) (hq : q ≤ 0) :
    0 < a+u*q := ht.trans_le (add_le_add le_rfl (mul_le_mul_of_nonpos_right h hq))

private theorem one {a q : ℝ} (hn : q = 0 → 0 < a) : ∃ t : ℝ, 0 < a + t*q := by
  by_cases h : q = 0
  · exact ⟨0, by simpa using hn h⟩
  exact ⟨(1-a)/q, by rw [div_mul_cancel₀ _ h]; linarith⟩

private theorem two (hA : OnLines A) (hQ : OnLines Q)
    (hs : ∀ (t : ℝ) x, Q (t • x) = t^2 * Q x)
    (hn : ∀ x, x ≠ 0 → Q x = 0 → 0 < A x)
    {x y : Vec5} (hx : x ≠ 0) (hy : y ≠ 0) :
    ∃ u : ℝ, 0 < A x + u*Q x ∧ 0 < A y + u*Q y := by
  obtain ⟨s,hsx⟩ := one (hn x hx)
  obtain ⟨t,hty⟩ := one (hn y hy)
  rcases lt_trichotomy (Q x) 0 with h | h | h
  · rcases le_or_gt (Q y) 0 with k | k
    · exact ⟨min s t, shrink hsx (min_le_left _ _) h.le, shrink hty (min_le_right _ _) k⟩
    · obtain ⟨u,hu,hv⟩ := slopes hA hQ hs hn k h
      exact ⟨u,hv,hu⟩
  · exact ⟨t, by simpa [h] using hn x hx h, hty⟩
  · rcases lt_or_ge (Q y) 0 with k | k
    · exact slopes hA hQ hs hn h k
    · exact ⟨max s t, grow hsx (le_max_left _ _) h.le, grow hty (le_max_right _ _) k⟩

variable {K : Set Vec5}

/-- A common value for a compact family of strict half-line conditions.
First take a finite set of witnesses covering pairs, then take its
smallest member satisfying all the increasing conditions. -/
private theorem select (hk : IsCompact K) (ha : Continuous A) (hq : Continuous Q)
    (hp : ∀ x ∈ K, ∀ y ∈ K, ∃ u : ℝ, 0 < A x + u*Q x ∧ 0 < A y + u*Q y) :
    ∃ u : ℝ, ∀ x ∈ K, 0 < A x + u*Q x := by
  classical
  by_cases he : K.Nonempty
  · let O := fun u : ℝ => {x | 0 < A x + u*Q x}
    have ho (u : ℝ) : IsOpen (O u) :=
      isOpen_lt continuous_const (ha.add (continuous_const.mul hq))
    have hc : K ×ˢ K ⊆ ⋃ u, O u ×ˢ O u := by
      rintro ⟨x,y⟩ ⟨hx,hy⟩
      obtain ⟨u,h₁,h₂⟩ := hp x hx y hy
      exact mem_iUnion.mpr ⟨u,h₁,h₂⟩
    obtain ⟨F,hF⟩ := (hk.prod hk).elim_finite_subcover _ (fun u => (ho u).prod (ho u)) hc
    have hf (x) (hx : x ∈ K) (y) (hy : y ∈ K) :
        ∃ u ∈ F, 0 < A x + u*Q x ∧ 0 < A y + u*Q y := by
      obtain ⟨u,hu⟩ := mem_iUnion.mp (hF (show (x,y) ∈ K ×ˢ K from ⟨hx,hy⟩))
      obtain ⟨huF,h₁,h₂⟩ := mem_iUnion.mp hu
      exact ⟨u,huF,h₁,h₂⟩
    obtain ⟨z,hz⟩ := he
    obtain ⟨v,hv,_⟩ := hf z hz z hz
    have hne : F.Nonempty := ⟨v,hv⟩
    let L := F.filter fun u => ∀ x ∈ K, 0 ≤ Q x → 0 < A x + u*Q x
    have hl : L.Nonempty := by
      refine ⟨F.max' hne, Finset.mem_filter.mpr ⟨F.max'_mem _, ?_⟩⟩
      intro x hx hq'
      obtain ⟨w,hw,h₁,_⟩ := hf x hx x hx
      exact grow h₁ (F.le_max' _ hw) hq'
    refine ⟨L.min' hl, fun x hx => ?_⟩
    rcases le_or_gt 0 (Q x) with h | h
    · exact (Finset.mem_filter.mp (L.min'_mem _)).2 x hx h
    let U := F.filter fun u => 0 < A x + u*Q x
    obtain ⟨w,hw,h₁,_⟩ := hf x hx x hx
    have hu : U.Nonempty := ⟨w, Finset.mem_filter.mpr ⟨hw,h₁⟩⟩
    have hu' := Finset.mem_filter.mp (U.max'_mem hu)
    have htop : U.max' hu ∈ L := by
      refine Finset.mem_filter.mpr ⟨hu'.1, ?_⟩
      intro y hy hy'
      obtain ⟨t,ht,h₁',h₂⟩ := hf x hx y hy
      exact grow h₂ (U.le_max' _ (Finset.mem_filter.mpr ⟨ht,h₁'⟩)) hy'
    exact shrink hu'.2 (L.min'_le _ htop) h.le
  · exact ⟨0,fun x hx => False.elim (he ⟨x,hx⟩)⟩

theorem OnLines.add {P : Vec5 → ℝ} (h : OnLines A) (k : OnLines P) (u : ℝ) :
    OnLines (fun x => A x + u*P x) := by
  intro x y
  obtain ⟨b,hb⟩ := h x y
  obtain ⟨d,hd⟩ := k x y
  exact ⟨b+u*d, fun t => by dsimp only; rw [hb,hd]; ring⟩

theorem OnLines.scale (h : OnLines A) (t : ℝ) (x : Vec5) : A (t • x) = t^2 * A x := by
  have ha : A 0 = 0 := by
    obtain ⟨b,hb⟩ := h 0 0
    have h₁ := hb 1
    have h₂ := hb (-1)
    simp only [smul_zero,add_zero] at h₁ h₂
    linarith
  obtain ⟨b,hb⟩ := h 0 x
  have h₁ := hb 1
  simp only [one_smul,zero_add,ha] at h₁
  specialize hb t
  rw [zero_add,ha,show b = 0 by linarith] at hb
  linarith

private theorem from_unit (h : OnLines A) (x : Vec5) (hx : x ≠ 0) (c : ℝ)
    (hb : c ≤ A (‖x‖⁻¹ • x)) : c * ‖x‖ ^ 2 ≤ A x := by
  rw [h.scale,inv_pow,← div_eq_inv_mul] at hb
  exact (le_div_iff₀ (pow_pos (norm_pos_iff.mpr hx) 2)).mp hb

/-- Strict Finsler separation with an additional nonnegative quadratic
penalty. There is no rank or signature condition on the constrained plane. -/
theorem separate {P : Vec5 → ℝ} (ha : Continuous A) (hq : Continuous Q)
    (hp : Continuous P) (la : OnLines A) (lq : OnLines Q) (lp : OnLines P)
    (hn : ∀ x, 0 ≤ P x) (h : ∀ x, x ≠ 0 → Q x = 0 → P x = 0 → 0 < A x) :
    ∃ t N c : ℝ, 0 < N ∧ 0 < c ∧
      ∀ x, c*‖x‖^2 ≤ A x + N*P x + t*Q x := by
  let S := Metric.sphere (0 : Vec5) 1
  have hk : IsCompact S := isCompact_sphere _ _
  have hs (x : Vec5) : x ∈ S ↔ ‖x‖ = 1 := by simp [S]
  have hz (x : Vec5) (hx : x ∈ S) : x ≠ 0 := by
    intro he
    simpa [he] using (hs x).mp hx
  have hu (x : Vec5) (hx : x ≠ 0) : ‖x‖⁻¹ • x ∈ S := by
    rw [hs,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)
  let Z := S ∩ {x | Q x = 0}
  have hkz : IsCompact Z := hk.inter_right (isClosed_eq hq continuous_const)
  obtain ⟨u,hu'⟩ := select hkz ha hp (by
    intro x hx y hy
    obtain ⟨v,hv⟩ := one (h x (hz x hx.1) hx.2)
    obtain ⟨w,hw⟩ := one (h y (hz y hy.1) hy.2)
    exact ⟨max v w, grow hv (le_max_left _ _) (hn x), grow hw (le_max_right _ _) (hn y)⟩)
  let N := max u 1
  have hn' : 0 < N := zero_lt_one.trans_le (le_max_right _ _)
  let B := fun x => A x + N*P x
  have hb : Continuous B := ha.add (continuous_const.mul hp)
  have lb : OnLines B := la.add lp N
  have hnull (x : Vec5) (hx : x ≠ 0) (hq' : Q x = 0) : 0 < B x := by
    have hmem : ‖x‖⁻¹ • x ∈ Z := ⟨hu x hx, by
      change Q _ = 0
      rw [lq.scale,hq',mul_zero]⟩
    have hb' : 0 < B (‖x‖⁻¹ • x) := grow (hu' _ hmem) (le_max_left _ _) (hn _)
    rw [lb.scale] at hb'
    exact pos_of_mul_pos_right hb' (sq_nonneg _)
  obtain ⟨t,ht⟩ := select hk hb hq
    (fun x hx y hy => two lb lq lq.scale hnull (hz x hx) (hz y hy))
  let D := fun x => B x + t*Q x
  have ld : OnLines D := lb.add lq t
  have hd : Continuous D := hb.add (continuous_const.mul hq)
  have he : S.Nonempty := ⟨‖basisVec5 0‖⁻¹ • basisVec5 0, hu _ (by
    intro hzero
    have bad := congrArg (fun v : Vec5 => v 0) hzero
    simp [basisVec5] at bad)⟩
  obtain ⟨z,hz',hmin⟩ := hk.exists_isMinOn he hd.continuousOn
  refine ⟨t,N,D z,hn',ht _ hz',fun x => ?_⟩
  change D z * ‖x‖^2 ≤ D x
  by_cases hx : x = 0
  · have hzero := ld.scale 0 x
    simp only [zero_smul,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,zero_mul] at hzero
    simp [hx,hzero]
  · exact from_unit ld x hx _ (hmin (hu x hx))

private theorem metric_lines (M : Matrix I I ℝ) : OnLines (quadForm5 M) := by
  intro x y
  refine ⟨(bilinForm5 M x y + bilinForm5 M y x)/2, fun t => ?_⟩
  unfold quadForm5 bilinForm5
  simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,Finset.mul_sum,
    Finset.sum_mul,Finset.sum_div,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

def tangentPenalty (m : Sym2Field5) (x X : Vec5) : ℝ :=
  (fderiv ℝ radius x X)^2 + (bilinForm5 (m x) X (basisVec5 0))^2

def radialHess (m : Sym2Field5) (x X : Vec5) : ℝ :=
  ∑ i, ∑ j, X i * X j * Hess m radius x i j

private theorem penalty_lines (m : Sym2Field5) (x : Vec5) :
    OnLines (tangentPenalty m x) := by
  let T := fun v => bilinForm5 (m x) v (basisVec5 0)
  intro u v
  have ht (t : ℝ) : T (u+t • v) = T u + t*T v := by
    unfold T bilinForm5
    simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  refine ⟨fderiv ℝ radius x u*fderiv ℝ radius x v + T u*T v, fun t => ?_⟩
  unfold tangentPenalty
  rw [map_add,map_smul,smul_eq_mul]
  unfold T at ht ⊢
  rw [ht]
  ring

private theorem hess_lines (m : Sym2Field5) (x : Vec5) :
    OnLines (fun X => -4*radialHess m x X) := by
  intro u v
  refine ⟨∑ i, ∑ j, -2*(u i*v j + v i*u j)*Hess m radius x i j, fun t => ?_⟩
  dsimp only [radialHess]
  simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,Finset.mul_sum,
    Finset.sum_mul,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- Positive regular multiplier at a strict level. For a stationary
gradient the time part of the penalty vanishes. Increasing β keeps the
bound, so its final choice can also make the cubic potential positive. -/
theorem regular {m : Sym2Field5} {x : Vec5} (h : strictLevel m x) :
    ∃ γ β c : ℝ, 0 < β ∧ 0 < c ∧ ∀ b : ℝ, β ≤ b → ∀ X : Vec5,
      c*‖X‖^2 ≤ -4*radialHess m x X + 2*γ*quadForm5 (m x) X + 4*b*tangentPenalty m x X := by
  have hn (v) : 0 ≤ tangentPenalty m x v := by unfold tangentPenalty; positivity
  have hp (v) (hv : v ≠ 0) (hq : quadForm5 (m x) v = 0) (he : tangentPenalty m x v = 0) :
      0 < -4*radialHess m x v := by
    unfold tangentPenalty at he
    have ht : bilinForm5 (m x) v (basisVec5 0) = 0 := by
      nlinarith [sq_nonneg (fderiv ℝ radius x v)]
    have hr : fderiv ℝ radius x v = 0 := by rw [ht] at he; nlinarith
    exact mul_pos_of_neg_of_neg (by norm_num) (h.2 v hv hq ht hr)
  obtain ⟨t,N,c,hN,hc,hb⟩ := separate (by unfold radialHess; fun_prop)
    (by unfold quadForm5 bilinForm5; fun_prop) (by unfold tangentPenalty bilinForm5; fun_prop)
    (hess_lines m x) (metric_lines (m x)) (penalty_lines m x) hn hp
  refine ⟨t/2,N/4,c,by positivity,hc,fun b hβ X => ?_⟩
  linarith [hb X, mul_le_mul_of_nonneg_right hβ (hn X)]

end Separation

end Multiplier

end TruthMines.Results.MyersPerryRigidity
