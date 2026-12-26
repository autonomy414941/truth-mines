import TruthMines.Results.KerrDeSitterKillingObstruction.Regularity
import TruthMines.Results.KerrDeSitterKillingObstruction.Margins
import TruthMines.PolynomialPegs.Miranda

/-! Poincaré–Miranda on a closed rectangle with either order of the vertical
faces. This file imports the existing cubical proof in PolynomialPegs. -/

noncomputable section
open Set Filter
open scoped Topology
namespace TruthMines.Results.KerrDeSitterKillingObstruction

private def between (a b x : ℝ) :=
  let z := max (-1) (min 1 x)
  ((1-z)*a+(1+z)*b)/2

private theorem between_mem {a b l u : ℝ} (ha : a ∈ Icc l u) (hb : b ∈ Icc l u)
    (x : ℝ) : between a b x ∈ Icc l u := by
  let z := max (-1) (min 1 x)
  have p : 0 ≤ 1-z := sub_nonneg.mpr (max_le (by norm_num) (min_le_left _ _))
  have q : 0 ≤ 1+z := by linarith only [show -1 ≤ z from le_max_left _ _]
  change ((1-z)*a+(1+z)*b)/2 ∈ Icc l u
  constructor
  · linarith only [mul_le_mul_of_nonneg_left ha.1 p,mul_le_mul_of_nonneg_left hb.1 q]
  · linarith only [mul_le_mul_of_nonneg_left ha.2 p,mul_le_mul_of_nonneg_left hb.2 q]

private theorem low (a b : ℝ) : between a b (-1) = a := by
  norm_num [between]

private theorem high (a b : ℝ) : between a b 1 = b := by
  norm_num [between]

theorem rectangle {a b c d l u v w : ℝ} {f g : ℝ × ℝ → ℝ}
    (a₀ : a ∈ Icc l u) (b₀ : b ∈ Icc l u) (c₀ : c ∈ Icc v w) (d₀ : d ∈ Icc v w)
    (cf : ContinuousOn f (Icc l u ×ˢ Icc v w)) (cg : ContinuousOn g (Icc l u ×ˢ Icc v w))
    (p : ∀ y ∈ Icc v w, 0 < f (a,y)) (n : ∀ y ∈ Icc v w, f (b,y) < 0)
    (s : ∀ x ∈ Icc l u, 0 < g (x,c)) (t : ∀ x ∈ Icc l u, g (x,d) < 0) :
    ∃ z ∈ Icc l u ×ˢ Icc v w, f z = 0 ∧ g z = 0 := by
  let h : (Fin 2 → ℝ) → ℝ × ℝ := fun y => (between a b (y 0),between c d (y 1))
  have ch : Continuous h := by unfold h between; fun_prop
  have m (y : Fin 2 → ℝ) : h y ∈ Icc l u ×ˢ Icc v w :=
    ⟨between_mem a₀ b₀ _,between_mem c₀ d₀ _⟩
  let F := fun y => ![f (h y),g (h y)]
  have C : Continuous F := by
    apply continuous_pi
    intro i
    fin_cases i
    · exact cf.comp_continuous ch m
    · exact cg.comp_continuous ch m
  have L (y : Fin 2 → ℝ) (_ : ∀ j, |y j| ≤ 1) (i : Fin 2) (hi : y i = -1) : 0 < F y i := by
    fin_cases i
    · change y 0 = -1 at hi
      simpa [F,h,hi,low] using p _ (between_mem c₀ d₀ (y 1))
    · change y 1 = -1 at hi
      simpa [F,h,hi,low] using s _ (between_mem a₀ b₀ (y 0))
  have R (y : Fin 2 → ℝ) (_ : ∀ j, |y j| ≤ 1) (i : Fin 2) (hi : y i = 1) : F y i < 0 := by
    fin_cases i
    · change y 0 = 1 at hi
      simpa [F,h,hi,high] using n _ (between_mem c₀ d₀ (y 1))
    · change y 1 = 1 at hi
      simpa [F,h,hi,high] using t _ (between_mem a₀ b₀ (y 0))
  obtain ⟨y,_,z⟩ := TruthMines.PolynomialPegs.box_zero F C L R
  exact ⟨h y,m y,z 0,z 1⟩


namespace Parameters

variable {b : Parameters} {l u r ω : ℝ}

private theorem trace_changes (h : b.Exterior l u) (hr : r ∈ Ioo l u)
    (ch : Changes (b.N ω) r) :
    Changes (fun t => square b ω ![t,0,0,0]) r := by
  have nh : ∀ᶠ t in 𝓝 r, t ∈ Ioo l u := Ioo_mem_nhds hr.1 hr.2
  have p (t) (ht : t ∈ Ioo l u) : 0 < b.Ξ^2*t^4 :=
    mul_pos (sq_pos_of_pos h.xi) (pow_pos (h.rad (Ioo_subset_Icc_self ht)) 4)
  constructor
  · apply (ch.1.and_eventually nh).mono
    rintro t ⟨a,m⟩
    simp only [h.equator_square m ω]
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg zero_lt_two a) (p t m)
  · apply (ch.2.and_eventually nh).mono
    rintro t ⟨a,m⟩
    simp only [h.equator_square m ω]
    exact div_pos (mul_pos zero_lt_two a) (p t m)

theorem stable (h : b.Exterior l u) (hr : r ∈ Ioo l u) (w : ω ≠ 0)
    (z : b.N ω r = 0) (ch : Changes (b.N ω) r) (v : b.H ω r ≠ 0) :
    Persistent b l u ω r := by
  intro U hu
  let F := square b ω ∘ meridian
  let G := wedge b ω ∘ meridian
  let Q := b.side ω ∘ meridian
  have m : (0:ℝ) ∈ Ioo (-1) 1 := by constructor <;> norm_num
  have a : Ioo l u ×ˢ Ioo (-1) 1 ∈ 𝓝 (r,(0:ℝ)) :=
    prod_mem_nhds (Ioo_mem_nhds hr.1 hr.2) (Ioo_mem_nhds m.1 m.2)
  have cq : ContinuousAt Q (r,0) :=
    (side_cont (p := meridian (r,0)) h hr m).comp meridian_cont.continuousAt
  have cm : ∀ᶠ t in 𝓝 r, ContinuousAt (fun y => F (t,y)) 0 := by
    filter_upwards [Ioo_mem_nhds hr.1 hr.2] with t ht
    have ct : ContinuousAt F (t,0) := (square_cont h ht m).comp meridian_cont.continuousAt
    exact ct.comp (f := fun y : ℝ => (t,y)) (by fun_prop)
  have fac : ∀ᶠ y in 𝓝 (r,(0:ℝ)), G y = y.2 * Q y := by
    filter_upwards [a] with y hy
    exact h.factor (p := meridian y) hy.1 hy.2 ω
  obtain ⟨i,j,s,sub,a,ha,c,hc,d,hd,e,he,ε,p,A,B,C,D⟩ :=
    margins (F := F) (G := G) (Q := Q) (inter_mem hu a) (side_nonzero h hr w z v)
      cq cm (trace_changes h hr ch) fac
  refine ⟨_,isCompact_Icc.prod isCompact_Icc,sub,ε,p,?_⟩
  intro f g cf cg diff
  have err (t y : ℝ) (ht : t ∈ Icc i j) (hy : y ∈ Icc (-s) s) :
      |f (t,y) - F (t,y)| < ε ∧ |g (t,y) - G (t,y)| < ε := diff _ ⟨ht,hy⟩
  refine rectangle ha hc hd he cf cg ?_ ?_ ?_ ?_
  · intro y hy
    linarith only [(abs_lt.mp (err a y ha hy).1).1,A y hy]
  · intro y hy
    linarith only [(abs_lt.mp (err c y hc hy).1).2,B y hy]
  · intro t ht
    linarith only [(abs_lt.mp (err t d ht hd).2).1,C t ht]
  · intro t ht
    linarith only [(abs_lt.mp (err t e ht he).2).2,D t ht]

end Parameters
end TruthMines.Results.KerrDeSitterKillingObstruction
