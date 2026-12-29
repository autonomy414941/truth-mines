module

public import TruthMines.Results.WeylBlackLens.Arcs
public import TruthMines.Results.WeylBlackLens.Statement
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Field limits along arbitrary approaches to infinity
-/

@[expose] public section

namespace TruthMines.Results.WeylBlackLens

noncomputable section

open Set Filter Topology
open scoped Matrix Matrix.Norms.Frobenius
open Matrix
open TruthMines.Results.VacuumLens

namespace Weyl.Asymptotic

variable {ι : Type*} {l : Filter ι} {w : Weyl} {p : ι → Plane} {r : ι → ℝ}
  {u v : ℝ}

theorem entries {M : ι → Mat} {A : Mat} (h : Tendsto M l (𝓝 A)) (i j : Fin 3) :
    Tendsto (fun z => M z i j) l (𝓝 (A i j)) :=
  tendsto_pi_nhds.mp (tendsto_pi_nhds.mp h i) j

theorem of_entries {M : ι → Mat} {A : Mat}
    (h : ∀ i j, Tendsto (fun z => M z i j) l (𝓝 (A i j))) : Tendsto M l (𝓝 A) :=
  tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr (h i)

/-- A path can use any asymptotically equivalent radial parameter. -/
theorem path (h : w.Asymptotic) (hr : Tendsto r l atTop)
    (hp : ∀ᶠ z in l, 0 ≤ (p z).1)
    (hy : Tendsto (fun z => (p z).1 / r z) l (𝓝 u))
    (hx : Tendsto (fun z => (p z).2 / r z) l (𝓝 v))
    (hu : 0 ≤ u) (he : u^2 + v^2 = 1) :
    Tendsto (fun z => metricScale (r z) (w.g (p z))) l
      (𝓝 (diagonal ![-1,(1-v)/2,(1+v)/2])) ∧
    Tendsto (fun z => currentScale (r z) (w.U (p z))) l
      (𝓝 (diagonal ![0,1+v,1-v])) ∧
    Tendsto (fun z => currentScale (r z) (w.V (p z))) l
      (𝓝 (diagonal ![0,-u,u])) := by
  let F := fun z => (r z,(p z).1/r z,(p z).2/r z)
  have ht : Tendsto F l (sector u v) := by
    refine hr.prodMk (tendsto_nhdsWithin_iff.mpr ⟨hy.prodMk_nhds hx,?_⟩)
    filter_upwards [hp,hr.eventually (eventually_gt_atTop 0)] with z hz h₁
    exact div_nonneg hz h₁.le
  have hl : ∀ᶠ z in l, location (F z) = p z := by
    filter_upwards [hr.eventually (eventually_gt_atTop 0)] with z hz
    simp [location,F,mul_div_cancel₀ _ hz.ne']
  obtain ⟨hg,hU,hV⟩ := h u v hu he
  refine ⟨(hg.comp ht).congr' ?_,(hU.comp ht).congr' ?_,(hV.comp ht).congr' ?_⟩ <;>
    filter_upwards [hl] with z hz <;> simp only [Function.comp_apply,hz] <;> rfl

theorem dilation (d : End) (t : ℝ) :
    dilate d.axis t = diagonal (fun i => if i = d.index then t else 1) := by
  ext i j
  by_cases hi : i = d.index <;> by_cases hj : j = d.index <;>
    simp [dilate,End.axis,End.unit,vecMulVec_apply,one_apply,
      diagonal_apply,hi,hj,Ne.symm]

theorem scale_current {M : ι → Mat} {A : Fin 3 → ℝ}
    (hr : Tendsto r l atTop)
    (h : Tendsto (fun z => currentScale (r z) (M z)) l (𝓝 (diagonal A)))
    (d : End) : Tendsto (fun z => scaled d.axis (r z) (M z)) l (𝓝 (diagonal A)) := by
  apply of_entries
  intro i j
  have h₁ := entries h i j
  simp only [scaled,dilation,mul_diagonal,diagonal_mul]
  by_cases hij : i = j
  · subst j
    simp only [currentScale,ne_eq,not_true_eq_false,false_and,ite_false] at h₁
    apply h₁.congr'
    filter_upwards [hr.eventually (eventually_gt_atTop 0)] with z hz
    split <;> simp [mul_comm _ (r z),hz.ne']
  have h₀ : d.index ≠ 0 := by cases d <;> decide
  simp only [currentScale,hij,ne_eq,not_false_eq_true,true_and,diagonal_apply_ne _ hij] at h₁ ⊢
  by_cases hj : j = d.index
  · subst j
    simpa [h₀,hij,mul_comm] using! h₁
  have h₂ : Tendsto (fun z => M z i j) l (𝓝 0) := by
    by_cases hj' : j = 0
    · simpa [hj'] using! h₁
    simp only [hj',not_false_eq_true,ite_true] at h₁
    apply (h₁.div_atTop hr).congr'
    filter_upwards [hr.eventually (eventually_gt_atTop 0)] with z hz
    exact mul_div_cancel_left₀ _ hz.ne'
  simp only [hj,ite_false,mul_one]
  split
  · simpa only [zero_mul] using! hr.inv_tendsto_atTop.mul h₂
  simpa only [one_mul] using! h₂

end Weyl.Asymptotic

/-! ## Asymptotic clocks and circle sizes from the metric -/

section

def flatGram : Mat := !![-1,0,0;0,1/2,0;0,0,1/2]

namespace Weyl.Asymptotic

variable {ι : Type*} {l : Filter ι} {w : Weyl} {p : ι → Plane} {r : ι → ℝ}
  {u v : ℝ}

private theorem equator (h : w.Asymptotic) (k : ℝ) :
    Tendsto (fun z => metricScale z (w.g (z,k))) atTop (𝓝 flatGram) := by
  have hy : Tendsto (fun r : ℝ => r / r) atTop (𝓝 1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
    exact (div_self hr.ne').symm
  have hx := (tendsto_const_nhds (x := k)).div_atTop tendsto_id
  have he : flatGram = diagonal ![(-1:ℝ),(1-0)/2,(1+0)/2] := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [flatGram]
  rw [he]
  exact (h.path (p := fun z => (z,k)) tendsto_id (eventually_ge_atTop 0)
    hy hx zero_le_one (by norm_num)).1

theorem metric (h : w.Asymptotic) (k : ℝ) : Tendsto (fun r => dilate End.left.axis r⁻¹ *
    w.g (r,k) * (dilate End.right.axis r⁻¹)ᵀ) atTop (𝓝 flatGram) := by
  apply of_entries
  intro i j
  have h₁ := entries (h.equator k) i j
  simp only [dilation,diagonal_transpose,mul_diagonal,diagonal_mul,End.index]
  by_cases he : i = j
  · subst j
    apply h₁.congr'
    filter_upwards with r
    fin_cases i <;> simp [metricScale,div_eq_mul_inv,mul_comm]
  have hf : flatGram i j = 0 := by
    fin_cases i <;> fin_cases j <;> first | rfl | exact False.elim (he rfl)
  rw [hf] at h₁ ⊢
  simp only [metricScale,he,false_and,ite_false] at h₁
  have hinv : Tendsto (fun r : ℝ => r⁻¹) atTop (𝓝 0) := tendsto_id.inv_tendsto_atTop
  by_cases hi : i = 2 <;> by_cases hj : j = 1 <;> simp only [hi,hj,ite_true,ite_false,
    one_mul,mul_one] at h₁ ⊢
  · simpa only [zero_mul] using! (hinv.mul h₁).mul hinv
  · simpa only [zero_mul] using! hinv.mul h₁
  · simpa only [zero_mul] using! h₁.mul hinv
  exact h₁

theorem axis (h : w.Asymptotic) (t : ℝ) (d : End) :
    Tendsto (fun x => w.g (0,d.height t x) 0 0) atTop (𝓝 (-1)) ∧
    Tendsto (fun x => w.g (0,d.height t x) 0 d.other.index) atTop (𝓝 0) ∧
    Tendsto (fun x => w.g (0,d.height t x) d.other.index d.other.index / x)
      atTop (𝓝 1) := by
  have hx : Tendsto (fun x => d.height t x / x) atTop (𝓝 d.sign) := by
    have he : Tendsto (fun x : ℝ => x / x) atTop (𝓝 1) := by
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
      exact (div_self hx.ne').symm
    cases d
    · simpa [End.height,End.sign,sub_div] using!
        ((tendsto_const_nhds (x := t)).div_atTop tendsto_id).sub he
    exact he
  have hg := (h.path (p := fun x => (0,d.height t x)) tendsto_id
    (Eventually.of_forall fun _ => le_rfl) (u := 0) (by simp) hx le_rfl
    (by cases d <;> norm_num [End.sign])).1
  have hc := entries hg 0 0
  have hb := entries hg 0 d.other.index
  have ha := entries hg d.other.index d.other.index
  cases d <;> constructor <;> try exact hc
  all_goals
    constructor
    · simpa [End.other,End.index,metricScale] using! hb
    · simpa [End.other,End.index,metricScale,End.sign] using! ha

end Weyl.Asymptotic

end

/-! ## The leading currents on translated arcs -/

namespace Weyl.Asymptotic

variable {ι : Type*} {l : Filter ι} {w : Weyl} {p : ι → Plane} {r : ι → ℝ}
  {u v : ℝ}

theorem ray_unit (d : End) (t : ℝ) : (ray d.sign t).1^2 + (ray d.sign t).2^2 = 1 := by
  have ht := denominator t
  cases d <;> simp only [ray,End.sign] <;> field_simp <;> ring

private theorem arc_ratio (d : End) (k s : ℝ) :
    let f (q : Plane) := arc k d.sign q.1 q.2
    let l := (atTop : Filter ℝ) ×ˢ 𝓝[Icc 0 1] s
    Tendsto (fun q => (f q).1/q.1) l (𝓝 (ray d.sign (halfTan s)).1) ∧
    Tendsto (fun q => (f q).2/q.1) l (𝓝 (ray d.sign (halfTan s)).2) := by
  let l := (atTop : Filter ℝ) ×ˢ 𝓝[Icc 0 1] s
  have hu : Tendsto Prod.fst l atTop := tendsto_fst
  have hv : Tendsto Prod.snd l (𝓝 s) := tendsto_snd.mono_right nhdsWithin_le_nhds
  have ht := (halfTan_cont.tendsto _).comp hv
  have hd := (ht.pow 2).const_add 1
  have hn := (denominator (halfTan s)).ne'
  dsimp only
  constructor
  · apply ((ht.const_mul 2).div hd hn).congr'
    filter_upwards [hu.eventually (eventually_gt_atTop 0)] with q hq
    change 0 < q.1 at hq
    simp only [Pi.div_apply,Function.comp_apply,arc]
    field_simp
  · have hx := ((tendsto_const_nhds (x := k)).div_atTop hu).add
      ((((ht.pow 2).const_sub 1).const_mul d.sign).div hd hn)
    rw [zero_add] at hx
    apply hx.congr'
    filter_upwards [hu.eventually (eventually_gt_atTop 0)] with q hq
    change 0 < q.1 at hq
    simp only [Pi.div_apply,Function.comp_apply,arc,add_div]
    field_simp

private theorem arc_limits (d : End) (t : ℝ) :
    diagonal ![(0:ℝ),1+(ray d.sign t).2,1-(ray d.sign t).2] =
        (2/(1+t^2)) • (t^2 • d.free + d.axis) ∧
      diagonal ![(0:ℝ),-(ray d.sign t).1,(ray d.sign t).1] =
        (d.sign*2*t/(1+t^2)) • (d.free - d.axis) := by
  have ht := (denominator t).ne'
  cases d <;> constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [End.sign,End.free,End.axis,End.other,End.unit,End.index,
      diagonal_apply,ray,vecMulVec_apply] <;> field_simp <;> ring

theorem currents (h : w.Asymptotic) (k : ℝ) (d : End) :
    w.leading k d.sign atTop d.axis
      (fun t => (2/(1+t^2)) • (t^2 • d.free + d.axis))
      (fun t => (d.sign*2*t/(1+t^2)) • (d.free - d.axis)) := by
  intro s _
  dsimp only
  obtain ⟨hy,hx⟩ := arc_ratio d k s
  let l := (atTop : Filter ℝ) ×ˢ 𝓝[Icc 0 1] s
  have hr : Tendsto Prod.fst l atTop := tendsto_fst
  have ha : ∀ᶠ z : Plane in l, 0 ≤ (arc k d.sign z.1 z.2).1 := by
    filter_upwards [hr.eventually (eventually_gt_atTop 0)] with z hz
    change 0 < z.1 at hz
    simp only [arc,halfTan]
    positivity
  have hn : 0 ≤ (ray d.sign (halfTan s)).1 := by unfold ray halfTan; dsimp; positivity
  obtain ⟨_,ha,hb⟩ := h.path hr ha hy hx hn (ray_unit d (halfTan s))
  rw [← (arc_limits d (halfTan s)).1,← (arc_limits d (halfTan s)).2]
  exact ⟨scale_current hr ha d,scale_current hr hb d⟩

end Weyl.Asymptotic

end

end TruthMines.Results.WeylBlackLens
