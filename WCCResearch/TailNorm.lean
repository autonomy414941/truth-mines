module
public import WCCResearch.TailCategory

/-!
# Tail distance equals the least uniform bound off compact sets
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency false

open Set Bundle Filter Topology
open scoped Topology Manifold ContDiff BoundedContinuousFunction
open TruthMines.Core.Geometry.Lorentzian
namespace TruthMines.Results.WeakCosmicCensorship

namespace Weighted

section Bound

variable {F : Type} [NormedAddCommGroup F]

theorem eventual_of_factor_lt {f : Space →ᵇ F} {ε : ℝ}
    (h : ‖(vanishing F).normedMk f‖ < ε) :
    ∃ c : ℝ, 0 ≤ c ∧ c < ε ∧ ∀ᶠ x in cocompact Space, ‖f x‖ ≤ c := by
  let q := (vanishing F).normedMk
  obtain ⟨g,hg,hle⟩ := QuotientAddGroup.exists_norm_mk_lt (q f) (sub_pos.mpr h)
  have hgf : q g = q f := hg
  have he : ‖g‖ < ε := by
    change ‖g‖ < ‖q f‖ + (ε - ‖q f‖) at hle
    linarith
  obtain ⟨c,hc,hc'⟩ := exists_between he
  refine ⟨c,(norm_nonneg g).trans hc.le,hc',?_⟩
  have ht := (factor_eq F f g).mp hgf.symm
  filter_upwards [Metric.tendsto_nhds.mp ht (c - ‖g‖) (sub_pos.mpr hc)] with x hx
  rw [dist_zero_right,BoundedContinuousFunction.sub_apply] at hx
  exact (norm_le_norm_sub_add (f x) (g x)).trans
    ((add_le_add hx.le (g.norm_coe_le_norm x)).trans (sub_add_cancel _ _).le)

variable [NormedSpace ℝ F]

theorem factor_le_of_eventual {f : Space →ᵇ F} {r : ℝ} (hr : 0 < r)
    (h : ∀ᶠ x in cocompact Space, ‖f x‖ ≤ r) :
    ‖(vanishing F).normedMk f‖ ≤ r := by
  let a := fun x => r / max r ‖f x‖
  have pos (x : Space) : 0 < max r ‖f x‖ := hr.trans_le (le_max_left _ _)
  have ha : Continuous a := continuous_const.div
    (continuous_const.max f.continuous.norm) fun x => (pos x).ne'
  have hle (x : Space) : ‖a x • f x‖ ≤ r := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (div_pos hr (pos x))]
    exact (mul_le_mul_of_nonneg_left (le_max_right r ‖f x‖)
      (div_pos hr (pos x)).le).trans (div_mul_cancel₀ _ (pos x).ne').le
  let g : Space →ᵇ F := BoundedContinuousFunction.mkOfBound
    ⟨fun x => a x • f x, ha.smul f.continuous⟩ (r+r)
    (fun x y => (dist_le_norm_add_norm ..).trans (add_le_add (hle x) (hle y)))
  have heq : (vanishing F).normedMk f = (vanishing F).normedMk g := by
    apply (factor_eq F f g).mpr
    apply Filter.EventuallyEq.tendsto
    filter_upwards [h] with x hx
    change f x - a x • f x = 0
    simp [a,max_eq_left hx,div_self hr.ne']
  rw [heq]
  exact QuotientAddGroup.norm_mk_le_norm.trans
    ((BoundedContinuousFunction.norm_le hr.le).mpr hle)

theorem factor_lt_iff {f g : Space →ᵇ F} {ε : ℝ} :
    dist ((vanishing F).normedMk f) ((vanishing F).normedMk g) < ε ↔
      ∃ c : ℝ, 0 ≤ c ∧ c < ε ∧ ∀ᶠ x in cocompact Space, dist (f x) (g x) ≤ c := by
  rw [dist_eq_norm,← map_sub]
  simp_rw [dist_eq_norm, ← BoundedContinuousFunction.sub_apply]
  refine ⟨eventual_of_factor_lt,?_⟩
  rintro ⟨c,hc,hce,h⟩
  obtain ⟨r,hr,hre⟩ := exists_between hce
  exact lt_of_le_of_lt (factor_le_of_eventual (hc.trans_lt hr)
    (h.mono fun x hx => hx.trans hr.le)) hre

end Bound

def JetBound (a b : Data) (i : ℕ) (x : Space) (c : ℝ) : Prop :=
  weight x ^ (1+i) * ‖iteratedFDeriv ℝ i (firstField a.datum - firstField b.datum) x‖ ≤ c ∧
  weight x ^ (2+i) * ‖iteratedFDeriv ℝ i (secondField a.datum - secondField b.datum) x‖ ≤ c

theorem jetBound_iff (a b : Data) (i : ℕ) (x : Space) (c : ℝ) :
    JetBound a b i x c ↔ dist ((jet a i).1 x) ((jet b i).1 x) ≤ c ∧
      dist ((jet a i).2 x) ((jet b i).2 x) ≤ c := by
  have eq : firstField a.datum - firstField b.datum = deviation a - deviation b := by
    unfold deviation
    abel
  unfold JetBound
  rw [jet_fst, jet_fst, jet_snd, jet_snd,
    dist_mul_J _ _ _ (pow_pos (weight_pos x) _), dist_mul_J _ _ _ (pow_pos (weight_pos x) _), eq,
    iteratedFDeriv_sub_apply ((deviation_smooth a).contDiffAt.of_le (by simp))
      ((deviation_smooth b).contDiffAt.of_le (by simp)),
    iteratedFDeriv_sub_apply ((second_smooth a.datum).contDiffAt.of_le (by simp))
      ((second_smooth b.datum).contDiffAt.of_le (by simp))]

theorem tail_lt_iff (a b : Data) (i : ℕ) (ε : ℝ) :
    dist (tailMap a i) (tailMap b i) < ε ↔
      ∃ c : ℝ, 0 ≤ c ∧ c < ε ∧ ∀ᶠ x in cocompact Space, JetBound a b i x c := by
  simp only [tailMap,Prod.dist_eq,max_lt_iff,factor_lt_iff,jetBound_iff]
  constructor
  · rintro ⟨⟨c,hc,he,h⟩,d,_,he',h'⟩
    refine ⟨max c d,hc.trans (le_max_left _ _),max_lt he he',?_⟩
    filter_upwards [h,h'] with x hx hx'
    exact ⟨hx.trans (le_max_left _ _),hx'.trans (le_max_right _ _)⟩
  · rintro ⟨c,hc,he,h⟩
    exact ⟨⟨c,hc,he,h.mono fun _ hx => hx.1⟩,c,hc,he,h.mono fun _ hx => hx.2⟩

def TailClose (a b : Data) (m : ℕ) (ε : ℝ) : Prop :=
  ∃ c : ℝ, 0 ≤ c ∧ c < ε ∧ ∀ᶠ x in cocompact Space, ∀ i ≤ m, JetBound a b i x c

theorem tailClose_iff (a b : Data) (m : ℕ) (ε : ℝ) :
    TailClose a b m ε ↔ ∀ i ≤ m, dist (tailMap a i) (tailMap b i) < ε := by
  simp_rw [tail_lt_iff]
  constructor
  · rintro ⟨c,hc,he,h⟩ i hi
    exact ⟨c,hc,he,h.mono fun _ hx => hx i hi⟩
  · intro h
    choose c hp he hc using fun i : Fin (m+1) => h i.val (Nat.le_of_lt_succ i.isLt)
    obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ c Finset.univ_nonempty
    refine ⟨c j,hp j,he j,?_⟩
    filter_upwards [eventually_all.mpr hc] with x hx
    intro i hi
    let k : Fin (m+1) := ⟨i,Nat.lt_succ_of_le hi⟩
    exact ⟨(hx k).1.trans (hj k (Finset.mem_univ _)),(hx k).2.trans (hj k (Finset.mem_univ _))⟩


end Weighted
end TruthMines.Results.WeakCosmicCensorship
