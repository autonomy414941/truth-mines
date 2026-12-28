module

public import TruthMines.Results.WeylBlackLens.AxisLimits
import Mathlib.Tactic.Ring

/-!
# The pole divisor holds on every interval, before and after changing frames
-/

@[expose] public section

namespace TruthMines.Results.WeylBlackLens

noncomputable section

open Set Filter Topology
open scoped Matrix Matrix.Norms.Frobenius
open Matrix
open TruthMines.Results.VacuumLens

section

open Polynomial

theorem End.disjoint_side (d : End) (S : Finset ℝ) (x : ℝ) :
    Disjoint (d.side S x) (d.other.side S x) := by
  apply Finset.disjoint_left.mpr
  intro z hz hy
  exact d.not_before z (before_trans (mem_side.mp hz).2 ((d.before_other _ _).mp (mem_side.mp hy).2))

theorem Numerators.transpose {T : Finset ℝ} {D : ℝ → ℝ} {F : ℝ → Mat}
    (h : Numerators T D F) : Numerators T D (fun x => (F x)ᵀ) :=
  fun a b => h b a

namespace Exterior
variable {w : Weyl} {c : Line} {e : Rods} {i : ℝ} {d : End}

def interval (c : Line) (e : Rods) (d : End) (z x : ℝ) :=
  c.incoming d (cuts e) z (d.height e.h x) * (-J) *
    (c.incoming d.other (cuts e) z (d.height e.h x))ᵀ

theorem interval_clear (h : Exterior w c e) (d : End) {z : ℝ} (hz : z ∉ cuts e)
    (a b : Fin 3) : Clears (d.cuts e) e.h (fun x => interval c e d z x a b) := by
  have h₁ := Numerators.walk d d.other h.horizon (d.side_subset (cuts e) z)
  have h₂ := Numerators.walk d d.other.other h.horizon (d.other.side_subset (cuts e) z)
  have ht := (h₁.mul_one (Numerators.constant _ (-J))).mul h₂.transpose
  obtain ⟨p,hp⟩ := ht a b
  refine ⟨p,fun x hx => ?_⟩
  have he := Numerators.total d e h.regular.origin x
  rw [← hp x hx,← he]
  have hs : Numerators.divisor d e.h (cuts e) x =
      Numerators.divisor d e.h (d.side (cuts e) z) x *
      Numerators.divisor d e.h (d.other.side (cuts e) z) x := by
    conv_lhs => rw [← d.side_union hz]
    exact Finset.prod_union (d.disjoint_side _ _)
  rw [hs]
  rfl

theorem local_rational (h : Exterior w c e) (hi : i ∈ d.cuts e) :
    ∃ F : ℝ → Mat, (∀ a b, Clears (d.cuts e) e.h (fun x => F x a b)) ∧
      ∀ᶠ x in 𝓝[>] i, F x = (c.beside d (d.height e.h i)).value w (d.height e.h x) := by
  let k := d.height e.h i
  have hg := (d.to_out e.h i).eventually (d.nearby ((d.locate _ _).mpr hi))
  obtain ⟨u,hu,h₁,h₂⟩ := hg.exists
  refine ⟨interval c e d (d.height e.h u),h.interval_clear d hu,?_⟩
  filter_upwards [hg,h.above_cut hi] with x hx ha
  have he := Line.from_either_end h.regular hx.1 d
  rw [ha.2.2.1] at he
  unfold interval
  rw [mul_neg,neg_mul,neg_eq_iff_eq_neg,← he]
  simp only [Line.incoming,h₁,h₂,hx.2.1,hx.2.2]

end Exterior

end

/-! ## Meromorphic continuation of the metric and potentials from one side -/

section

open Polynomial

variable {S : Finset ℝ} {h i : ℝ} {F : ℝ → Mat}

theorem clears_pair (hF : ∀ a b, Clears S h (fun x => F x a b)) (u v : Vec) :
    Clears S h (fun x => u ⬝ᵥ F x *ᵥ v) := by
  choose p hp using hF
  refine ⟨∑ a, ∑ b, C (u a) * p a b * C (v b),fun x hx => ?_⟩
  simp only [mulVec,dotProduct,Finset.mul_sum,eval_finsetSum,eval_mul,eval_C,← hp _ _ x hx]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

theorem Rod.column {j : Rod} {w : Weyl} {x : ℝ} (h : j.Regular w x) :
    j.value w x *ᵥ j.n = j.scale x • j.b x := by
  rw [value,add_mulVec,neg_mulVec,h.ker,neg_zero,zero_add,smul_mulVec,vecMulVec_mulVec,
    dotProduct_comm,h.dual.2,MulOpposite.op_one,one_smul]

theorem Rod.generator {j : Rod} {w : Weyl} {x : ℝ} (h : j.Regular w x) :
    j.n ⬝ᵥ j.value w x *ᵥ j.n = j.scale x := by
  rw [column h,dotProduct_smul,h.dual.2,smul_eq_mul,mul_one]

theorem Exterior.scale_clear {w : Weyl} {c : Line} {e : Rods} {d : End}
    (H : Exterior w c e) (hi : i ∈ d.cuts e) :
    ∃ f, Clears (d.cuts e) e.h f ∧
      ∀ᶠ x in 𝓝[>] i, f x = (c.beside d (d.height e.h i)).scale (d.height e.h x) := by
  obtain ⟨F,hF,hg⟩ := H.local_rational hi
  let j := c.beside d (d.height e.h i)
  refine ⟨_,clears_pair hF j.n j.n,?_⟩
  filter_upwards [hg,H.above_cut hi] with x hx hr
  rw [hx]
  exact Rod.generator hr.2.1

/-- A finite one-sided limit of a meromorphic representative yields
a one-sided derivative at the point, with no prior rate hypothesis. -/
theorem right_jet {f g : ℝ → ℝ} (hm : MeromorphicAt g i)
    (hg : f =ᶠ[𝓝[>] i] g) (ht : Tendsto f (𝓝[>] i) (𝓝 (f i))) :
    ∃ u, Tendsto (fun x => (x-i)⁻¹ * (f x-f i)) (𝓝[>] i) (𝓝 u) := by
  have hn := (tendsto_nhds_iff_meromorphicOrderAt_nonneg hm).mp
    ⟨_,from_right hm (ht.congr' hg)⟩
  obtain ⟨φ,hφ,he⟩ := hm.meromorphicOrderAt_nonneg_iff.mp hn
  have h' := hg.trans (he.filter_mono (nhdsGT_le_nhdsNE _))
  have ha : φ i = f i := tendsto_nhds_unique
    (hφ.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) (ht.congr' h')
  have hd := hasDerivAt_iff_tendsto_slope.mp hφ.differentiableAt.hasDerivAt
  refine ⟨_,(hd.mono_left (nhdsGT_le_nhdsNE _)).congr' ?_⟩
  filter_upwards [h'] with x hx
  rw [slope_def_field,ha,hx,div_eq_inv_mul]

end

/-! ## One-sided analyticity supplies the boundary jets at the junctions -/

namespace Exterior

variable {w : Weyl} {c : Line} {e : Rods} {i : ℝ} {d : End}

theorem column_pair (h : Exterior w c e) (hi : i ∈ d.cuts e)
    {F : ℝ → Mat} (hF : ∀ a b, Clears (d.cuts e) e.h (fun x => F x a b))
    (hg : ∀ᶠ x in 𝓝[>] i, F x = (c.beside d (d.height e.h i)).value w (d.height e.h x))
    (a : Fin 3) :
    let j := c.beside d (d.height e.h i)
    let b := fun x => (F x *ᵥ j.n) a / (j.n ⬝ᵥ F x *ᵥ j.n)
    MeromorphicAt b i ∧ (fun x => j.b (d.height e.h x) a) =ᶠ[𝓝[>] i] b := by
  intro j b
  constructor
  · have hm := mero_cleared (clears_pair hF (Pi.single a 1) j.n) i
    simp only [single_dotProduct,one_mul] at hm
    exact hm.fun_div (mero_cleared (clears_pair hF j.n j.n) i)
  · filter_upwards [hg,h.above_cut hi] with x hx hr
    have hn : j.scale (d.height e.h x) ≠ 0 :=
      left_ne_zero_of_mul_eq_one (Rod.scale_gap h.regular.vac hr.2.1)
    dsimp only [b,j]
    rw [hx,Rod.generator hr.2.1,Rod.column hr.2.1,Pi.smul_apply,smul_eq_mul,
      mul_div_cancel_left₀ _ hn]

theorem b_slope (h : Exterior w c e) (hi : i ∈ d.cuts e) :
    let j := c.beside d (d.height e.h i)
    ∃ v : Vec, Tendsto (fun x => (x-i)⁻¹ • (j.b (d.height e.h x) - j.b (d.height e.h i)))
      (𝓝[>] i) (𝓝 v) := by
  intro j
  obtain ⟨F,hF,hg⟩ := h.local_rational hi
  have ht := (h.regular.junction d _ ((d.locate e i).mpr hi)).2.tendsto.comp
    ((d.to_out e.h i).mono_right (d.germ_le _))
  have he (a : Fin 3) := right_jet (h.column_pair hi hF hg a).1
    (h.column_pair hi hF hg a).2 (tendsto_pi_nhds.mp ht a)
  choose v hv using he
  exact ⟨v,tendsto_pi_nhds.mpr hv⟩

theorem g_slope (h : Exterior w c e) (hi : i ∈ d.cuts e)
    (hc : ContinuousAt (fun z => w.g (0,z)) (d.height e.h i)) :
    ∃ M : Mat, Tendsto (fun x => (x-i)⁻¹ • (w.g (0,d.height e.h x) - w.g (0,d.height e.h i)))
      (𝓝[>] i) (𝓝 M) := by
  obtain ⟨F,hF,hg⟩ := h.local_rational hi
  let j := c.beside d (d.height e.h i)
  let f (x : ℝ) := j.n ⬝ᵥ F x *ᵥ j.n
  have hf : MeromorphicAt f i := mero_cleared (clears_pair hF j.n j.n) i
  have ht := hc.tendsto.comp ((d.to_out e.h i).mono_right (d.germ_le _))
  have he (a b : Fin 3) : ∃ u, Tendsto (fun x => (x-i)⁻¹ *
      (w.g (0,d.height e.h x) a b - w.g (0,d.height e.h i) a b)) (𝓝[>] i) (𝓝 u) := by
    obtain ⟨ha,h₁⟩ := h.column_pair hi hF hg a
    obtain ⟨hb,h₂⟩ := h.column_pair hi hF hg b
    have hm := (hf.fun_mul (ha.fun_mul hb)).fun_sub (mero_cleared (hF a b) i)
    apply right_jet hm _ (elem_limit ht a b)
    filter_upwards [h₁,h₂,hg,h.above_cut hi] with x hx hy hz hr
    dsimp only [Function.comp_apply,f,j]
    rw [← hx,← hy,hz,Rod.generator hr.2.1]
    simp only [Rod.value,Matrix.add_apply,Matrix.neg_apply,Matrix.smul_apply,smul_eq_mul,
      vecMulVec_apply]
    abel
  choose M hM using he
  have hcont : Continuous (fun m : Fin 3 → Fin 3 → ℝ => (Matrix.of m : Mat)) :=
    continuous_matrix fun a b => (continuous_apply b).comp (continuous_apply a)
  exact ⟨Matrix.of M,(hcont.tendsto M).comp
    (tendsto_pi_nhds.mpr fun a => tendsto_pi_nhds.mpr (hM a))⟩

end Exterior

end

end TruthMines.Results.WeylBlackLens
