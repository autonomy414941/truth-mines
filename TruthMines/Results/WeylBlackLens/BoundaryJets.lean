module

public import TruthMines.Results.WeylBlackLens.EndPotentials
public import TruthMines.Results.WeylBlackLens.Kernel
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# The first derivatives restricted to the kernel and its complement
-/

@[expose] public section

namespace TruthMines.Results.WeylBlackLens

noncomputable section

open Set Filter Topology
open scoped Matrix Matrix.Norms.Frobenius
open Matrix
open TruthMines.Results.VacuumLens

set_option backward.isDefEq.respectTransparency false

namespace Rod

variable {j : Rod} {w : Weyl} {S : Finset ℝ} {k : ℝ}

open Weyl
namespace Open

def Nearby (j : Rod) (w : Weyl) (S : Finset ℝ) (k : ℝ) :=
  ∀ᶠ x in 𝓝 k, j.Open w S x

theorem Nearby.atPoint (h : Nearby j w S k) : j.Open w S k := h.self_of_nhds

theorem Nearby.Vx (h : Nearby j w S k) : w.Vx (0,k) = 0 := by
  have hg : HasDerivAt (fun x => ((0:ℝ),x)) (0,1) k :=
    (hasDerivAt_const k _).prodMk (hasDerivAt_id' k)
  have hv := (h.atPoint.vac.Vjet _ h.atPoint.point).comp_hasDerivAt k hg
  rw [show ∀ a b : Mat, jet a b (0,1) = b from fun _ _ => by simp [jet]] at hv
  apply hv.unique
  apply (hasDerivAt_const _ _).congr_of_eventuallyEq
  exact h.mono fun _ hx => hx.tangent

theorem Nearby.Ux (h : Nearby j w S k) : w.Ux (0,k) * j.proj = w.Ux (0,k) := by
  have hg : HasDerivAt (fun x => ((0:ℝ),x)) (0,1) k :=
    (hasDerivAt_const k _).prodMk (hasDerivAt_id' k)
  have hu := (h.atPoint.vac.Ujet _ h.atPoint.point).comp_hasDerivAt k hg
  rw [show ∀ a b : Mat, jet a b (0,1) = b from fun _ _ => by simp [jet]] at hu
  apply (hu.mul_const j.proj).unique
  exact hu.congr_of_eventuallyEq (h.mono fun _ hx => hx.radial.1)

theorem Nearby.Uy (h : Nearby j w S k) : w.Uy (0,k) = 0 := by
  have hl := approach_limit k 0
  obtain ⟨hy,_,_,hx⟩ := h.atPoint.vac.regular _ h.atPoint.point
  have he := (hy.tendsto.comp hl).add (hx.tendsto.comp hl)
  rw [h.Vx,add_zero] at he
  apply tendsto_nhds_unique he
  apply tendsto_const_nhds.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (h.atPoint.vac.divergence (approach k 0 t) ht).symm

theorem normal (f : Plane → Mat) {Y X : Mat}
    (hf : HasFDerivAt f (jet Y X) (0,k)) :
    Tendsto (fun r : ℝ => r⁻¹ • (f (approach k 0 r) - f (0,k))) (𝓝[>] 0) (𝓝 Y) := by
  have hd := hf.comp_hasDerivAt (0:ℝ) (show
    HasDerivAt (fun r => (r,k)) (1,0) 0 from (hasDerivAt_id' _).prodMk (hasDerivAt_const _ _))
  rw [show jet Y X (1,0) = Y by simp [jet]] at hd
  apply (hd.tendsto_slope.mono_left (nhdsGT_le_nhdsNE _)).congr
  intro r
  simp [slope,approach]

theorem transverse_commutator (h : j.Open w S k) :
    w.Vy (0,k) - w.Ux (0,k) = w.Vy (0,k) +
      (w.U (0,k)*w.Vy (0,k) - w.Vy (0,k)*w.U (0,k)) := by
  have hl := approach_limit k 0
  have hv := normal w.V (h.vac.Vjet _ h.point)
  simp only [h.tangent,sub_zero] at hv
  have hu := (h.vac.Ujet _ h.point).continuousAt.tendsto.comp hl
  obtain ⟨_,hx,hy,_⟩ := h.vac.regular _ h.point
  have he := (hy.tendsto.comp hl).sub (hx.tendsto.comp hl)
  apply tendsto_nhds_unique he
  apply (hv.add ((hu.mul hv).sub (hv.mul hu))).congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [mul_smul_comm,smul_mul_assoc,← smul_sub,← smul_add]
  exact (inv_smul_eq_iff₀ (mem_Ioi.mp ht).ne').mpr (h.vac.current (approach k 0 t) ht).symm

theorem Nearby.Vy (h : Nearby j w S k) :
    j.proj * w.Vy (0,k) * j.proj = j.proj * w.Vy (0,k) := by
  have he := congrArg (fun M => M * j.proj) h.atPoint.transverse_commutator
  simp only [sub_mul,add_mul,mul_assoc,h.Ux,h.atPoint.radial.1] at he
  have hh : w.U (0,k) * (w.Vy (0,k)*j.proj) = w.U (0,k) * w.Vy (0,k) := by
    have hh := h.atPoint.transverse_commutator
    rw [sub_eq_add_neg,add_right_inj] at hh he
    exact sub_left_inj.mp (he.symm.trans hh)
  have ht := congrArg (fun M => j.proj * M) hh
  rw [← mul_assoc,← mul_assoc j.proj,h.atPoint.radial.2,smul_mul_assoc,smul_mul_assoc,
    ← mul_assoc j.proj] at ht
  exact (smul_right_injective _ (by norm_num : (2:ℝ) ≠ 0)) ht

end Open

end Rod

/-! ## The transverse mixed terms are sublinear in radius -/

namespace Rod.Open

open Weyl
variable {j : Rod} {w : Weyl} {S : Finset ℝ} {k : ℝ}

/-- F(t)=t² P g(1/t,k) has derivative
−t P(U(1/t,k)−U(0,k))g(1/t,k), which tends to zero. -/
theorem rate_rescaled (h : j.Open w S k) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s => s^2 • (j.proj * w.g (s⁻¹,k)))
      (-(j.proj * (t • (w.U (t⁻¹,k)-w.U (0,k))) * w.g (t⁻¹,k))) t := by
  have hh : HasDerivAt (fun s : ℝ => (s⁻¹,k)) (-(t^2)⁻¹,0) t :=
    (hasDerivAt_inv ht.ne').prodMk (hasDerivAt_const _ _)
  have hd := (h.vac.gram (t⁻¹,k) (inv_pos.mpr ht)).comp_hasDerivAt t hh
  have he := ((hasDerivAt_id' t).pow 2).smul (hd.const_mul j.proj)
  have hj (u v : Mat) : jet u v (-(t^2)⁻¹,0) = (-(t^2)⁻¹) • u + (0:ℝ) • v := rfl
  rw [hj,zero_smul,add_zero] at he
  have heq : -(j.proj * (t • (w.U (t⁻¹,k)-w.U (0,k))) * w.g (t⁻¹,k)) =
      t^2 • (j.proj * ((-(t^2)⁻¹) • t • (w.U (t⁻¹,k) * w.g (t⁻¹,k)))) +
        ((2:ℕ) * t^(2-1:ℕ)*1:ℝ) • (j.proj * w.g (t⁻¹,k)) := by
    rw [mul_smul_comm,mul_sub,h.radial.2]
    simp only [smul_mul_assoc,sub_mul,mul_assoc,mul_smul_comm]
    match_scalars <;> norm_num <;> field_simp
  rw [heq]
  simpa only [inv_inv,Function.comp_apply] using! he

theorem Nearby.mixed (h : Nearby j w S k) :
    Tendsto (fun r : ℝ => r⁻¹ • (j.proj * w.g (r,k))) (𝓝[>] 0) (𝓝 0) := by
  have ht := normal w.U (h.atPoint.vac.Ujet _ h.atPoint.point)
  rw [h.Uy] at ht
  have hg := h.atPoint.continuous.tendsto.comp (approach_limit k 0)
  have he := (((ht.const_mul j.proj).mul hg).neg).comp tendsto_inv_atTop_nhdsGT_zero
  simp only [Function.comp_def,approach,mul_zero,add_zero,inv_inv,zero_mul,neg_zero] at he
  have hl := (small_of_small_rate ((eventually_gt_atTop 0).mono fun t ht =>
    h.atPoint.rate_rescaled ht) he).comp
    tendsto_inv_nhdsGT_zero
  apply hl.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  have : 0 < r := hr
  simp only [Function.comp_apply,inv_inv,smul_smul]
  congr 1
  field_simp

end Rod.Open

/-! ## Differentiated currents on shrinking half arcs -/

theorem scaled_split {P M M₀ : Mat} {r : ℝ} (hr : 0 < r) (hp : M₀ * P = M₀) :
    scaled P r M = (1-P) * M * dilate P r + P * M * P +
      P * (r⁻¹ • (M-M₀)) * (1-P) := by
  simp only [scaled,dilate,add_mul,mul_add,sub_mul,mul_sub,one_mul,mul_one,
    smul_mul_assoc,mul_smul_comm,mul_assoc,hp]
  match_scalars <;> field_simp <;> ring

theorem scaled_approach {P : Mat} {f : Plane → Mat} {s k σ : ℝ}
    {L : Plane →L[ℝ] Mat} (hd : HasFDerivAt f L (0,k))
    (hp : f (0,k) * P = f (0,k)) (hL : ∀ v, P * L v * P = P * L v) :
    Tendsto (fun q : Plane => scaled P q.1 (f (arc k σ q.1 q.2)))
      (𝓝[>] 0 ×ˢ 𝓝[Icc 0 1] s) (𝓝 (P * f (0,k))) := by
  let l := 𝓝[>] (0:ℝ) ×ˢ 𝓝[Icc 0 1] s
  let p (q : Plane) := arc k σ q.1 q.2
  have hs : Tendsto Prod.snd l (𝓝 s) :=
    tendsto_snd.mono_right nhdsWithin_le_nhds
  have hr : Tendsto Prod.fst l (𝓝 (0:ℝ)) :=
    tendsto_fst.mono_right nhdsWithin_le_nhds
  have ht : ∀ᶠ q : Plane in l, 0 < q.1 :=
    (show Tendsto Prod.fst l (𝓝[>] (0:ℝ)) from tendsto_fst).eventually self_mem_nhdsWithin
  have ha : Tendsto p l (𝓝 (0,k)) := by simpa [arc] using! arc_limit k σ hr hs
  have hz : Tendsto (fun q => p q - (0,k)) l (𝓝 0) := by simpa using! ha.sub_const (0,k)
  have hb : Tendsto (fun q : Plane => q.1⁻¹ • (p q - (0,k))) l
      (𝓝 (ray σ (halfTan s))) := by
    have hh := (halfTan_cont.tendsto _).comp hs
    have h₁ := ((hh.const_mul 2).div ((hh.pow 2).const_add 1) (denominator _).ne')
    have h₂ := (((hh.pow 2).const_sub 1).const_mul σ).div ((hh.pow 2).const_add 1)
      (denominator _).ne'
    apply (h₁.prodMk_nhds h₂).congr'
    filter_upwards [ht] with q hq
    ext <;> simp [p,arc] <;> field_simp
  have hf := (hd.hasFDerivWithinAt (s := univ)).lim hz
    (Eventually.of_forall fun _ => mem_univ _) hb
  simp only [add_sub_cancel] at hf
  have hu := hd.continuousAt.tendsto.comp ha
  have hv : Tendsto (fun q : Plane => dilate P q.1) l (𝓝 (1-P)) := by
    simpa [dilate,sub_eq_add_neg] using! ((hr.sub_const 1).smul_const P).const_add (1:Mat)
  have he := ((((hu.const_mul (1-P)).mul hv).add
    ((hu.const_mul P).mul_const P)).add ((hf.const_mul P).mul_const (1-P)))
  rw [mul_assoc (1-P),mul_sub _ 1 P,mul_one,hp,sub_self,mul_zero,zero_add,
    mul_assoc P,hp,mul_sub,mul_one,hL,sub_self,add_zero] at he
  apply he.congr'
  filter_upwards [ht] with q hq
  exact (scaled_split hq hp).symm

namespace Rod.Open

variable {j : Rod} {w : Weyl} {S : Finset ℝ} {k : ℝ}

theorem Nearby.currents (h : Nearby j w S k) (d : End) :
    w.leading k d.sign (𝓝[>] 0) j.proj (fun _ => (2:ℝ) • j.proj) (fun _ => 0) := by
  intro s _
  constructor
  · rw [← h.atPoint.radial.2]
    apply scaled_approach (h.atPoint.vac.Ujet _ h.atPoint.point) h.atPoint.radial.1
    rintro ⟨a,b⟩
    change j.proj * (a • _ + b • _) * j.proj = j.proj * (a • _ + b • _)
    rw [h.Uy,smul_zero,zero_add,mul_assoc,smul_mul_assoc,h.Ux]
  · have he := h.atPoint.tangent
    rw [← mul_zero j.proj,← he]
    apply scaled_approach (h.atPoint.vac.Vjet _ h.atPoint.point) (by rw [he,zero_mul])
    rintro ⟨a,b⟩
    change j.proj * (a • _ + b • _) * j.proj = j.proj * (a • _ + b • _)
    rw [h.Vx,smul_zero,add_zero,mul_smul_comm,smul_mul_assoc,h.Vy]

end Rod.Open

end

end TruthMines.Results.WeylBlackLens
