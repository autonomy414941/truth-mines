module

public import TruthMines.Results.WeylBlackLens.Arcs
public import TruthMines.Results.WeylBlackLens.Reduction
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Flatness of the two real Belinski–Zakharov connections up to open rods
-/

@[expose] public section

namespace TruthMines.Results.WeylBlackLens

noncomputable section

open Set Filter Topology
open scoped Matrix Matrix.Norms.Frobenius
open TruthMines.Results.VacuumLens

set_option backward.isDefEq.respectTransparency false

section

theorem jet_apply (Y X : Mat) (q : Plane) : jet Y X q = q.1 • Y + q.2 • X := rfl

namespace Weyl

def angular (σ s t : ℝ) (U V : Mat) :=
  (2*(1-s)/(1+t^2)) • (t • U + σ • V)

def radial (σ r t : ℝ) (U V : Mat) :=
  (2*r)⁻¹ • (U - (σ*t) • V)

def a (w : Weyl) (k σ r s : ℝ) : Mat :=
  angular σ s (halfTan s) (w.U (arc k σ r s)) (w.V (arc k σ r s))

def b (w : Weyl) (k σ r s : ℝ) : Mat :=
  radial σ r (halfTan s) (w.U (arc k σ r s)) (w.V (arc k σ r s))

def da (w : Weyl) (k σ r s : ℝ) : Mat :=
  let q := arc k σ r s
  angular σ s (halfTan s)
    (jet (w.Uy q) (w.Ux q) (ray σ (halfTan s)))
    (jet (w.Vy q) (w.Vx q) (ray σ (halfTan s)))

theorem angular_radial_bracket (σ r s t : ℝ) (hr : 0 < r) (U V : Mat) :
    angular σ s t U V * radial σ r t U V - radial σ r t U V * angular σ s t U V =
      (-(σ*(1-s))/r) • (U * V - V * U) := by
  simp only [angular,radial,smul_mul_assoc,mul_smul_comm,mul_add,add_mul,mul_sub,sub_mul]
  have hn := (denominator t).ne'
  match_scalars <;> field_simp <;> ring

private theorem identity (σ r s t : ℝ) (hr : 0 < r) (hσ : σ = -1 ∨ σ = 1)
    (U V Uy Ux Vy Vx : Mat) (hd : Uy + Vx = 0)
    (hc : (2*r*t/(1+t^2)) • (Vy - Ux) = V + (U*V - V*U)) :
    (2*r)⁻¹ • (jet Uy Ux (tangent σ r s t) -
      ((σ*t) • jet Vy Vx (tangent σ r s t) + (σ*(-2*(1-s))) • V)) =
    angular σ s t (jet Uy Ux (ray σ t)) (jet Vy Vx (ray σ t)) +
      (angular σ s t U V * radial σ r t U V - radial σ r t U V * angular σ s t U V) := by
  rw [angular_radial_bracket σ r s t hr,eq_sub_of_add_eq' hc.symm]
  rw [eq_neg_of_add_eq_zero_right hd]
  have hn := (denominator t).ne'
  rcases hσ with rfl | rfl <;>
    simp only [angular,jet_apply,ray,tangent] <;>
    match_scalars <;> field_simp <;> ring

variable {S : Finset ℝ} {w : Weyl} {k σ r s : ℝ}

theorem a_rate (h : w.Vacuum S) (hs : smoothPoint S (arc k σ r s)) :
    HasDerivAt (fun x => w.a k σ x s) (w.da k σ r s) r := by
  have hu := (h.Ujet _ hs).comp_hasDerivAt r (arc_radial k σ r s)
  have hv := (h.Vjet _ hs).comp_hasDerivAt r (arc_radial k σ r s)
  exact ((hu.const_smul (halfTan s)).add (hv.const_smul σ)).const_smul (2*(1-s)/(1+(halfTan s)^2))

theorem b_rate (h : w.Vacuum S) (hr : 0 < r) (hs : s < 1)
    (hσ : σ = -1 ∨ σ = 1) (k : ℝ) :
    HasDerivAt (w.b k σ r) (w.da k σ r s +
      (w.a k σ r s * w.b k σ r s - w.b k σ r s * w.a k σ r s)) s := by
  have ho : 0 < (arc k σ r s).1 := arc_open hr hs.ne
  have hd : smoothPoint S (arc k σ r s) := ⟨ho.le,fun he => (ho.ne' he).elim⟩
  have hu := (h.Ujet _ hd).comp_hasDerivAt s (arc_angular k σ r s)
  have hv := (h.Vjet _ hd).comp_hasDerivAt s (arc_angular k σ r s)
  have he := identity σ r s (halfTan s) hr hσ _ _ _ _ _ _ (h.divergence _ ho) (h.current _ ho)
  unfold a b da
  dsimp only
  rw [← he]
  exact (hu.sub (((halfTan_rate s).const_mul σ).smul hv)).const_smul (2*r)⁻¹
end Weyl

end

/-! ## Regularity and boundedness in the angular coordinates -/

namespace Weyl
variable {ι : Type*} {l : Filter ι} {u v : ι → ℝ} {σ k r s : ℝ}
variable {w : Weyl} {S : Finset ℝ}

/-- The ordinary angular coefficient at a radius ending on an open interval. -/
theorem a_limit (h : w.Vacuum S) (hr : 0 < r) (hx : k+σ*r ∉ S)
    (hu : Tendsto u l (𝓝 r)) (hv : Tendsto v l (𝓝 s)) :
    Tendsto (fun q => w.a k σ (u q) (v q)) l (𝓝 (w.a k σ r s)) := by
  have hp := arc_limit k σ hu hv
  have ht := (halfTan_cont.tendsto _).comp hv
  have hh := ((hv.const_sub 1).const_mul 2).div ((ht.pow 2).const_add 1)
    (denominator _).ne'
  have hd := arc_regular hr hx s
  have hU := (h.Ujet _ hd).continuousAt.tendsto.comp hp
  have hV := (h.Vjet _ hd).continuousAt.tendsto.comp hp
  exact hh.smul ((ht.smul hU).add (tendsto_const_nhds.smul hV))

theorem b_limit (h : w.Vacuum S) (hr : 0 < r) (hx : k+σ*r ∉ S)
    (hu : Tendsto u l (𝓝 r)) (hv : Tendsto v l (𝓝 s)) :
    Tendsto (fun q => w.b k σ (u q) (v q)) l (𝓝 (w.b k σ r s)) := by
  have hp := arc_limit k σ hu hv
  have ht := (halfTan_cont.tendsto _).comp hv
  have hd := arc_regular hr hx s
  exact ((hu.const_mul 2).inv₀ (by positivity)).smul
    (((h.Ujet _ hd).continuousAt.tendsto.comp hp).sub
      ((ht.const_mul σ).smul ((h.Vjet _ hd).continuousAt.tendsto.comp hp)))

theorem da_limit (h : w.Vacuum S) (hr : 0 < r) (hx : k+σ*r ∉ S)
    (hu : Tendsto u l (𝓝 r)) (hv : Tendsto v l (𝓝 s)) :
    Tendsto (fun q => w.da k σ (u q) (v q)) l (𝓝 (w.da k σ r s)) := by
  have hp := arc_limit k σ hu hv
  have ht := (halfTan_cont.tendsto _).comp hv
  have hn := (denominator (halfTan s)).ne'
  have hy := (ht.const_mul 2).div ((ht.pow 2).const_add 1) hn
  have hx' := (((ht.pow 2).const_sub 1).const_mul σ).div ((ht.pow 2).const_add 1) hn
  have hh := ((hv.const_sub 1).const_mul 2).div ((ht.pow 2).const_add 1) hn
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h.regular _ (arc_regular hr hx s)
  simp only [da,angular,jet_apply,ray]
  exact hh.smul ((ht.smul ((hy.smul (h₁.tendsto.comp hp)).add
    (hx'.smul (h₂.tendsto.comp hp)))).add
    (tendsto_const_nhds.smul ((hy.smul (h₃.tendsto.comp hp)).add
      (hx'.smul (h₄.tendsto.comp hp)))))
end Weyl

/-! ## The vacuum transfer equation on a foliated half-plane -/

namespace Weyl

def A (w : Weyl) (k r s : ℝ) := pair (w.a k (-1) r s) (w.a k 1 r s)
def B (w : Weyl) (k r s : ℝ) := pair (w.b k (-1) r s) (w.b k 1 r s)
def D (w : Weyl) (k r s : ℝ) := pair (w.da k (-1) r s) (w.da k 1 r s)

def bad (S : Finset ℝ) (k : ℝ) := S.image (fun x => k-x) ∪ S.image (fun x => x-k)

variable {w : Weyl} {S : Finset ℝ} {k r : ℝ}

theorem regular_ends (h : r ∉ bad S k) : k + -1*r ∉ S ∧ k + 1*r ∉ S := by
  constructor
  · intro ha
    exact h (Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr ⟨_,ha,by ring⟩)))
  · intro ha
    exact h (Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨_,ha,by ring⟩)))

theorem A_limit (h : w.Vacuum S) (hr : 0 < r) (hx : r ∉ bad S k) (t : ℝ) :
    Tendsto (fun q : ℝ × ℝ => w.A k q.1 q.2) (𝓝 r ×ˢ 𝓝[Icc 0 1] t) (𝓝 (w.A k r t)) :=
  pair_limit (a_limit h hr (regular_ends hx).1 tendsto_fst (tendsto_snd.mono_right nhdsWithin_le_nhds))
    (a_limit h hr (regular_ends hx).2 tendsto_fst (tendsto_snd.mono_right nhdsWithin_le_nhds))

theorem dA (h : w.Vacuum S) (hr : 0 < r) (hx : r ∉ bad S k) (s : ℝ) :
    HasDerivAt (fun p => w.A k p s) (w.D k r s) r :=
  pair_rate (a_rate h (arc_regular hr (regular_ends hx).1 s))
    (a_rate h (arc_regular hr (regular_ends hx).2 s))

theorem dB (h : w.Vacuum S) (k : ℝ) (hr : 0 < r) {t : ℝ} (ht : t < 1) :
    HasDerivAt (w.B k r)
      (w.D k r t + (w.A k r t).comp (w.B k r t) - (w.B k r t).comp (w.A k r t)) t := by
  have hg := pair_rate (b_rate h hr ht (Or.inl rfl) k)
    (b_rate h hr ht (Or.inr rfl) k)
  rw [pair_curvature] at hg
  exact hg

theorem B_cont (h : w.Vacuum S) (hr : 0 < r) (hx : r ∉ bad S k) :
    ContinuousOn (w.B k r) (Icc 0 1) := by
  intro s _
  have ht : Tendsto id (𝓝[Icc 0 1] s) (𝓝 s) := tendsto_id.mono_left nhdsWithin_le_nhds
  exact pair_limit (b_limit h hr (regular_ends hx).1 tendsto_const_nhds ht)
    (b_limit h hr (regular_ends hx).2 tendsto_const_nhds ht)

theorem D_limit (h : w.Vacuum S) (hr : 0 < r) (hx : r ∉ bad S k) (t : ℝ) :
    Tendsto (fun q : ℝ × ℝ => w.D k q.1 q.2) (𝓝 r ×ˢ 𝓝[Icc 0 1] t) (𝓝 (w.D k r t)) :=
  pair_limit (da_limit h hr (regular_ends hx).1 tendsto_fst (tendsto_snd.mono_right nhdsWithin_le_nhds))
    (da_limit h hr (regular_ends hx).2 tendsto_fst (tendsto_snd.mono_right nhdsWithin_le_nhds))

theorem flat (h : w.Vacuum S) (hr : 0 < r) (hx : r ∉ bad S k) :
    Flow.Flat (w.A k) (w.B k) r 1 := by
  refine ⟨?_, B_cont h hr hx, fun t _ => A_limit h hr hx t,w.D k,?_,
    fun t _ => D_limit h hr hx t,fun t ht => (dB h k hr ht.2).hasDerivWithinAt⟩
  · intro t _
    have ht : Tendsto id (𝓝[Icc 0 1] t) (𝓝 t) := tendsto_id.mono_left nhdsWithin_le_nhds
    exact pair_limit (a_limit h hr (regular_ends hx).1 tendsto_const_nhds ht)
      (a_limit h hr (regular_ends hx).2 tendsto_const_nhds ht)
  · intro t _
    have hgood : ∀ᶠ p in 𝓝 r, p ∉ bad S k :=
      ((bad S k).finite_toSet.isClosed.isOpen_compl.eventually_mem hx)
    filter_upwards [tendsto_fst.eventually hgood, tendsto_fst.eventually (lt_mem_nhds hr)]
      with q hq hq'
    exact dA h hq' hq q.2

private theorem symmetric_rate {t : ℝ} {f : ℝ → Mat} {v : Mat}
    (h : HasDerivAt f (r⁻¹ • v) t) (hr : 0 < r)
    (he : ∀ᶠ x in 𝓝 t, (f x)ᵀ = f x) : vᵀ = v := by
  have hh := (tr_rate h).unique (h.congr_of_eventuallyEq he)
  rw [Matrix.transpose_smul] at hh
  exact smul_right_injective _ (inv_ne_zero hr.ne') hh

theorem initial (h : w.Vacuum S) (k : ℝ) (hr : 0 < r) :
    HasDerivAt (fun p => w.g (p,k)) (w.B k r 0 (w.g (r,k))) r := by
  have hd : HasFDerivAt w.g (jet (r⁻¹ • (w.U (r,k) * w.g (r,k)))
      (r⁻¹ • (w.V (r,k) * w.g (r,k)))) (r,k) := h.gram (r,k) hr
  have hu := hd.comp_hasDerivAt (f := fun r => (r,k)) r ((hasDerivAt_id' r).prodMk (hasDerivAt_const r k))
  have hv := hd.comp_hasDerivAt (f := fun k => (r,k)) k ((hasDerivAt_const k r).prodMk (hasDerivAt_id' k))
  simp only [jet_apply,one_smul,zero_smul,add_zero,zero_add] at hu hv
  have hU := symmetric_rate hu hr ((lt_mem_nhds hr : ∀ᶠ p in 𝓝 r, 0 < p).mono
    (fun p hp => h.symmetry (p,k) hp.le))
  have hV := symmetric_rate hv hr (.of_forall fun x => h.symmetry (r,x) hr.le)
  rw [Matrix.transpose_mul,h.symmetry (r,k) hr.le] at hU hV
  suffices he : w.B k r 0 (w.g (r,k)) = r⁻¹ • (w.U (r,k) * w.g (r,k)) by
    rw [he]; exact hu
  simp only [B,b,radial,pair_apply,equator,halfTan,sub_zero,one_pow,mul_one,
    Matrix.transpose_smul,Matrix.transpose_sub,smul_mul_assoc,mul_smul_comm,sub_mul,
    mul_sub,hU,hV]
  match_scalars <;> field_simp <;> ring

theorem bounded_side (h : w.AxisBound) (k σ : ℝ) {c d : ℝ}
    (hc : 0 < c) : ∃ K, ∀ r ∈ Icc c d, ‖w.b k σ r 1‖ ≤ K := by
  obtain ⟨M,hM⟩ := h (|k|+|σ| * d)
  refine ⟨(2*c)⁻¹ * |M|, fun r hr => ?_⟩
  have hr' := hc.trans_le hr.1
  have hh : |k+σ*r| ≤ |k|+|σ| * d := by
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_of_pos hr']
    exact add_le_add_right (mul_le_mul_of_nonneg_left hr.2 (abs_nonneg _)) _
  have hu := hM _ hh
  simp only [b,axisPoint,radial,halfTan,sub_self,show (0:ℝ)^2 = 0 by norm_num,
    mul_zero,zero_smul,sub_zero,norm_smul,Real.norm_eq_abs,abs_of_pos (show 0 < (2*r)⁻¹ by positivity)]
  exact mul_le_mul (one_div_le_one_div_of_le (by positivity : 0 < 2*c)
    (mul_le_mul_of_nonneg_left hr.1 (by norm_num)) |> (fun e => by simpa only [one_div] using e))
    (hu.trans (le_abs_self _)) (norm_nonneg _) (by positivity)

end Weyl

end

end TruthMines.Results.WeylBlackLens
