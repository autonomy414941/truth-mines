module

public import TruthMines.Results.WeylBlackLens.Flatness
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Removing the singular part of the angular connection
-/

@[expose] public section

namespace TruthMines.Results.WeylBlackLens

noncomputable section

open Set Filter Topology
open scoped Matrix Matrix.Norms.Frobenius
open Matrix
open TruthMines.Results.VacuumLens

namespace Collar

def Q (m : Collar) (k : ℝ) (q : Plane) := 1 + k⁻¹ • m.W q
def P (m : Collar) (k : ℝ) (q : Plane) := 1 - k⁻¹ • m.W q

/-- The remainder after subtracting the derivative of the nilpotent gauge. -/
def remainder (m : Collar) (w : Weyl) (k σ r s : ℝ) :=
  let q := arc k σ r s
  let t := halfTan s
  (2*(1-s)/(1+t^2)) •
    (t • (w.U q - (2:ℝ) • m.Wx q) + σ • (w.V q + (2:ℝ) • m.Wy q) +
      ((1+t^2)/r + 2*σ/k) • (q.1 • m.Wx q) - (2*σ/k) • (q.2 • m.Wy q))

def corrected (m : Collar) (w : Weyl) (k σ r s : ℝ) :=
  let q := arc k σ r s
  m.Q k q * m.remainder w k σ r s * m.P k q

variable {m : Collar} {w : Weyl} {q : Plane} {k σ r s : ℝ}

theorem QP (h : m.Regular w) (k : ℝ) (hq : 0 ≤ q.1) : m.Q k q * m.P k q = 1 := by
  simp only [Q,P,add_mul,mul_sub,one_mul,mul_one,smul_mul_assoc,mul_smul_comm,h.square q hq]
  module

theorem PQ (h : m.Regular w) (k : ℝ) (hq : 0 ≤ q.1) : m.P k q * m.Q k q = 1 := by
  simp only [Q,P,sub_mul,mul_add,one_mul,mul_one,smul_mul_assoc,mul_smul_comm,h.square q hq]
  module

theorem split_arc (m : Collar) (w : Weyl) (hr : 0 < r) (hk : k ≠ 0)
    (hσ : σ = -1 ∨ σ = 1) (s : ℝ) :
    m.remainder w k σ r s = w.a k σ r s +
      k⁻¹ • jet (m.Wy (arc k σ r s)) (m.Wx (arc k σ r s)) (tangent σ r s (halfTan s)) := by
  have hd := (denominator (halfTan s)).ne'
  rcases hσ with rfl|rfl <;>
    simp only [remainder,Weyl.a,Weyl.angular,arc,jet_apply,tangent] <;>
    match_scalars <;> field_simp <;> ring

/-- Undoing the gauge transforms a solution of the bounded equation
back into a solution of the original equation along the open arc. -/
theorem P_rate (h : m.Regular w) (hr : 0 < r) (hk : k ≠ 0)
    (hσ : σ = -1 ∨ σ = 1) (hs : s ≠ 1) :
    HasDerivAt (fun t => m.P k (arc k σ r t))
      (w.a k σ r s * m.P k (arc k σ r s) -
        m.P k (arc k σ r s) * m.corrected w k σ r s) s := by
  have hy := arc_open (k := k) (σ := σ) hr hs
  obtain ⟨hd,_,_,h₁,h₂⟩ := h.interior _ hy
  have ht := ((hd.comp_hasDerivAt s (arc_angular k σ r s)).const_smul k⁻¹).const_sub (1:Mat)
  simp only [corrected,← mul_assoc,PQ h k hy.le,one_mul,m.split_arc w hr hk hσ,
    add_mul]
  rw [show ∀ X Y : Mat, X - (X+Y) = -Y from fun X Y => by abel]
  simp only [P,mul_sub,mul_one,jet_apply,smul_mul_assoc,add_mul,mul_smul_comm,h₁,h₂,
    smul_zero,add_zero,sub_zero] at ht ⊢
  exact ht

end Collar

/-! ## Uniform control up to the pole by angular reparametrization -/

namespace Collar

variable {ι : Type*} {l : Filter ι} {u v : ι → ℝ} {σ k r s : ℝ}
variable {w : Weyl} {m : Collar} {S : Finset ℝ}

theorem Q_bound {q : Plane} {M : ℝ} (k : ℝ) (h : ‖m.W q‖ ≤ M) :
    ‖m.Q k q‖ ≤ ‖(1:Mat)‖ + ‖k⁻¹‖ * M := by
  apply (norm_add_le _ _).trans
  rw [norm_smul]
  exact add_le_add_right (mul_le_mul_of_nonneg_left h (norm_nonneg _)) _

theorem P_bound {q : Plane} {M : ℝ} (k : ℝ) (h : ‖m.W q‖ ≤ M) :
    ‖m.P k q‖ ≤ ‖(1:Mat)‖ + ‖k⁻¹‖ * M := by
  apply (norm_sub_le _ _).trans
  rw [norm_smul]
  exact add_le_add_right (mul_le_mul_of_nonneg_left h (norm_nonneg _)) _

private theorem distribute (a b c d e : ℝ) (X Y Z W : Mat) :
    a • (b • X + c • Y + d • Z - e • W) =
      (a*b) • X + (a*c) • Y + (a*d) • Z - (a*e) • W := by
  rw [smul_sub,smul_add,smul_add,smul_smul,smul_smul,smul_smul,smul_smul]

theorem limit_axis (h : m.Regular w) (k σ : ℝ) (hr : 0 < r)
    (hu : Tendsto u l (𝓝 r)) (hv : Tendsto v l (𝓝 1)) :
    Tendsto (fun i => m.corrected w k σ (u i) (v i)) l (𝓝 0) := by
  let q (i : ι) := arc k σ (u i) (v i)
  have hp := arc_limit k σ hu hv
  have ht := (halfTan_cont.tendsto _).comp hv
  have hh : Tendsto (fun i => 2*(1-v i)/(1+halfTan (v i)^2)) l (𝓝 0) := by
    simpa using! ((hv.const_sub 1).const_mul 2).div ((ht.pow 2).const_add 1)
      (denominator _).ne'
  obtain ⟨M,hM⟩ := h.bounded (|k+σ*r|+1)
  have hb : ∀ᶠ i in l, ‖m.W (q i)‖ ≤ M ∧
      ‖w.U (q i) - (2:ℝ) • m.Wx (q i)‖ ≤ M ∧ ‖w.V (q i) + (2:ℝ) • m.Wy (q i)‖ ≤ M ∧
      ‖(q i).1 • m.Wx (q i)‖ ≤ M ∧ ‖(q i).2 • m.Wy (q i)‖ ≤ M := by
    rw [axisPoint,nhds_prod_eq] at hp
    have hy := hp.fst.eventually (gt_mem_nhds (show (0:ℝ) < |k+σ*r|+1 by positivity))
    have hx := hp.snd.abs.eventually (gt_mem_nhds (lt_add_one |k+σ*r|))
    filter_upwards [hy,hx,hu.eventually (lt_mem_nhds hr)] with i hi hj hi'
    apply hM _ _ (le_of_lt hi) (le_of_lt hj)
    simp only [arc,halfTan]
    change 0 < u i at hi'
    positivity
  have hl : Tendsto (fun i => m.remainder w k σ (u i) (v i)) l (𝓝 0) := by
    have h₁ := hh.mul ht
    have h₂ := hh.mul_const σ
    have h₃ := hh.mul ((((ht.pow 2).const_add 1).div hu hr.ne').add_const (2*σ/k))
    have h₄ := hh.mul_const (2*σ/k)
    rw [zero_mul] at h₁ h₂ h₃ h₄
    simp only [remainder,distribute]
    rw [show (0:Mat) = (0+0+0)-0 from by simp]
    exact (((h₁.zero_smul_isBoundedUnder_le ⟨M,eventually_map.mpr
      (hb.mono fun _ hi => hi.2.1)⟩).add
        (h₂.zero_smul_isBoundedUnder_le ⟨M,eventually_map.mpr
          (hb.mono fun _ hi => hi.2.2.1)⟩)).add
        (h₃.zero_smul_isBoundedUnder_le ⟨M,eventually_map.mpr
          (hb.mono fun _ hi => hi.2.2.2.1)⟩)).sub
        (h₄.zero_smul_isBoundedUnder_le ⟨M,eventually_map.mpr
          (hb.mono fun _ hi => hi.2.2.2.2)⟩)
  refine Tendsto.zero_mul_isBoundedUnder_le (isBoundedUnder_le_mul_tendsto_zero ?_ hl) ?_
  · exact ⟨_,eventually_map.mpr (hb.mono fun _ hi => Q_bound k hi.1)⟩
  · exact ⟨_,eventually_map.mpr (hb.mono fun _ hi => P_bound k hi.1)⟩

theorem corrected_limit (h : m.Regular w) (hw : w.Vacuum S) (k σ : ℝ)
    (hr : 0 < r) (hu : Tendsto u l (𝓝 r)) (hv : Tendsto v l (𝓝 s)) :
    Tendsto (fun i => m.corrected w k σ (u i) (v i)) l (𝓝 (m.corrected w k σ r s)) := by
  by_cases hs : s = 1
  · subst s
    rw [show m.corrected w k σ r 1 = 0 by simp [corrected,remainder]]
    exact limit_axis h k σ hr hu hv
  have hp := arc_limit k σ hu hv
  have ht := (halfTan_cont.tendsto _).comp hv
  have hh := ((hv.const_sub 1).const_mul 2).div ((ht.pow 2).const_add 1)
    (denominator _).ne'
  have ho := arc_open (k := k) (σ := σ) hr hs
  have hd : smoothPoint S (arc k σ r s) := ⟨ho.le,fun he => (ho.ne' he).elim⟩
  obtain ⟨hW,hy,hx,_,_⟩ := h.interior _ ho
  have hm := hW.continuousAt.tendsto.comp hp
  have hu' := (hw.Ujet _ hd).continuousAt.tendsto.comp hp
  have hv' := (hw.Vjet _ hd).continuousAt.tendsto.comp hp
  have ht' := ((ht.pow 2).const_add 1).div hu hr.ne'
  have hx' := hx.tendsto.comp hp
  have hy' := hy.tendsto.comp hp
  have hg := tendsto_const_nhds.smul (c := k⁻¹) hm
  have hp' := hp
  rw [nhds_prod_eq] at hp'
  exact (tendsto_const_nhds.add hg).mul (hh.smul
      ((((ht.smul (hu'.sub (tendsto_const_nhds.smul hx'))).add
        (tendsto_const_nhds.smul (hv'.add (tendsto_const_nhds.smul hy')))).add
        ((ht'.add_const (2*σ/k)).smul (hp'.fst.smul hx'))).sub
        (tendsto_const_nhds.smul (hp'.snd.smul hy')))) |>.mul (tendsto_const_nhds.sub hg)

end Collar

end

end TruthMines.Results.WeylBlackLens
