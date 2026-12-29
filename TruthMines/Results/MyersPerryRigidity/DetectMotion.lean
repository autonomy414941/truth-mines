module
public import TruthMines.Results.MyersPerryRigidity.LevelFlow
public import TruthMines.Results.MyersPerryRigidity.VelocityCorrection
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A central motion close to the identity is detected by its component along complete flows. -/

@[expose] public noncomputable section
open TruthMines.Results.FiveDimDegenerateHawkingRigidity
open scoped ContDiff
open Set
namespace TruthMines.Results.MyersPerryRigidity

open Matrix
open TruthMines.Core.Geometry.Lorentzian
open Filter Topology
open Multiplier Optics Radial
namespace Returns

variable {D : Tube} {p : D.region}

theorem normalize {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [FiniteDimensional ℝ A] {j : ℕ → A} {b : A}
    (h : Tendsto j atTop (𝓝 b)) (hn : ∀ n, j n ≠ b) :
    ∃ (φ : ℕ → ℕ) (e : Scale) (v : A), v ≠ 0 ∧ Rise e (j ∘ φ) b v := by
  let _ := FiniteDimensional.proper ℝ A
  let r := fun n => ‖j n - b‖
  let Z := fun n => (r n)⁻¹ • (j n-b)
  have hr (n) : r n ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hn n))
  have hs (n) : Z n ∈ Metric.sphere (0:A) 1 := by
    rw [Metric.mem_sphere,dist_zero_right,show Z n = (r n)⁻¹ • (j n-b) from rfl,norm_smul,Real.norm_eq_abs,
      abs_inv,abs_of_nonneg (show 0 ≤ r n from norm_nonneg _)]
    exact inv_mul_cancel₀ (hr n)
  obtain ⟨v,hv,φ,hφ,hl⟩ := (isCompact_sphere _ _).tendsto_subseq hs
  have ht : Tendsto r atTop (𝓝 0) := by
    simpa only [sub_self,norm_zero] using (h.sub (tendsto_const_nhds (x := b))).norm
  refine ⟨φ,⟨r ∘ φ,fun n => hr _,ht.comp hφ.tendsto_atTop⟩,v,?_,hl⟩
  intro he
  simp [he] at hv

theorem limit_mem (ht : ∀ t, Motion D (translate t)) (ho : ∀ t, Motion D (D.orbit t))
    {e : Scale} {F : ℕ → VecField5} {v : Frame} (hF : ∀ n, Central D (F n))
    (hr : Rise e (fun n => jet (F n) p) (base p) v) : v ∈ W D p := by
  obtain ⟨X,hX,hj⟩ := variation hF p.property (e := e) ⟨_,hr⟩
  rw [hr.unique (hj _ p.property)]
  exact jet_mem D p ((infinitesimal hF hX hj).direction_of_tangent ht ho)

theorem detect (ht : ∀ t, Motion D (translate t)) (ho : ∀ t, Motion D (D.orbit t))
    (P : Frame →L[ℝ] W D p) (hP : ∀ w : W D p, P w = w) :
    ∀ᶠ j in 𝓝 (base p), ∀ G, Central D G → jet G p = j → P (j-base p) = 0 → j = base p := by
  by_contra h
  let S := {j | ∃ G, Central D G ∧ jet G p = j ∧ P (j-base p) = 0 ∧ j ≠ base p}
  have he : base p ∈ closure S := by
    refine mem_closure_iff_nhds.mpr (fun U hu => ?_)
    by_contra hem
    apply h
    filter_upwards [hu] with j hj G hG h₁ h₂
    exact by_contra fun h₃ => hem ⟨j,hj,G,hG,h₁,h₂,h₃⟩
  obtain ⟨j,hj,hb⟩ := mem_closure_iff_seq_limit.mp he
  choose F hF heq hzero hn using (show ∀ n, ∃ G, Central D G ∧ jet G p = j n ∧
    P (j n-base p) = 0 ∧ j n ≠ base p from hj)
  obtain ⟨φ,e,v,hv,hr⟩ := normalize hb hn
  have hm : v ∈ W D p := limit_mem ht ho (fun n => hF (φ n)) (hr.congr
    (Eventually.of_forall fun n => (heq (φ n)).symm))
  have hz : P v = 0 := by
    have h₀ := (P.continuous.tendsto v).comp hr
    apply tendsto_nhds_unique h₀
    simpa only [Function.comp_def,map_smul,hzero,smul_zero] using
      (tendsto_const_nhds (α := ℕ) (f := atTop) (x := (0 : W D p)))
  have hz' : (⟨v,hm⟩ : W D p) = 0 := (hP ⟨v,hm⟩).symm.trans hz
  exact hv (congrArg Subtype.val hz')

/-- Cancel every small central return by a complete field that tends to zero. -/
theorem cancel (ht : ∀ t, Motion D (translate t)) (ho : ∀ t, Motion D (D.orbit t))
    (σ : W D p →ₗ[ℝ] fields D) (hs : ∀ w, jet (σ w).val p = w.val) :
    ∃ g : Frame → W D p, Tendsto g (𝓝 (base p)) (𝓝 0) ∧
      ∀ᶠ j in 𝓝 (base p), ∀ F, Central D F → jet F p = j →
        EqOn (expMap σ (g j) ∘ F) id D.region := by
  obtain ⟨P,hP⟩ := projection_exists D p
  obtain ⟨g,hg,he⟩ := correction (p := p) (Q := W D p) σ P (fun w => by rw [hs,hP])
  have hm : Tendsto (fun j => move (expMap σ (g j)) j) (𝓝 (base p)) (𝓝 (base p)) := by
    have hu : IsOpen (univ ×ˢ frames D : Set (W D p × Frame)) :=
      isOpen_univ.prod (D.open_region.preimage continuous_fst)
    have hc := (smooth_move (Q := W D p) σ).continuousOn.continuousAt
      (hu.mem_nhds (show ((0:W D p),base p) ∈ univ ×ˢ frames D from ⟨mem_univ _,p.property⟩))
    have hd := hc.tendsto.comp (hg.prodMk_nhds tendsto_id)
    simpa only [Function.comp_def,id,move_zero (Q := W D p) σ p.property] using hd
  refine ⟨g,hg,?_⟩
  filter_upwards [he,hm.eventually (detect ht ho P hP)] with j hj hd F hF hfj
  have ha : Central D (expMap σ (g j)) := (family_generates (Q := W D p) σ (g j)).2 1
  have hc := ha.comp hF
  have hb : jet (expMap σ (g j) ∘ F) p = move (expMap σ (g j)) j := by
    rw [← move_comp (ha.toMotion.diff (hF.maps p.property)) (hF.toMotion.diff p.property),hfj]
  have hfix := hb.trans (hd _ hc hb hj)
  have hf : p.val ∈ Rigid.fixedJets (expMap σ (g j) ∘ F) :=
    ⟨congrArg Prod.fst hfix,congrArg Prod.snd hfix⟩
  exact fun _ hy => (hc.toPreserves.propagate D.regular D.connected (Subset.refl _)
    ⟨_,p.property,hf⟩ hy).1

end Returns

end TruthMines.Results.MyersPerryRigidity
