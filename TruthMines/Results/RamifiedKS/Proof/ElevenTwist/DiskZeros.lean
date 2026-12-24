module

public import TruthMines.Results.RamifiedKS.Proof.ElevenTwist.SimpleRoots

/-!
# The exact number and multiplicity of roots after a small perturbation
-/

@[expose] public section

namespace TruthMines.ElevenTwist

noncomputable section

namespace Bend

namespace Tilt

open Filter Metric Set
open scoped Topology

namespace Seam

namespace Jet

theorem split_quadratic {c d : ℂ} (hn : d ≠ 0)
    (h₁ : c + Complex.sqrt d ∈ coreDisk) (h₂ : c - Complex.sqrt d ∈ coreDisk) :
    Branches (fun z => (z-c)^2-d) := by
  refine ⟨_,h₁,_,h₂,fun h => distinct_square_roots hn
    (add_left_cancel (by rwa [sub_eq_add_neg] at h)),?_,?_⟩
  · intro z _
    rw [sub_eq_zero]
    conv_lhs => rhs; rw [← square_sqrt d]
    rw [sq_eq_sq_iff_eq_or_eq_neg,sub_eq_iff_eq_add',
      sub_eq_iff_eq_add',sub_eq_add_neg]
  · intro z _ h
    have hd := (((hasDerivAt_id' z).sub_const c).pow 2).sub_const d
    have hm : z - c ≠ 0 := by
      intro e
      change (z-c)^2-d = 0 at h
      rw [e] at h
      simp [hn] at h
    erw [hd.deriv]
    simp [hm]

theorem simple_linear {x : ℂ} (hx : -x ∈ coreDisk) : Single (fun z => z+x) := by
  refine ⟨_,hx,fun z _ => add_eq_zero_iff_eq_neg,?_⟩
  rw [((hasDerivAt_id' (-x)).add_const x).deriv]
  exact one_ne_zero

theorem scale_linear : ∀ᶠ x in 𝓝 (0:ℂ × A), Single (extend (scaleOne x).val) := by
  have hx : Tendsto (fun x : ℂ × A => -x.1) (𝓝 0) (𝓝 0) := by
    simpa using! (continuous_fst.continuousAt.tendsto (x:=(0:ℂ × A))).neg
  have ht : Tendsto (fun x : ℂ × A => x.2) (𝓝 0) (𝓝 0) :=
    continuous_snd.continuousAt.tendsto
  filter_upwards [ht.eventually unit_near,hx.eventually
    (ball_mem_nhds _ (show (0:ℝ) < 1/4 by norm_num))] with x hn hz
  refine (equivalent_mul (u:=fun z => 1+extend x.2.val z)
    (fun _ h => analyticAt_const.add (at_disk _ h)) (fun z _ => hn z) ?_).single
    (simple_linear hz)
  intro z h
  change ((clip z).val+x.1*1)*(1+x.2.val (clip z)) = _
  rw [clip_val h,mul_one,mul_comm]
  rfl

theorem scale_quadratic :
    ∀ᶠ x in 𝓝 (0:Remainders), opening x ≠ 0 → Branches (extend (scaleTwo x).val) := by
  have hm : Tendsto mid (𝓝 0) (𝓝 0) := by simpa only [mid_zero] using mid_analytic.continuousAt.tendsto
  have hd : Tendsto opening (𝓝 0) (𝓝 0) := by
    simpa only [opening_zero] using opening_analytic.continuousAt.tendsto
  have hs : Tendsto Complex.sqrt (𝓝 0) (𝓝 0) := by
    simpa using (Complex.continuousAt_sqrt (z := 0) (Or.inl (by simp))).tendsto
  have ht : Tendsto (fun x : Remainders => x.2.2) (𝓝 0) (𝓝 0) := by
    apply ContinuousAt.tendsto
    fun_prop
  have h₁ := hm.add (hs.comp hd)
  have h₂ := hm.sub (hs.comp hd)
  rw [zero_add] at h₁
  rw [sub_zero] at h₂
  have hb := ball_mem_nhds (0:ℂ) (show (0:ℝ) < 1/4 by norm_num)
  filter_upwards [ht.eventually unit_near,h₁.eventually hb,h₂.eventually hb]
    with x hn hx hy he
  refine (equivalent_mul (u:=fun z => 1+extend x.2.2.val z)
    (fun _ h => analyticAt_const.add (at_disk _ h)) (fun z _ => hn z) ?_).branches
    (split_quadratic he hx hy)
  intro z h
  unfold extend
  rw [quadratic,clip_val h,mul_comm]

end Jet

end Seam

end Tilt

end Bend

end

end TruthMines.ElevenTwist
