/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeAlternatingDiskPaths
public import TruthMines.Results.KerrDeSitterUniqueness.NativeTwistMeridianPaths
import Mathlib.Tactic

/-! # Four alternating nodal rays obstruct connected sign regions -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function
open scoped Topology unitInterval

namespace TruthMines.Results.KerrDeSitterUniqueness.RadialLift

theorem no_alternating_rays_of_signPaths {f:E₂→ℝ}{D:Set E₂}(p:E₂)
    (hplus:IsPathConnected (D∩{z|f p<f z}))
    (hminus:IsPathConnected (D∩{z|f z<f p}))
    {θ0 θ1 θ2 θ3 R:ℝ}(h01:θ0<θ1)(h12:θ1<θ2)(h23:θ2<θ3)
    (h30:θ3<θ0+2*Real.pi)(hR:0<R)
    (h0:∀r∈Ioc (0:ℝ) R,p+r•circleRay θ0∈D∧f p<f (p+r•circleRay θ0))
    (h2:∀r∈Ioc (0:ℝ) R,p+r•circleRay θ2∈D∧f p<f (p+r•circleRay θ2))
    (h1:∀r∈Ioc (0:ℝ) R,p+r•circleRay θ1∈D∧f (p+r•circleRay θ1)<f p)
    (h3:∀r∈Ioc (0:ℝ) R,p+r•circleRay θ3∈D∧f (p+r•circleRay θ3)<f p):False:=by
  let U: Set E₂:={z|p+z∈D∧f p<f (p+z)}
  let V: Set E₂:={z|p+z∈D∧f (p+z)<f p}
  have UP:IsPathConnected U:=by
    have E:U=(fun z:E₂=>z-p) '' (D∩{z|f p<f z}):=by
      ext z
      constructor
      · intro hz
        exact ⟨p+z,hz,by abel_nf⟩
      · rintro ⟨w,hw,rfl⟩
        change p+(w-p)∈D∧f p<f (p+(w-p))
        rw [show p+(w-p)=w by abel]
        exact hw
    rw [E]
    exact hplus.image (continuous_id.sub continuous_const)
  have VP:IsPathConnected V:=by
    have E:V=(fun z:E₂=>z-p) '' (D∩{z|f z<f p}):=by
      ext z
      constructor
      · intro hz
        exact ⟨p+z,hz,by abel_nf⟩
      · rintro ⟨w,hw,rfl⟩
        change p+(w-p)∈D∧f (p+(w-p))<f p
        rw [show p+(w-p)=w by abel]
        exact hw
    rw [E]
    exact hminus.image (continuous_id.sub continuous_const)
  have hd:Disjoint U V:=Set.disjoint_left.mpr fun z hz hw=>lt_asymm hz.2 hw.2
  have hU0:0∉U:=by
    intro h
    exact lt_irrefl _ (by simpa only [add_zero] using h.2)
  have hV0:0∉V:=by
    intro h
    exact lt_irrefl _ (by simpa only [add_zero] using h.2)
  have G:=UP.joinedIn (R•circleRay θ0) (h0 R ⟨hR,le_rfl⟩)
    (R•circleRay θ2) (h2 R ⟨hR,le_rfl⟩)
  have H:=VP.joinedIn (R•circleRay θ1) (h1 R ⟨hR,le_rfl⟩)
    (R•circleRay θ3) (h3 R ⟨hR,le_rfl⟩)
  obtain ⟨α,β,hα,hβ,hdab⟩:=disjoint_disk_paths_of_rays hR (norm_circleRay θ0)
    (norm_circleRay θ1) (norm_circleRay θ2) (norm_circleRay θ3)
    hd hU0 hV0 h0 h2 h1 h3 G.somePath H.somePath G.somePath_mem H.somePath_mem
  obtain ⟨s,t,_,_,_,_,e⟩:=alternatingDiskPaths_intersect h01 h12 h23 h30 α β hα hβ
  exact Set.disjoint_left.mp hdab ⟨s,rfl⟩ ⟨t,e.symm⟩

theorem no_alternating_rays_of_signPaths_neg {f:E₂→ℝ}{D:Set E₂}(p:E₂)
    (hplus:IsPathConnected (D∩{z|f p<f z}))
    (hminus:IsPathConnected (D∩{z|f z<f p}))
    {θ0 θ1 θ2 θ3 R:ℝ}(h01:θ0<θ1)(h12:θ1<θ2)(h23:θ2<θ3)
    (h30:θ3<θ0+2*Real.pi)(hR:0<R)
    (h0:∀r∈Ioc (0:ℝ) R,p+r•circleRay θ0∈D∧f (p+r•circleRay θ0)<f p)
    (h2:∀r∈Ioc (0:ℝ) R,p+r•circleRay θ2∈D∧f (p+r•circleRay θ2)<f p)
    (h1:∀r∈Ioc (0:ℝ) R,p+r•circleRay θ1∈D∧f p<f (p+r•circleRay θ1))
    (h3:∀r∈Ioc (0:ℝ) R,p+r•circleRay θ3∈D∧f p<f (p+r•circleRay θ3)):False:=by
  have H:IsPathConnected (D∩{z| -f p< -f z}):=by
    convert hminus using 1;ext z;simp
  have J:IsPathConnected (D∩{z| -f z< -f p}):=by
    convert hplus using 1;ext z;simp
  exact no_alternating_rays_of_signPaths (f:=fun z=> -f z) p H J h01 h12 h23 h30 hR
    (fun r hr=>⟨(h0 r hr).1,neg_lt_neg (h0 r hr).2⟩)
    (fun r hr=>⟨(h2 r hr).1,neg_lt_neg (h2 r hr).2⟩)
    (fun r hr=>⟨(h1 r hr).1,neg_lt_neg (h1 r hr).2⟩)
    (fun r hr=>⟨(h3 r hr).1,neg_lt_neg (h3 r hr).2⟩)

end TruthMines.Results.KerrDeSitterUniqueness.RadialLift
