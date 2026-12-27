module

public import TruthMines.Results.SubextremalKerrHorizonGluing.JetProfile

/-!
# The angular coefficient field for the vacuum transport hierarchy
-/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Collar


open Superposition TruthMines.BlackHoleUniqueness

set_option backward.isDefEq.respectTransparency false


variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {P : Patch}
    {s r n : ℕ} {a b : ℤ} {f g : Field X}

variable {Ω L M N : Field X}

def area (L M N : Field X) : Field X := fun x z => L x z * N x z - M x z ^ 2

lemma Rep.squared (hf : Rep P s f) : Rep P s (fun x z => f x z ^ 2) := hf.pow 2

lemma Rep.scale (hf : Rep P s f) (c : ℝ) : Rep P s (fun x z => c * f x z) :=
  (Rep.const c).mul hf

omit [NormedSpace ℝ X] in
lemma Lower.scale (hf : Lower P f) {c : ℝ} (hc : 0 < c) :
    Lower P (fun x z => c * f x z) := (Lower.const hc).mul hf

structure Coeff (P : Patch) (s : ℕ) (Ω L M N : Field X) : Prop where
  lapse : Rep P s Ω
  xx : Rep P s L
  xy : Rep P s M
  yy : Rep P s N
  dlapse : Rep P s (partialField 1 Ω)
  dxx : Rep P s (partialField 1 L)
  dxy : Rep P s (partialField 1 M)
  dyy : Rep P s (partialField 1 N)
  pos : Lower P Ω
  elliptic : Lower P L
  det : Lower P (area L M N)

namespace Coeff

lemma determinant (h : Coeff P s Ω L M N) : Rep P s (area L M N) :=
  (h.xx.mul h.yy).sub h.xy.squared

lemma drift (h : Coeff P s Ω L M N) :
    Rep P s (fun x => stage1Drift4 (Ω x) (L x) (M x) (N x)) := by
  have d := ((h.yy.mul h.dxx).add (h.xx.mul h.dyy)).sub ((h.xy.scale 2).mul h.dxy)
  exact (((h.dlapse.scale 2).div h.lapse h.pos).sub
    (d.div (h.determinant.scale 2) (h.det.scale (by norm_num)))).proj

lemma lower (h : Coeff P s Ω L M N) (hr : r ≤ s) : Coeff P r Ω L M N :=
  ⟨h.lapse.lower hr,h.xx.lower hr,h.xy.lower hr,h.yy.lower hr,
    h.dlapse.lower hr,h.dxx.lower hr,h.dxy.lower hr,h.dyy.lower hr,
    h.pos,h.elliptic,h.det⟩

lemma seed (h : Coeff P s Ω L M N) : Seed P s Ω L M N :=
  ⟨Order.of_rep h.lapse le_rfl (by omega),Order.of_rep h.xx le_rfl (by omega),
   Order.of_rep h.xy le_rfl (by omega),Order.of_rep h.yy le_rfl (by omega),
   h.pos,h.elliptic,h.det⟩

lemma kMatrix (h : Coeff P s Ω L M N) (i j : Fin 3) :
    Rep P s (fun x => stage2ODE_Mat4 (L x) (M x) (N x) i j) := by
  have aux {a : Field X} (ha : Rep P s a) :=
    (ha.neg.div (h.determinant.scale 4) (h.det.scale (by norm_num))).proj
  fin_cases i <;> fin_cases j
  · exact aux (((h.xx.mul h.dyy).add ((h.xy.scale 2).mul h.dxy)).sub ((h.yy.scale 2).mul h.dxx))
  · exact aux (((h.xx.scale (-4)).mul h.dxy).add ((h.xy.scale 2).mul h.dxx))
  · exact aux (h.xx.mul h.dxx)
  · exact aux (((h.xy.scale 2).mul h.dyy).sub (h.yy.mul h.dxy))
  · exact aux ((h.xx.neg.mul h.dyy).sub (h.yy.mul h.dxx))
  · exact aux ((h.xx.neg.mul h.dxy).add ((h.xy.scale 2).mul h.dxx))
  · exact aux (h.yy.mul h.dyy)
  · exact aux (((h.xy.scale 2).mul h.dyy).sub ((h.yy.scale 4).mul h.dxy))
  · exact aux ((((h.xx.scale (-2)).mul h.dyy).add ((h.xy.scale 2).mul h.dxy)).add
      (h.yy.mul h.dxx))

lemma hMatrix (h : Coeff P s Ω L M N) (i j : Fin 2) :
    Rep P s (fun x => stage5ODE_Mat4 (L x) (M x) (N x) i j) := by
  have aux {a : Field X} (ha : Rep P s a) :=
    (ha.neg.div (h.determinant.scale 4) (h.det.scale (by norm_num))).proj
  fin_cases i <;> fin_cases j
  · exact aux (((h.xx.mul h.dyy).add ((h.xy.scale 2).mul h.dxy)).sub ((h.yy.scale 3).mul h.dxx))
  · exact aux (((h.xx.scale (-4)).mul h.dxy).add ((h.xy.scale 4).mul h.dxx))
  · exact aux (((h.xy.scale 2).mul h.dyy).sub
      ((((h.xy.scale 2).mul h.yy).mul h.dxx).div h.xx h.elliptic))
  · exact aux ((((h.xx.neg.mul h.dyy).sub ((h.xy.scale 2).mul h.dxy)).sub (h.yy.mul h.dxx)).add
      (((h.xy.squared.scale 4).mul h.dxx).div h.xx h.elliptic))

end Coeff

lemma Rep.timeProj (hf : Rep P s f) :
    Rep P s (partialField 1 (fun x z => f x (projH4 z))) := by
  apply hf.proj.time
  apply near_iff.mpr
  filter_upwards [hf.smooth (k := 1) (by omega)] with x hx
  intro z hz
  exact (hx.contDiffAt ((isOpen_cylH4 _ _).mem_nhds hz.1)).differentiableAt (by simp)

lemma Seed.projected (h : Seed P s Ω L M N) :
    Coeff P s (fun x z => Ω x (projH4 z)) (fun x z => L x (projH4 z))
      (fun x z => M x (projH4 z)) (fun x z => N x (projH4 z)) := by
  have h₁ := h.lapse.rep s (by omega)
  have h₂ := h.xx.rep s (by omega)
  have h₃ := h.xy.rep s (by omega)
  have h₄ := h.yy.rep s (by omega)
  refine ⟨h₁.proj,h₂.proj,h₃.proj,h₄.proj,h₁.timeProj,h₂.timeProj,h₃.timeProj,h₄.timeProj,
    h.pos.congr ?_,h.elliptic.congr ?_,h.det.congr ?_⟩
  all_goals
    filter_upwards [near_face] with q hq
    simp only [area,projH4_eq_self hq.2]

end TruthMines.SubextremalKerrHorizonGluing.Collar
