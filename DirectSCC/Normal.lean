module

public import DirectSCC.Native

/-! # Recovering the sign of the normal from the spacetime orientation -/

@[expose] public noncomputable section

open Set Filter MeasureTheory Function
open scoped Manifold ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.MGHD

namespace TruthMines.Results.StrongCosmicCensorship
namespace Direct

local notation "I₄" => 𝓘(ℝ, Vec4)
local notation "I₃" => 𝓘(ℝ, Vec3)

variable {S : Type} [TopologicalSpace S] [ChartedSpace Vec3 S] [IsManifold I₃ ∞ S]
  {a : VacuumInitialData Vec3 S}
variable {D H : Dev a} {e : D.M → H.M}

lemma split_dim : Module.finrank ℝ (ℝ × Vec3) = Module.finrank ℝ Vec4 := by
  simp [Module.finrank_prod,Vec3, Vec4]

lemma decompose (D : Dev a) (s : S) (v : Vec4) :
    ∃ (t : ℝ) (u : Vec3), v = t • (D.marking.normal s : Vec4) +
      (mfderiv I₃ I₄ D.marking.map s u : Vec4) := by
  let L : Vec3 →L[ℝ] Vec4 := mfderiv I₃ I₄ D.marking.map s
  let B : Vec4 →L[ℝ] Vec4 →L[ℝ] ℝ := D.metric.form (D.marking.map s)
  let n : Vec4 := D.marking.normal s
  let A := (LinearMap.toSpanSingleton ℝ Vec4 n).coprod L.toLinearMap
  have hi : Injective A := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨t,u⟩ h
    change t • n + L u = 0 at h
    have hp := congrArg (B n) h
    rw [map_add, map_smul, show B n n = -1 from D.marking.unit s,
      show B n (L u) = 0 from D.marking.orth s u, map_zero, smul_eq_mul] at hp
    have ht : t = 0 := by linarith
    have hu : u = 0 := by
      by_contra hne
      have hq : 0 < B (L u) (L u) := D.marking.spacelike s u hne
      rw [show L u = 0 by simpa [ht] using h, map_zero] at hq
      exact lt_irrefl _ hq
    exact Prod.ext ht hu
  obtain ⟨⟨t,u⟩, ht⟩ :=
    ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank split_dim).mp hi) v
  exact ⟨t, u, ht.symm⟩

lemma normal_unique (D : Dev a) (s : S) (v : Vec4)
    (hv : D.metric.form (D.marking.map s) v v = -1)
    (ht : D.metric.form (D.marking.map s) (D.orient.field (D.marking.map s)) v < 0)
    (ho : ∀ u : Vec3, D.metric.form (D.marking.map s) v (mfderiv I₃ I₄ D.marking.map s u) = 0) :
    v = (D.marking.normal s : Vec4) := by
  let L : Vec3 →L[ℝ] Vec4 := mfderiv I₃ I₄ D.marking.map s
  let B : Vec4 →L[ℝ] Vec4 →L[ℝ] ℝ := D.metric.form (D.marking.map s)
  let n : Vec4 := D.marking.normal s
  let w : Vec4 := D.orient.field (D.marking.map s)
  obtain ⟨t,u,h⟩ := decompose D s v
  change v = t • n + L u at h
  have hu : u = 0 := by
    by_contra hne
    have he : B v (L u) = 0 := ho u
    simp only [h, map_add, map_smul, add_apply,
      smul_apply, show B n (L u) = 0 from D.marking.orth s u, smul_zero,
      zero_add] at he
    exact (ne_of_gt (show 0 < B (L u) (L u) from D.marking.spacelike s u hne)) he
  rw [hu, map_zero, add_zero] at h
  change B v v = -1 at hv
  change B w v < 0 at ht
  simp only [h, map_smul, smul_apply, smul_eq_mul,
    show B n n = -1 from D.marking.unit s] at hv ht
  have hpos : 0 < t := pos_of_mul_neg_left ht (le_of_lt (show B w n < 0 from D.future_normal s))
  have hone : t = 1 := by nlinarith
  rw [h, hone, one_smul]

end Direct
end TruthMines.Results.StrongCosmicCensorship
