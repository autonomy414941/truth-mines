module

public import DirectSCC.Blueshift.Crossing

/-! # No missing levels at a cut of the incoming front -/

@[expose] public noncomputable section
open Set Filter Function Bundle
open scoped Manifold ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian
namespace TruthMines.Results.StrongCosmicCensorship.Direct.Blueshift

open TruthMines.Results.StrongCosmicCensorship.Direct.Flow
open GeodesicFlow GeodesicExponential Jacobi
set_option backward.isDefEq.respectTransparency false
local notation "I₃" => 𝓘(ℝ,Vec3)
local notation "I₄" => 𝓘(ℝ,Vec4)
local notation "Iᵣ" => 𝓘(ℝ,ℝ)
variable {M : Type} [TopologicalSpace M] [ChartedSpace Vec4 M]
  [IsManifold 𝓘(ℝ,Vec4) ∞ M] [T2Space M]
local notation "TM" => TangentBundle 𝓘(ℝ,Vec4) M
attribute [local instance] tangentProductCharts tangentProductManifold tangentProductT2
variable {G : LorentzianMetric 𝓘(ℝ,Vec4) M} {T : TimeOrientation G}
  {g : Geometry Vec4 M} {F : Vec3 → M} {x : ℝ → M} {p : M} {z w : Vec3} {k n : Vec4}
  {s t b : ℝ}

variable {S : Type} [TopologicalSpace S] [T2Space S] [ChartedSpace Vec3 S]
  [IsManifold 𝓘(ℝ,Vec3) ∞ S] {E : AsymptoticallyFlatStructure3 S}
  {d : AsymptoticallyFlatVacuumData3 E} {m : SpacelikeMarking G Vec3 S}
variable [SecondCountableTopology M] [ConnectedSpace M]

variable (D : IsGloballyHyperbolicVacuumDevelopment4 d.toVacuumInitialData G T m)
  (i : Fin E.numEnds) {u R : ℝ} {f : ℝ → ℝ}

omit [T2Space M] [SecondCountableTopology M] [ConnectedSpace M] in
lemma clock_lower (h : front T F x f u R) (hR : 0 < R)
    (ht : t ∈ Ioo u 1) : Real.log (R^2) < f t := by
  obtain ⟨z,hz,hw⟩ := h t ht
  rw [hw.value]
  exact Real.log_lt_log (sq_pos_of_pos hR) ((sq_lt_sq₀ hR.le (norm_nonneg _)).mpr hz)

include D in
theorem covers_tail (hx : T.IsFutureTimelikeCurveOn (Ioo 0 1) x)
    (h : distant T (position E m i) x)
    (hf : front T (position E m i) x f u R) (hu : 0 < u) (hr : E.R₀ + 1 ≤ R)
    (hs : s ∈ Ioo u 1) (hl : ∀ r ∈ Ioo s 1, finiteFromLeft f r) :
    Ioi (f s) ⊆ f '' Ioo s 1 := by
  intro y hy
  let L := Real.sqrt (Real.exp y)
  have hp : 0 < L := Real.sqrt_pos.mpr (Real.exp_pos y)
  have he : Real.log (L^2) = y := by
    dsimp only [L]; rw [Real.sq_sqrt (Real.exp_pos y).le,Real.log_exp]
  have hL : f s < Real.log (L^2) := he.symm ▸ hy
  have hR := (lt_trans E.hR₀_pos (lt_add_one E.R₀)).trans_le hr
  have hlt := (clock_lower hf hR hs).trans hL
  have hRL : R < L := (sq_lt_sq₀ hR.le hp.le).mp
    ((Real.log_lt_log_iff (by positivity) (by positivity)).mp hlt)
  obtain ⟨t,ht,w,hw,hc⟩ := late D i hx h ⟨hu.trans hs.1,hs.2⟩ L
  have hm := compact_visible D i hx (hu.trans hs.1) ht.2 (hr.trans hRL.le)
  obtain ⟨r,hr',⟨z,hz,hc'⟩,hmin⟩ := earliest hm hw.le ht.1.le hc
  have hi : r ∈ Ioo u 1 := ⟨hs.1.trans_le hr'.1,hr'.2.trans_lt ht.2⟩
  obtain ⟨_,_,ho⟩ := hf r hi
  have hle := (Real.log_le_log (sq_pos_of_pos hp) (pow_le_pow_left₀ hp.le hz 2)).trans
    (ho.bounds (hp.trans_le hz) hc')
  have hsr : s < r := lt_of_le_of_ne hr'.1 fun he => (hL.trans_le hle).ne (congrArg f he)
  refine ⟨r,⟨hsr,hi.2⟩,le_antisymm ?_ (he ▸ hle)⟩
  by_contra! h'
  obtain ⟨a,ha,ha'⟩ := retreat_below (hl r ⟨hsr,hi.2⟩) hsr h'
  obtain ⟨v,_,hv⟩ := hf a ⟨hs.1.trans ha.1,ha.2.trans hi.2⟩
  rw [hv.value,←he] at ha'
  have hv' := (sq_lt_sq₀ hp.le (norm_nonneg _)).mp
    ((Real.log_lt_log_iff (sq_pos_of_pos hp) (sq_pos_of_pos hv.pos)).mp ha')
  exact ha.2.not_ge (hmin a ⟨ha.1.le,ha.2.le.trans hr'.2⟩ v hv'.le hv.reaches)

end TruthMines.Results.StrongCosmicCensorship.Direct.Blueshift
