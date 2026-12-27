module

public import DirectSCC.Blueshift.Selection

/-! # Finding a late supporting light cone from the unbounded initial past -/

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
    (i : Fin E.numEnds)

def distant (T : TimeOrientation G) (F : Vec3 → M) (x : ℝ → M) : Prop :=
  ∀ L : ℝ, ∃ t ∈ Ioo (0:ℝ) 1, ∃ z : Vec3, L < ‖z‖ ∧ T.Causal (F z) (x t)

include D in
lemma late (hx : T.IsFutureTimelikeCurveOn (Ioo 0 1) x)
    (h : distant T (position E m i) x) {s : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) (L : ℝ) :
    ∃ t ∈ Ioo s 1, ∃ z, L < ‖z‖ ∧ T.Causal (position E m i z) (x t) := by
  obtain ⟨R,hR⟩ := bounded_at D i (x s)
  obtain ⟨t,ht,z,hz,hc⟩ := h (max R L)
  obtain ⟨hz',hz''⟩ := max_lt_iff.mp hz
  refine ⟨t,⟨?_,ht.2⟩,z,hz'',hc⟩
  exact lt_of_not_ge fun hle => hz'.not_ge
    (hR z (Relation.ReflTransGen.trans hc (follow hx ht.1 hs.2 hle)))

include D in
lemma late_contact (hx : T.IsFutureTimelikeCurveOn (Ioo 0 1) x)
    (h : distant T (position E m i) x)
    {B : ℝ → ℝ} {C : ℝ} (hc : ContinuousOn B (Ioo 0 1))
    (hb : ∀ t ∈ Ioo (0:ℝ) 1, 0 ≤ B t ∧ B t ≤ C)
    {s : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) (L : ℝ) :
    ∃ t ∈ Ioo s 1, ∃ z, L < ‖z‖ ∧ touch T (position E m i) x B t z ∧
      ∀ y, T.Causal (position E m i y) (x t) → ‖y‖ ≤ ‖z‖ := by
  obtain ⟨u,hu,y,_,hy⟩ := h 0
  let a := max u s
  have ha : a ∈ Ioo (0:ℝ) 1 :=
    ⟨lt_max_of_lt_left hu.1,max_lt hu.2 hs.2⟩
  obtain ⟨r,hr⟩ := bounded_at D i (x a)
  let R := max r (max L (E.R₀+1))
  have hR : E.R₀ + 1 ≤ R := (le_max_right _ _).trans (le_max_right _ _)
  have hp : 0 < R := (lt_trans E.hR₀_pos (lt_add_one E.R₀)).trans_le hR
  obtain ⟨t,ht,w,hw,hwt⟩ := late D i hx h ha (max R (R^2 * Real.exp C + 1))
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hw
  have hi : Icc a t ⊆ Ioo (0:ℝ) 1 := fun _ h => ⟨ha.1.trans_le h.1,h.2.trans_lt ht.2⟩
  have hm := compact_visible D i hx ha.1 ht.2 hR
  have hv : (t,w) ∈ visible T (position E m i) x a t R :=
    ⟨right_mem_Icc.mpr ht.1.le,h₁.le,hwt⟩
  have hb' : ∀ l ∈ Icc a t, 0 ≤ B l ∧ B l ≤ C := fun l hl => hb l (hi hl)
  have hl : R^2 * Real.exp C < ‖w‖^2 := by nlinarith [sq_nonneg (‖w‖-1)]
  obtain ⟨l,z,hz,hle,hmax⟩ := far_score hb' hm hp (hc.mono hi) hl hv
  obtain ⟨⟨ha',ht'⟩,_,hz'⟩ := hz
  have hlt : a < l := by
    refine lt_of_le_of_ne ha' ?_
    intro he
    change a = l at he
    change T.Causal (position E m i z) (x l) at hz'
    rw [← he] at hz'
    exact hle.not_ge ((hr z hz').trans (le_max_left _ _))
  have hh := ht'.trans_lt ht.2
  have hn : position E m i z ≠ x l := by
    intro he
    have hij := hy.trans_chronological (chronology hx hu.1 hh ((le_max_left u s).trans_lt hlt))
    exact D.achronal_slice _ ⟨_,rfl⟩ _ ⟨_,he⟩ hij
  refine ⟨l,⟨(le_max_right u s).trans_lt hlt,hh⟩,z,
    ((le_max_left L _).trans (le_max_right _ _)).trans_lt hle,
    touched hmax hlt ht' hle (hp.trans hle) hz' hn,?_⟩
  intro v hv
  by_contra! hv'
  have hw' := isMaxOn_iff.mp hmax (l,v) ⟨⟨ha',ht'⟩,(hle.trans hv').le,hv⟩
  change Real.log (‖v‖^2) - B l ≤ Real.log (‖z‖^2) - B l at hw'
  exact (Real.log_lt_log (sq_pos_of_pos (hp.trans hle))
    (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mpr hv')).not_ge (by linarith)

end TruthMines.Results.StrongCosmicCensorship.Direct.Blueshift
