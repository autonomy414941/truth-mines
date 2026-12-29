module
public import TruthMines.Results.MyersPerryRigidity.VacuumBridge
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.HorizonJetsAndCalibration

/-! Interface between the exterior Killing construction and taking a compact
closure on the time quotient. A signed tube supplies smooth coordinates.
Only its exterior half, including the limiting horizon, is isometric. -/
@[expose] public noncomputable section
open TruthMines.Results.FiveDimDegenerateHawkingRigidity
open scoped ContDiff
open Set
namespace TruthMines.Results.MyersPerryRigidity

open Filter Topology

def radius (x : Vec5) : ℝ := r (coords x)
def band (l u : ℝ) : Set Vec5 := {x | l < radius x ∧ radius x < u}
def horizon : Set Vec5 := {x | radius x = 1}
def translate (t : ℝ) (x : Vec5) := x + t • basisVec5 0
def stationaryOn (Z : VecField5) (S : Set Vec5) : Prop :=
  ∀ x ∈ S, ∀ t : ℝ, Z (translate t x) = Z x

/-- Signed product coordinates before proving any isometry. -/
structure SignedTube where
  width : ℝ
  pos : 0 < width
  region : Set Vec5
  open_region : IsOpen region
  chart : ℝ × Vec5 → Vec5
  inverse : Vec5 → ℝ × Vec5
  smooth_chart : ContDiffOn ℝ ∞ chart (Ioo (-width) width ×ˢ horizon)
  smooth_inverse : ContDiffOn ℝ ∞ inverse region
  coordinates : MapsTo chart (Ioo (-width) width ×ˢ horizon) region
  inverse_mem : MapsTo inverse region (Ioo (-width) width ×ˢ horizon)
  left : LeftInvOn inverse chart (Ioo (-width) width ×ˢ horizon)
  right : RightInvOn inverse chart region
  zero : ∀ p ∈ horizon, chart (0,p) = p
  exterior : ∀ s ∈ Ioo (-width) width, ∀ p ∈ horizon, 1 < radius (chart (s,p)) ↔ 0 < s
  time_chart : ∀ t, ∀ s ∈ Ioo (-width) width, ∀ p ∈ horizon,
    translate t (chart (s,p)) = chart (s, translate t p)

/-- The smooth normalized product action. Isometry will follow on
one side after applying the coupled estimate. -/
structure NormalFlow (m : Sym2Field5) (V : VecField5) extends SignedTube where
  N : VecField5
  smooth_N : ContDiffOn ℝ ∞ N horizon
  initial : ∀ p ∈ horizon, HasDerivAt (fun s => chart (s,p)) (N p) 0
  null : ∀ p ∈ horizon, quadForm5 (m p) (N p) = 0
  pairing : ∀ p ∈ horizon, bilinForm5 (m p) (V p) (N p) = 1
  time_pos : ∀ p ∈ horizon, 0 < V p 0
  tangent : ∀ p ∈ horizon, fderiv ℝ radius p (V p) = 0
  normal : ∀ p ∈ horizon, ∀ u, fderiv ℝ radius p u = 0 → bilinForm5 (m p) (V p) u = 0
  flow : ℝ → Vec5 → Vec5
  smooth_flow : ContDiffOn ℝ ∞ (fun y : ℝ × Vec5 => flow y.1 y.2) (univ ×ˢ region)
  flow_zero : ∀ x ∈ region, flow 0 x = x
  flow_add : ∀ t u, ∀ x ∈ region, flow (t+u) x = flow t (flow u x)
  generates : ∀ x ∈ region, ∀ t, HasDerivAt (fun u => flow u x) (V (flow t x)) t
  commutes : ∀ t u, ∀ x ∈ region, flow t (translate u x) = translate u (flow t x)
  preserves_horizon : ∀ t, MapsTo (flow t) horizon horizon
  product : ∀ t, ∀ s ∈ Ioo (-width) width, ∀ p ∈ horizon,
    flow t (chart (s,p)) = chart (s, flow t p)

/-- The common tube retained for the compact closure after restriction.
The width and the radial band inside may depend on the metric. -/
structure HorizonTube (m : Sym2Field5) (V : VecField5) (δ : ℝ) extends NormalFlow m V where
  inside : region ⊆ band (1-δ) (1+δ)
  covers : ∃ ε : ℝ, 0 < ε ∧ band (1-ε) (1+ε) ⊆ region
  isometry : ∀ t, ∀ x ∈ region, 1 ≤ radius x → ∀ u v,
    bilinForm5 (m (flow t x)) (fderiv ℝ (flow t) x u) (fderiv ℝ (flow t) x v) =
      bilinForm5 (m x) u v

theorem coords_translate (t : ℝ) (x : Vec5) : coords (translate t x) = shift t (coords x) := by
  simp [translate, shift, coords_basis]

theorem translate_horizon (t : ℝ) : MapsTo (translate t) horizon horizon := by
  intro p hp
  change r (coords (translate t p)) = 1
  rw [coords_translate]
  simpa [r, shift, e] using (show r (coords p) = 1 from hp)

namespace HorizonTube
variable {m : Sym2Field5} {V : VecField5} {δ : ℝ} (D : HorizonTube m V δ)

theorem contains : horizon ⊆ D.region := by
  intro p hp
  rw [← D.zero p hp]
  exact D.coordinates ⟨⟨neg_lt_zero.mpr D.pos, D.pos⟩, hp⟩

theorem preserves_exterior (t : ℝ) :
    MapsTo (D.flow t) (D.region ∩ {x | 1 < radius x}) (D.region ∩ {x | 1 < radius x}) := by
  rintro x ⟨hx,hr⟩
  have h := D.inverse_mem hx
  have he : D.chart ((D.inverse x).1, (D.inverse x).2) = x := D.right hx
  rw [← he, D.product t _ h.1 _ h.2]
  have hp := D.preserves_horizon t h.2
  exact ⟨D.coordinates ⟨h.1,hp⟩, (D.exterior _ h.1 _ hp).mpr
    ((D.exterior _ h.1 _ h.2).mp (he.symm ▸ (show 1 < radius x from hr)))⟩

theorem normal_flow (t : ℝ) {p : Vec5} (hp : p ∈ horizon) :
    fderiv ℝ (D.flow t) p (D.N p) = D.N (D.flow t p) := by
  have hf : ContDiffOn ℝ ∞ (D.flow t) D.region :=
    D.smooth_flow.comp (contDiffOn_const.prodMk contDiffOn_id)
      (fun _ hx => ⟨mem_univ t, hx⟩)
  have hdf := ((hf.contDiffAt (D.open_region.mem_nhds (D.contains hp))).differentiableAt
    (by simp)).hasFDerivAt
  have he := D.initial p hp
  have hdf' : HasFDerivAt (D.flow t) (fderiv ℝ (D.flow t) p) (D.chart (0,p)) := by
    rw [D.zero p hp]
    exact hdf
  have hd := hdf'.comp_hasDerivAt (0 : ℝ) he
  refine (hd.congr_of_eventuallyEq ?_).unique (D.initial _ (D.preserves_horizon t hp))
  filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr D.pos) D.pos] with s hs
  exact (D.product t s hs p hp).symm

theorem normal_time (t : ℝ) {p : Vec5} (hp : p ∈ horizon) :
    D.N (translate t p) = D.N p := by
  have hd := (D.initial p hp).add_const (t • basisVec5 0)
  refine (D.initial _ (translate_horizon t hp)).unique (hd.congr_of_eventuallyEq ?_)
  filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr D.pos) D.pos] with s hs
  exact (D.time_chart t s hs p hp).symm

/-- The auxiliary Riemannian form uses g(·,N) on the horizon. In the
canonical geodesic construction this covector restricts to ω. -/
def sectionForm (x u v : Vec5) : ℝ :=
  bilinForm5 (m x) u v + bilinForm5 (m x) u (D.N x) * bilinForm5 (m x) v (D.N x)

theorem flow_sectionForm (t : ℝ) {p : Vec5} (hp : p ∈ horizon) (u v : Vec5) :
    D.sectionForm (D.flow t p) (fderiv ℝ (D.flow t) p u) (fderiv ℝ (D.flow t) p v) =
      D.sectionForm p u v := by
  have h := D.isometry t p (D.contains hp) (le_of_eq (show radius p = 1 from hp).symm)
  unfold sectionForm
  rw [← D.normal_flow t hp, h, h, h]

variable {g : MetricField} {U : Set E} (B : HorizonTube (g ∘ coords) V δ)

theorem time_sectionForm (hg : StationaryVacuum g U) (t : ℝ) {p : Vec5} (hp : p ∈ horizon)
    (u v : Vec5) : B.sectionForm (translate t p) u v = B.sectionForm p u v := by
  unfold sectionForm
  simp only [Function.comp_apply, B.normal_time t hp, coords_translate,
    hg.stationary t (coords p) (hg.covers _ (le_of_eq (show radius p = 1 from hp).symm))]

theorem positive_sectionForm (hg : StationaryVacuum g U) {p : Vec5} (hp : p ∈ horizon)
    (v : Vec5) (hv : fderiv ℝ radius p v = 0) (hne : v ≠ 0) :
    0 < B.sectionForm p v v := by
  let M := g (coords p)
  have hmem := hg.covers (coords p) (le_of_eq (show radius p = 1 from hp).symm)
  have hsym : M.IsSymm := hg.symmetric _ hmem
  let a := v 0 / V p 0
  let u := v + (-a) • V p
  have hu : u 0 = 0 := by
    simp only [u, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, neg_mul, a,
      div_mul_cancel₀ _ (B.time_pos p hp).ne', add_neg_cancel]
  have hn : bilinForm5 M (V p) v = 0 := B.normal p hp v hv
  have hnn : bilinForm5 M (V p) (V p) = 0 := B.normal p hp _ (B.tangent p hp)
  have he : bilinForm5 M u u = bilinForm5 M v v := by
    unfold u
    rw [bilinForm5_add_left, bilinForm5_smul_left, bilinForm5_symm hsym v,
      bilinForm5_add_left, bilinForm5_smul_left, hn,
      bilinForm5_symm hsym (V p), bilinForm5_add_left, bilinForm5_smul_left,
      bilinForm5_symm hsym v (V p), hn, hnn]
    ring
  change 0 < bilinForm5 M v v + bilinForm5 M v (B.N p) * bilinForm5 M v (B.N p)
  rw [← he]
  by_cases hz : u = 0
  · have ha : a ≠ 0 := fun hh => hne (by simpa [u,hh] using hz)
    have hrep : v = a • V p := by
      apply sub_eq_zero.mp
      simpa [u,neg_smul,sub_eq_add_neg] using hz
    have hpair : bilinForm5 M (V p) (B.N p) = 1 := B.pairing p hp
    rw [hz, hrep, bilinForm5_smul_left, hpair, mul_one]
    simpa [bilinForm5] using mul_self_pos.mpr ha
  · have hpos : 0 < bilinForm5 M u u :=
      hg.spatial _ hmem (coords u) hu (fun hh => hz (coords.injective (hh.trans (map_zero coords).symm)))
    exact add_pos_of_pos_of_nonneg hpos (mul_self_nonneg _)

end HorizonTube

end TruthMines.Results.MyersPerryRigidity
