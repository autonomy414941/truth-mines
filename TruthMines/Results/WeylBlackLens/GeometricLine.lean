module

public import TruthMines.Results.WeylBlackLens.Faces
public import TruthMines.Results.WeylBlackLens.OpenRod
public import TruthMines.Results.WeylBlackLens.PolarGauge
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# One constant matrix normalizes the primitives of both infinite axes
-/

@[expose] public section

namespace TruthMines.Results.WeylBlackLens

noncomputable section

open Set Filter Topology
open scoped Matrix Matrix.Norms.Frobenius
open Matrix
open TruthMines.Results.VacuumLens

namespace Line

variable {c : Line} {w : Weyl} {S : Finset ℝ} {k : ℝ}

/-- The two projected columns encode the three constants visible to
the paired transport at infinity. -/
def offsetMatrix (p q f : ℝ) : Mat := !![0,q,p;0,0,f;0,0,0]

theorem change (T : Mat) (n : Vec) (w : Weyl) (x : ℝ) :
    (Rod.build w T n).b x = (Rod.build w 0 n).b x - Rod.project n T := by
  simp only [Rod.build,map_zero,sub_zero,sub_right_comm]

theorem projected_left (p q f : ℝ) :
    Rod.project End.left.unit (offsetMatrix p q f) = ![p,f,0] := by
  ext i
  rw [Rod.project_eq,Rod.dual_unit,End.unit,mulVec_single_one]
  fin_cases i <;> simp [offsetMatrix,End.index]

theorem projected_right (p q f : ℝ) :
    Rod.project End.right.unit (offsetMatrix p q f) = ![q,0,0] := by
  ext i
  rw [Rod.project_eq,Rod.dual_unit,End.unit,mulVec_single_one]
  fin_cases i <;> simp [offsetMatrix,End.index]

theorem normalize {l : Mat → Line} (h : ∀ T, (l T).Raw w S)
    (ho : ∀ T d, (l T).outer d = Rod.build w T (End.unit d)) :
    ∃ T, (l T).Regular w S := by
  obtain ⟨p,q,f,hh⟩ := (h 0).offsets
  let T := offsetMatrix p q f
  refine ⟨T,h T,fun k => ?_⟩
  have hl (r : ℝ) : (l T).atEnd k .left r = (l 0).atEnd k .left r - ![p,f,0] := by
    dsimp only [atEnd,T]
    rw [ho,ho,change,projected_left]
  have hr (r : ℝ) : (l T).atEnd k .right r = (l 0).atEnd k .right r - ![q,0,0] := by
    dsimp only [atEnd,T]
    rw [ho,ho,change,projected_right]
  constructor
  · simpa [hl] using! (hh k).left.sub_const p
  · simpa [hr] using! (hh k).right.sub_const q
  · have ha := (hh k).angle.sub_const f
    rw [sub_self] at ha
    apply ha.congr
    intro r
    simp [hl,hr,sub_right_comm]

end Line

/-! ## Construction of all boundary charts from the finite lists and metric -/

namespace VacuumExterior

variable {w : Weyl} {e : Pattern} {x i j : ℝ} {d : End}

/-- The additive constants are the same throughout the construction.
No freedom to postulate potentials on an individual rod is needed. -/
def chart (w : Weyl) (e : Pattern) (m : Collar) (T : Mat) : Line where
  atRod x := Rod.build w T (e.n x)
  beside d i := Rod.build w T (e.face d i)
  outer d := Rod.build w T d.unit
  collar := m
  angles := e.angles

theorem open_point (h : VacuumExterior w e) (hx : x ∉ e.endpoints) (T : Mat) :
    (Rod.build w T (e.n x)).Open w e.endpoints x := by
  have he := h.openRod x hx
  exact ⟨h.vacuum,hx,Rod.dual_pair he.nonzero,he.continuous,he.ker,
    isUnit_iff_ne_zero.mpr he.rank⟩

theorem open_interval (h : VacuumExterior w e) (hx : x ∉ e.endpoints) (T : Mat) :
    (Rod.build w T (e.n x)).Regular w x := by
  obtain ⟨_,hp,_⟩ := h.polar
  apply Rod.build_regular hp.axisBound
  unfold Rod.Open.Nearby
  filter_upwards [h.local_n hx] with z hz
  rw [← hz.2]
  exact h.open_point hz.1 T

theorem raw (h : VacuumExterior w e) {m : Collar} (hm : m.Regular w) (T : Mat) :
    (chart w e m T).Raw w e.endpoints where
  vac := h.vacuum
  origin := h.zero
  control := hm
  flat := h.flat
  rod _ hx := h.open_interval hx T
  constant _ hx := (h.local_n hx).mono fun _ hz => congrArg (Rod.build w T) hz.2
  side d _ hi := (h.face_n d hi).mono fun _ hz => congrArg (Rod.build w T) hz.2
  junction d i hi := ⟨Rod.build_frame (h.face_nonzero d hi),
    (Rod.build_cont h.vacuum.toChart hm.axisBound T (e.face d i)).continuousAt⟩
  endRod d := (h.at_infinity d).mono fun _ hx => congrArg (Rod.build w T) hx
  endFrame d := ⟨rfl,Rod.dual_unit d⟩

theorem horizon_faces (hh : 0 < e.h) :
    e.face .right 0 = e.generator ∧ e.face .left e.h = e.generator := by
  have he (z : ℝ) (hl : 0 < z) (hr : z < e.h) : e.n z = e.generator := by
    simp [Pattern.n,hl.not_gt,hr.not_gt]
  constructor
  · have hc : Tendsto e.n (𝓝[>] 0) (𝓝 e.generator) := by
      apply tendsto_const_nhds.congr'
      filter_upwards [self_mem_nhdsWithin,(eventually_lt_nhds hh).filter_mono
        nhdsWithin_le_nhds] with z hz hu
      exact (he _ hz hu).symm
    exact hc.limUnder_eq
  · have hc : Tendsto e.n (𝓝[<] e.h) (𝓝 e.generator) := by
      apply tendsto_const_nhds.congr'
      filter_upwards [self_mem_nhdsWithin,(eventually_gt_nhds hh).filter_mono
        nhdsWithin_le_nhds] with z hz hu
      exact (he _ hu hz).symm
    exact hc.limUnder_eq

theorem line (h : VacuumExterior w e) :
    ∃ m T, (chart w e m T).Regular w e.endpoints ∧ Horizon w (chart w e m T) e.h := by
  obtain ⟨K,hK,hzero⟩ := h.polar
  let m := Polar.gauge K e.generator
  have hm : m.Regular w := Polar.control hK
  have hs (hh : 0 < e.h) : m.difference = 0 := by
    simp [m,hzero hh,Polar.gauge,Polar.primitive,Polar.integral]
  obtain ⟨T,ht⟩ := Line.normalize (h.raw hm) (fun _ _ => rfl)
  refine ⟨m,T,ht,h.length,?_,h.segment,h.puncture⟩
  intro hh
  obtain ⟨hl,hr⟩ := horizon_faces hh
  exact ⟨congrArg (Rod.build w T) (hl.trans hr.symm),
    show e.face .right 0 0 = 1 by rw [hl,h.time],hs hh⟩

end VacuumExterior

/-! ## The auxiliary variables in the spectral theorem are computed from the chart -/

namespace VacuumExterior

variable {w : Weyl} {e : Pattern} {x i j : ℝ} {d : End}

/-- Parameters which occur in the final rational problem. Their values are
read from the reconstructed fields or from the diagram. -/
def completed (w : Weyl) (c : Line) (e : Pattern) (d : End) : Side where
  sites := (e.chain d).sites
  rod := (e.chain d).rod
  tip := (e.chain d).tip
  lapse i := lapse w (d.height e.h i)
  p := (c.outer d).b (d.height e.h (e.chain d).tip) 0
  f := (c.outer d).b (d.height e.h (e.chain d).tip) d.other.index
  offset := limUnder atTop (fun x => x - w.g (0,d.height e.h x) d.other.index d.other.index)

def enrich (w : Weyl) (c : Line) (e : Pattern) : Rods :=
  ⟨e.h,completed w c e .left,completed w c e .right,
    (e.left.rod (e.left.previous e.h e.left.tip)).2⟩

theorem complete_side (w : Weyl) (c : Line) (e : Pattern) (d : End) :
    d.chain (enrich w c e) = completed w c e d := by cases d <;> rfl

theorem full_axes (h : VacuumExterior w e) (m : Collar) (T : Mat) (d : End) :
    Axes w (chart w e m T) (enrich w (chart w e m T) e) d := by
  have ha := h.ends d
  constructor <;> simp only [End.sites,complete_side]
  · exact ⟨ha.far,ha.primitive,fun _ hi _ hj hlt hm => ha.basis _ hi _ hj ⟨hlt,hm⟩⟩
  · exact ha.start
  · exact ha.last
  · exact ha.bounds
  · exact fun _ hi => h.outward (d := d) hi
  · intro i hi j hj hab
    exact congrArg (Rod.build w T) ((h.outward (d := d) hi).trans (h.inward hi hj hab).symm)
  · have he : rotation d.standard = d.unit := by
      cases d <;> ext i <;> fin_cases i <;>
        norm_num [rotation,End.standard,End.unit,End.index,Pi.single_apply]
    exact congrArg (Rod.build w T) ((h.outward ha.last).trans ((congrArg rotation ha.far).trans he))
  · exact ha.fixed
  · exact ha.outer
  · exact fun _ => ⟨rfl,rfl⟩

theorem last_direction (h : VacuumExterior w e) (hi : i ∈ e.left.sites.erase e.left.tip)
    (hm : ∀ j ∈ e.left.sites.erase e.left.tip, j ≤ i) :
    e.left.rod i = (1,(e.left.rod (e.left.previous e.h e.left.tip)).2) := by
  have he := h.ends .left
  obtain ⟨hn,hg⟩ := Finset.mem_erase.mp hi
  obtain ⟨hb,ht⟩ : e.h ≤ i ∧ i ≤ e.left.tip := he.bounds _ hg
  have hl := ht.lt_of_ne hn
  have ha : adjacent e.left.sites i e.left.tip := by
    refine ⟨hl,fun j hj => ?_⟩
    rcases lt_or_ge j e.left.tip with hh|hh
    · exact Or.inl (hm j (Finset.mem_erase.mpr ⟨hh.ne,hj⟩))
    exact Or.inr hh
  have hh := he.basis _ hg _ he.last ha
  rw [he.far] at hh
  simp only [index,End.standard,mul_one,mul_zero,sub_zero] at hh
  have hp : 0 ≤ (e.left.rod i).1 := by
    rcases (he.primitive i hg).2 with a|a
    · exact a.le
    · exact a.1.ge
  have hi₁ : (e.left.rod i).1 = 1 := by
    change (e.left.rod i).1.natAbs = 1 at hh
    omega
  have hi₂ := before_site hg hb hl (fun j hj hj' => hm j (Finset.mem_erase.mpr ⟨hj'.ne,hj⟩))
  rw [hi₂,← hi₁]

end VacuumExterior

end

end TruthMines.Results.WeylBlackLens
