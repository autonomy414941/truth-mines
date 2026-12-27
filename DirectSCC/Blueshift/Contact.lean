module

public import DirectSCC.Blueshift.Move
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! # Causal frontiers selected by a logarithmic radius and a clock -/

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


def score (B : ℝ → ℝ) (t : ℝ) (z : Vec3) := Real.log (‖z‖^2) - B t

def touch (T : TimeOrientation G) (F : Vec3 → M) (x : ℝ → M) (B : ℝ → ℝ)
    (t : ℝ) (z : Vec3) : Prop :=
  0 < ‖z‖ ∧ T.Causal (F z) (x t) ∧ F z ≠ x t ∧
    ∀ (w : Vec3) (c : ℝ), 0 ≤ c → ∀ᶠ a in 𝓝[>] (0:ℝ),
      T.Causal (F (line z w a)) (x (t-a*c)) → score B (t-a*c) (line z w a) ≤ score B t z

variable {B : ℝ → ℝ}

lemma better (h : HasDerivAt B b t) (hz : 0 < ‖z‖)
    {c : ℝ} (hw : 0 < 2 * inner ℝ z w + b * c * ‖z‖^2) :
    ∀ᶠ a in 𝓝[>] (0:ℝ), score B t z < score B (t-a*c) (line z w a) := by
  have hd : HasDerivAt (fun a : ℝ => t - a*c) (-c) 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).mul_const c).const_sub t
  have he := h.comp_of_eq 0 hd (by simp)
  have hy : ‖line z w 0‖^2 ≠ 0 := by rw [line_zero]; positivity
  have hh := ((line_rate z w).norm_sq.log hy).sub he
  have hp : 0 < 2 * inner ℝ (line z w 0) w / ‖line z w 0‖^2 - b * -c := by
    rw [line_zero,sub_pos,lt_div_iff₀ (sq_pos_of_pos hz)]
    linarith
  have hi := increase hh hp
  change ∀ᶠ a in 𝓝[>] (0:ℝ), score B (t-0*c) (line z w 0) <
    score B (t-a*c) (line z w a) at hi
  simp only [line_zero,zero_mul,sub_zero] at hi
  exact hi

omit [T2Space M] in
lemma on_front (hf : ContMDiffAt I₃ I₄ ∞ F z) (hh : touch T F x B t z)
    (hb : HasDerivAt B b t) : ¬T.Chronological (F z) (x t) := by
  intro h
  have hp := hh.1
  have ha := better (z := z) (w := z) (c := 0) hb hp (by
    rw [real_inner_self_eq_norm_sq]; nlinarith [sq_pos_of_pos hp])
  have hl := (line_rate z z).continuousAt
  have hf' : ContinuousAt F (line z z 0) := by rw [line_zero];exact hf.continuousAt
  have hm : ∀ᶠ a in 𝓝 (0:ℝ), T.Chronological (F (line z z a)) (x t) := by
    have h' : T.Chronological (F (line z z 0)) (x t) := by rwa [line_zero]
    exact (hf'.comp hl).eventually h'.eventually_left
  obtain ⟨a,h1,h2,h3⟩ :=
    (ha.and ((hh.2.2.2 z 0 le_rfl).and (hm.filter_mono nhdsWithin_le_nhds))).exists
  exact h1.not_ge (h2 (by simpa using h3.causal))

abbrev ray (F : Vec3 → M) (z : Vec3) (k : Vec4) : TM := TotalSpace.mk' Vec4 (F z) k

abbrev reception (g : Geometry Vec4 M) (F : Vec3 → M) (x : ℝ → M) (t : ℝ)
    (z : Vec3) (k : Vec4) := -mom g (ray F z k) 1 (curveVelocity (I := I₄) x t)

abbrev initial (G : LorentzianMetric I₄ M) (F : Vec3 → M) (z : Vec3) (k : Vec4) :
    Vec3 →L[ℝ] ℝ := (G.form (F z) k).comp (mfderiv I₃ I₄ F z)

lemma start_momentum (w : Vec3) :
    mom g (ray F z k) 0 (mfderiv I₃ I₄ F z w) = initial g.G F z k w := by
  let H := fun q : TM => g.G.form q.1 q.2 (mfderiv I₃ I₄ F z w)
  exact congrArg H ((maximalGeodesicFlow g.D g.reg).initial (ray F z k))

def nullSignal (g : Geometry Vec4 M) (F : Vec3 → M) (x : ℝ → M) (t : ℝ)
    (z : Vec3) (k : Vec4) : Prop :=
  let u := ray F z k
  forward g u ∧ 1 ∈ g.times u ∧ g.G.form (F z) k k = 0 ∧ g.geo u 1 = x t

lemma advance_emitter (hf : ContMDiffAt I₃ I₄ ∞ F z)
    (hx : ContMDiffAt Iᵣ I₄ ∞ x t) (hs : nullSignal g F x t z k)
    (w : Vec3) (c : ℝ) (h : c * reception g F x t z k < initial g.G F z k w) :
    ∀ᶠ a in 𝓝[>] (0:ℝ), g.T.Causal (F (line z w a)) (x (t-a*c)) := by
  let u := ray F z k
  obtain ⟨hn,hv⟩ := move hf w
  obtain ⟨hy,hr⟩ := receive hx c
  have he : (F ∘ line z w) 0 = g.geo u 0 := by rw [comp_apply,line_zero,g.base_eq]
  have he' : x (t-0*c) = g.geo u 1 := by rw [zero_mul,sub_zero];exact hs.2.2.2.symm
  have hd : mom g u 1 (curveVelocity (I := I₄) (fun a => x (t-a*c)) 0) <
      mom g u 0 (curveVelocity (I := I₄) (F ∘ line z w) 0) := by
    rw [hr,hv,start_momentum]
    let H : Vec4 →L[ℝ] ℝ := g.G.form (g.geo u 1) (g.phase 1 u).2
    change H ((-c) • (curveVelocity (I := I₄) x t)) < _
    rw [map_smul,smul_eq_mul,neg_mul,←mul_neg]
    exact h
  exact advance_segment g hs.1 (g.time0 u) hs.2.1 zero_lt_one _ _ hn hy he he' hd

lemma compare (hh : touch g.T F x B t z)
    (hf : ContMDiffAt I₃ I₄ ∞ F z) (hx : ContMDiffAt Iᵣ I₄ ∞ x t)
    (hb : HasDerivAt B b t) (hs : nullSignal g F x t z k)
    (w : Vec3) (c : ℝ) (hc : 0 ≤ c) (hw : 0 < 2 * inner ℝ z w + b * c * ‖z‖^2) :
    initial g.G F z k w ≤ c * reception g F x t z k := by
  by_contra! h
  have ht := advance_emitter hf hx hs w c h
  obtain ⟨a,ha,ha',ha''⟩ := (ht.and ((better hb hh.1 hw).and (hh.2.2.2 w c hc))).exists
  exact ha'.not_ge (ha'' ha)

end TruthMines.Results.StrongCosmicCensorship.Direct.Blueshift
