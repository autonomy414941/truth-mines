module

public import TruthMines.Unlinking.Frame
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
/-! # Binary forms with a fixed maximizing direction -/

@[expose] public noncomputable section

open scoped Classical RealInnerProductSpace ENNReal NNReal
open Set Filter Topology MeasureTheory ProbabilityTheory WithLp Polynomial
namespace TruthMines.Unlinking


abbrev PairFn := ℝ → ℝ → ℝ

/-- x is private, s is shared. The x-axis is maximizing. -/
structure Binary (F : PairFn) (d : ℕ) : Prop where
  pos : 0 < d
  cont : Continuous (Function.uncurry F)
  nz : F 1 0 ≠ 0
  scale : ∀ r x s, F (r*x) (r*s) = r^d * F x s
  bound : ∀ x s, F x s ^ 2 ≤ F 1 0 ^ 2 * (x^2 + s^2)^d
  first : ∃ p : Polynomial ℝ, p.natDegree ≤ d ∧ ∀ t, F t 1 = p.eval t
  second : ∃ p : Polynomial ℝ, p.natDegree ≤ d ∧ ∀ t, F 1 t = p.eval t

def Separate (F : PairFn) := ∀ x s, F x s = F x 0

def sectionOf (f : V → ℝ) (v w : V) : PairFn := fun x s => f (x • v + s • w)
def OnLine (f : V → ℝ) (v : V) := ∀ z, f z = f (⟪v, z⟫ • v)

variable {v u w : V} {f g : V → ℝ} {d e : ℕ}

theorem toBinary (hf : Form f d) (hv : Peak f d v) (hw : ‖w‖ = 1) (h : ⟪v, w⟫ = 0) :
    Binary (sectionOf f v w) d := by
  obtain ⟨p, hp, hp'⟩ := hf.line v w
  obtain ⟨q, hq, hq'⟩ := hf.line w v
  refine ⟨hf.pos, hf.cont.comp (by fun_prop : Continuous
    fun a : ℝ × ℝ => a.1 • v + a.2 • w), by simpa [sectionOf] using hv.nz,
    ?_, ?_, ⟨p, hp, by simpa [sectionOf] using hp'⟩, ⟨q, hq, ?_⟩⟩
  · intro r x s
    simp [sectionOf, ← smul_smul, ← smul_add, hf.scale]
  · intro x s
    have hh := pow_le_pow_left₀ (abs_nonneg _) (hv.bound (x • v + s • w)) 2
    rw [sq_abs, mul_pow, sq_abs, pow_right_comm, norm_add_sq_real] at hh
    simpa [sectionOf, real_inner_smul_left, real_inner_smul_right, h, norm_smul, mul_pow,
      hw, hv.unit] using hh
  · intro t
    simp [sectionOf, add_comm v, hq']

theorem Frame.swap (h : Frame v u w) : Frame u v w :=
  ⟨h.nu, h.nv, h.nw, (real_inner_comm v u).trans h.vu, h.uw, h.vw⟩

theorem Frame.onLine (h : Frame v u w) (hi : Ignores f u)
    (hs : Separate (sectionOf f v w)) : OnLine f v := by
  intro z
  obtain ⟨a, rfl⟩ := h.isom.surjective z
  change f (a 1 • v + (a 2 • u + a 0 • w)) =
    f (⟪v, a 1 • v + (a 2 • u + a 0 • w)⟫ • v)
  rw [add_left_comm, hi]
  have hh := hs (a 1) (a 0)
  simpa [sectionOf, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    h.vu, h.vw, h.nv] using hh

def LeftStat (F : PairFn) (p : Triple) := F p.2.1 p.1
def RightStat (F : PairFn) (p : Triple) := F p.2.2 p.1

theorem Frame.independent (h : Frame v u w) (hf : Form f d) (hg : Form g e)
    (hu : Ignores f u) (hv : Ignores g v) (hi : IndepFun f g μ) :
    IndepFun (LeftStat (sectionOf f v w)) (RightStat (sectionOf g u w)) (triple γ) := by
  have hh := pullback hf.cont.measurable hg.cont.measurable hi h.distribution
  let a := fun p : Triple => p.2.1 • v + (p.2.2 • u + p.1 • w)
  have he : f ∘ a = LeftStat (sectionOf f v w) := by
    funext p
    unfold Function.comp a
    rw [add_left_comm, hu]
    rfl
  have he' : g ∘ a = RightStat (sectionOf g u w) := by
    funext p
    unfold Function.comp a
    rw [hv]
    rfl
  rw [← he, ← he']
  exact hh

end TruthMines.Unlinking
