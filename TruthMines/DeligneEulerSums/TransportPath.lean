module

public import TruthMines.DeligneEulerSums.PathExpansion
public import TruthMines.DeligneEulerSums.Specialization
public import TruthMines.Core.NumberTheory.Transcendence.MixedTate.Hoffman.KZPath
import TruthMines.Core.NumberTheory.Transcendence.MixedTate.Hoffman.Spanning

/-!
# An ordinary endpoint and its two paths

Use poles 0 and 1/ξ, with ordinary base point 1. We first change the
initial tangent from 1/ξ to 1. This changes only coefficients ending
in the letter X. Joining to the scaled associator gives the path out
of the other puncture, with the original associator as transition.
-/

@[expose] public section
noncomputable section

namespace TruthMines.DeligneEulerSums

open TruthMines.Core.NumberTheory.Transcendence Curves Series
open MixedTate.Hoffman Arithmetic Tangent

/-- A nonzero endpoint in the closed disk, with a choice of logarithm. -/
structure Mark where
  ξ : ℂˣ
  small : ‖(ξ:ℂ)‖ ≤ 1
  avoid : (ξ:ℂ) ≠ 1
  log : ℂ
  branch : Complex.exp log = (ξ:ℂ)

namespace Mark

variable (m : Mark)

def p := liPole m.ξ
def origin : Endpoint ℂ := (0, m.ξ⁻¹)
def second : Endpoint ℂ := ((m.ξ:ℂ)⁻¹, -m.ξ⁻¹)
def base : Endpoint ℂ := (1, -1)

theorem clear : Clear m.p := liPole_clear m.ξ m.small

theorem base_mem : (1:ℂ) ∈ poleDomain m.p := by
  rw [mem_poleDomain]
  intro i
  cases i <;> simp [p, eq_comm, m.avoid]

/-- Word series from the scaled tangent at zero to the ordinary point. -/
def path : U ℂ :=
  ⟨straight m.p, (traverse_straight m.clear).aug⟩ * circ m.log false

theorem traverse : IsTraverse m.p m.origin base m.path.val := by
  have hd := IsTraverse.change_direction m.p m.origin (0, 1) rfl m.log (by
    simp [origin, m.branch])
  rw [residue_eq_X m.p m.origin.1 false rfl] at hd
  exact (traverse_straight m.clear).mul hd

theorem join : IsTraverse m.p m.origin m.second associator := by
  have ha := associator_traverse.affine (q := m.p) id m.ξ⁻¹ 0 (by
    intro b; cases b <;> simp [p])
  simpa [poleAffine, origin, second] using ha

theorem letter_X : m.path.val [false] = m.log := by
  change (straight m.p * (circ m.log false).val) [false] = _
  rw [Series.mul_singleton, straight_letter m.clear false (.inl rfl),
    (traverse_straight m.clear).aug, circ_leading _ false false]
  simp

theorem letter_Y : Complex.exp (m.path.val [true]) = 1 - m.ξ.val := by
  rw [m.traverse.exp_single]
  have h : (1:ℂ) ≠ (m.ξ:ℂ)⁻¹ := by simpa [eq_comm] using m.avoid
  have h' : (0:ℂ) ≠ (m.ξ:ℂ)⁻¹ := (inv_ne_zero m.ξ.ne_zero).symm
  change (if (1:ℂ) = (m.ξ:ℂ)⁻¹ then ((-1 : ℂˣ):ℂ) else 1 - (m.ξ:ℂ)⁻¹) /
    (if (0:ℂ) = (m.ξ:ℂ)⁻¹ then ((m.ξ⁻¹ : ℂˣ):ℂ) else 0 - (m.ξ:ℂ)⁻¹) = _
  rw [ite_eq_right h, ite_eq_right h']
  field_simp
  ring

theorem unchanged {w : List Bool} (hw : w.getLast? ≠ some false) :
    m.path.val w = straight m.p w := by
  change (straight m.p * (circ m.log false).val) w = _
  rw [mul_apply _ _ (by trivial), Finset.sum_eq_single_of_mem (w,[]) (by simp)]
  · have h : (circ m.log false).val [] = 1 := (circ m.log false).property
    simp only [h, mul_one]
  rintro ⟨u,v⟩ h ne
  have he : u ++ v = w := mem_splits.mp h
  have hv : v ≠ [] := by rintro rfl; simp at he; simp [he] at ne
  have hl : v.getLast? = some true := by
    have hu : v.getLast? ≠ some false := by
      intro hf
      exact hw (by rw [← he]; simp [hf])
    cases v with
    | nil => contradiction
    | cons b v => simpa [List.getLast?_cons] using hu
  have h0 := exp_residue_vanish m.p 0 m.log v true (List.mem_of_getLast? hl) (by simp [p])
  rw [residue_eq_X m.p 0 false rfl] at h0
  exact mul_eq_zero_of_right _ h0

theorem evaluation {s : List ℕ} (hs : Positive s) :
    m.path.val (word s) = (-1:ℂ)^s.length * multipleLi m.ξ s := by
  rw [m.unchanged (w := word s) (code_end s.reverse)]
  exact Expansion.straight_multipleLi m.small m.avoid hs

def transition : U ℂ := ⟨associator, associator_traverse.aug⟩

def paths (b : Bool) : U ℂ := if b then m.path * transition⁻¹ else m.path

def endpt (b : Bool) : Endpoint ℂ := if b then m.second else m.origin

theorem paths_traverse (b) : IsTraverse m.p (m.endpt b) base (m.paths b).val := by
  cases b
  · exact m.traverse
  · exact m.traverse.mul m.join.inverse

theorem paths_axis (i b) : axis i (m.paths b) = axis i m.path := by
  have h : axis i transition = 1 := by
    rw [← map_one (axis i)]
    apply axis_eq
    intro n
    cases n with
    | zero =>
      have hn (a : U ℂ) : a.val [] = 1 := a.property
      exact (hn transition).trans (hn 1).symm
    | succ n =>
      change associator _ = _
      rw [associator_kz.replicate i (Nat.succ_ne_zero _)]
      simp [List.replicate_succ]
  cases b <;> simp [paths, h]

def model : LoopModel where
  t := period
  nz := tatePeriod_ne_zero
  L b := m.paths b * circ period b * (m.paths b)⁻¹
  B := m.paths
  inter _ := (inv_mul_cancel_right _ _).symm
  norm i j k := (m.paths_axis i j).trans (m.paths_axis i k).symm

theorem model_A : m.model.A.val = associator := by
  have e : m.model.A = transition := by simp [LoopModel.A, model, paths]
  rw [e]; rfl

theorem loop (b) : IsTraverse m.p base base (m.model.L b).val := by
  have hb : (m.endpt b).1 = m.p b := by cases b <;> rfl
  have ht := m.paths_traverse b
  exact (ht.mul (IsTraverse.inertia _ _ b hb)).mul ht.inverse

theorem loops (q : Bool ↪ ℂ) (hq : q = m.p) (z : poleDomain q) (hz : (z : ℂ) = 1) (b) :
    ∃ γ : πpath z z, poleHolonomy q .top γ = (m.model.L b).val := by
  subst q
  obtain rfl : z = ⟨1,m.base_mem⟩ := Subtype.ext hz
  exact (IsTraverse.ordinary_iff (x := base) (y := base) m.base_mem m.base_mem).mp (m.loop b)

end Mark

end TruthMines.DeligneEulerSums
