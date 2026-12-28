module

public import TruthMines.Results.WeylBlackLens.Statement.Boundary
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Changing units after recovering the mass from the exterior
-/

@[expose] public section

namespace TruthMines.Results.WeylBlackLens

noncomputable section

open Set Filter Topology
open scoped Matrix Matrix.Norms.Frobenius
open Matrix
open TruthMines.Results.VacuumLens

section

/-- Physical length corresponding to one normalized length. Doubled
Weyl coordinates have units of length squared. -/
structure MassScale where
  r : ℝ
  pos : 0 < r

namespace MassScale

variable (s : MassScale)

def μ := s.r^2

theorem positive : 0 < s.μ := sq_pos_of_pos s.pos

def up (x : ℝ) := s.μ * x

def down (x : ℝ) := x / s.μ

@[simp] theorem down_zero_iff {x : ℝ} : s.down x = 0 ↔ x = 0 := by
  simp [down,div_eq_zero_iff,s.positive.ne']

@[simp] theorem up_down (x : ℝ) : s.up (s.down x) = x := mul_div_cancel₀ _ s.positive.ne'

@[simp] theorem down_up (x : ℝ) : s.down (s.up x) = x := mul_div_cancel_left₀ _ s.positive.ne'

theorem all_down {P : ℝ → Prop} (h : ∀ x, P (s.down x)) : ∀ x, P x :=
  fun x => by simpa using! h (s.up x)

theorem down_inj : Function.Injective s.down :=
  Function.LeftInverse.injective s.up_down

@[simp] theorem down_le {x y : ℝ} : s.down x ≤ s.down y ↔ x ≤ y :=
  div_le_div_iff_of_pos_right s.positive

@[simp] theorem down_lt {x y : ℝ} : s.down x < s.down y ↔ x < y :=
  div_lt_div_iff_of_pos_right s.positive

theorem up_sub (x y : ℝ) : s.up (s.down x-y) = x-s.up y := by
  unfold up
  rw [mul_sub,down,mul_div_cancel₀ _ s.positive.ne']

theorem far : Tendsto s.up atTop atTop := tendsto_id.const_mul_atTop s.positive

theorem near (i : ℝ) : Tendsto s.up (𝓝[≠] (s.down i)) (𝓝[≠] i) := by
  rw [tendsto_nhdsWithin_iff]
  refine ⟨?_,?_⟩
  · have ht : Continuous s.up := by unfold up; fun_prop
    simpa using! (ht.tendsto (s.down i)).mono_left
      (nhdsWithin_le_nhds (s := {s.down i}ᶜ))
  · filter_upwards [self_mem_nhdsWithin] with x hx
    intro he
    exact (show x ≠ s.down i from hx) (by rw [← show s.up x = i from he,s.down_up])

def coordinate : ℝ ↪ ℝ := ⟨s.down,s.down_inj⟩

def sites (T : Finset ℝ) := T.map s.coordinate

@[simp] theorem mem_sites {x : ℝ} {T : Finset ℝ} : s.down x ∈ s.sites T ↔ x ∈ T := by
  simp [sites,coordinate]

def side (A : Side) : Side where
  sites := s.sites A.sites
  rod x := A.rod (s.up x)
  tip := s.down A.tip
  lapse x := A.lapse (s.up x)
  p := A.p / s.r
  f := A.f / s.μ
  offset := s.down A.offset

def rods (e : Rods) : Rods := ⟨s.down e.h,s.side e.A,s.side e.B,e.n⟩

theorem poles (A B : Side) (h : ℝ) :
    (s.side A).poles (s.down h) (s.side B) = s.sites (A.poles h B) := by
  ext x
  induction x using s.all_down with
  | h x =>
    simp only [Side.poles,Finset.mem_union,side,mem_sites,Finset.mem_image]
    refine or_congr_right ⟨?_,?_⟩
    · rintro ⟨y,hy,he⟩
      obtain ⟨z,hz,rfl⟩ := Finset.mem_map.mp hy
      refine ⟨z,hz,s.down_inj ?_⟩
      rwa [show s.down (h-z) = s.down h - s.coordinate z from sub_div h z s.μ]
    · rintro ⟨y,hy,he⟩
      exact ⟨s.down y,s.mem_sites.mpr hy,by rw [← he]; exact (sub_div _ _ _).symm⟩

end MassScale

end

/-! ## The reciprocal dilations on the two spectral frames -/

namespace MassScale

variable (s : MassScale)

/-- The congruence scales the free row and the inverse-axis row
in opposite directions. Their positions switch between the ends. -/
def factor : Vec := ![1,s.r⁻¹,s.r]

theorem factor_pos (i : Fin 3) : 0 < s.factor i := by
  fin_cases i
  · exact zero_lt_one
  · exact inv_pos.mpr s.pos
  · exact s.pos

def applyScale (M : Mat) : Mat := Matrix.of fun i j => s.factor i * s.factor j * M i j

def profile (F : ℝ → Mat) (x : ℝ) := s.applyScale (F (s.up x))

theorem symmetric {M : Mat} (h : Mᵀ = M) : (s.applyScale M)ᵀ = s.applyScale M := by
  ext i j
  have he : M j i = M i j := congrArg (fun m : Mat => m i j) h
  simp [applyScale,he,mul_comm]

theorem determinant (M : Mat) : (s.applyScale M).det = M.det := by
  simp [applyScale,det_fin_three,factor]
  field_simp [s.pos.ne']

private def dual (M : Mat) : Mat := Matrix.of fun i j => M i j / (s.factor i * s.factor j)

private theorem swap (N : Mat) : toInverse (s.applyScale N) = s.dual (toInverse N) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [applyScale,dual,toInverse,factor,div_eq_mul_inv] <;> ring

private theorem cofactor (M : Mat) :
    s.dual (-M.adjugate) = -(s.applyScale M).adjugate := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [applyScale,dual,adjugate_fin_three,factor] <;>
    field_simp [s.pos.ne']

theorem reflection {M N : Mat} (h : toInverse N = -M.adjugate) :
    toInverse (s.applyScale N) = -(s.applyScale M).adjugate := by
  rw [s.swap,h,s.cofactor]

end MassScale

end

end TruthMines.Results.WeylBlackLens
