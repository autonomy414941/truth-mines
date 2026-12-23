module

public import TruthMines.OddTrace.Forms
public import TruthMines.OddTrace.Incidence
public import TruthMines.OddTrace.FieldTrace

/-!
# Pullback ratio on the two sides of the correspondence

For opposite signs the pullback of the second double-plane form
is the first times a function linear in the trace-zero generator
of the graph field.
-/

@[expose] public section


namespace TruthMines.OddTrace


noncomputable section

namespace Twist

namespace Transfer

open Cover

variable {L : Type*} [Field L] [CharZero L] {g σ τ r z : L}

def constantPart (r : L) := (r^3-r^2)/2

def linearPart (r σ x : L) := (r^3+r^2)/(2*(x-2*σ))

def ratio (r σ x z : L) := constantPart r + linearPart r σ x * (2*z-x)

omit [CharZero L] in
theorem abscissa (hs : σ^2 = 1) (hz : z ≠ 0) :
    coord z - 2*σ = (z-σ)^2/z := by
  unfold coord
  field_simp
  linear_combination -hs

theorem cross (hs : σ^2 = 1) (hz : z ≠ 0) (hn : z-σ ≠ 0) (r : L) :
    ratio r σ (coord z) z * (z-σ) = r^2*(r*z+σ) := by
  unfold ratio constantPart linearPart
  rw [abscissa hs hz]
  unfold coord
  field_simp
  grind

theorem on_cover (hs : σ^2 = 1) (ht : τ^2 = 1) (he : τ = -σ)
    (hr : r^5 = 1) (s : L) (a : Cover g) :
    twoForm s (project ht (turn hr a)) =
      ratio r σ (coord a.z) a.z • twoForm s (project hs a) := by
  have hn : a.z-σ ≠ 0 := by rw [sub_eq_add_neg,← he];exact plus_ne a.unramified ht
  rw [turn_form,projection_form,smul_smul,he]
  congr 1
  rw [← mul_div_assoc]
  congr 1
  linear_combination -a.z * cross hs a.nz hn r

theorem pulled (hs : σ^2 = 1) (ht : τ^2 = 1) (he : τ = -σ)
    (hr : r^5 = 1) (hne : r ≠ r⁻¹)
    {a : Surface g σ} {b : Surface g τ} (h : Incident r a b) (s : L) :
    twoForm s b = ratio r σ a.x (root r a.x b.x) • twoForm s a := by
  obtain ⟨x,rfl,rfl⟩ := (incident_iff hs ht hr hne a b).mp h
  have e : root r (project hs x).x (project ht (turn hr x)).x = x.z :=
    root_eq (fifth_ne hr) hne x.nz
  rw [e]
  exact on_cover hs ht he hr s x

end Transfer

end Twist

end

end TruthMines.OddTrace
