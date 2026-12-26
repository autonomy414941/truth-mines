module

public import TruthMines.Results.StanleyOscillation.Background

/-!
# The exceptional planes at odd powers

Give the whole plane, including its origin, to the exceptional
directions. At odd powers the parities ensure that there is only
one such plane at each anchor pair.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.StanleyOscillation

open V Core.Combinatorics
open scoped Classical

def first : Finset V := {a₁,a₂}
def second : Finset V := {b₁,b₂}

def origin (x : Exp) := vec (x u) (x v) 0 0 0 0 0 0 0

def plane (x : Exp) (s : Finset V) : Space V := ⟨origin x,s⟩

theorem plane_first (x y : Exp) :
    (plane x first).contains y ↔
      y u = x u ∧ y v = x v ∧ B y = 0 ∧ C y = 0 := by
  constructor
  · intro h
    have hu := (h u).2 (by simp only [plane]; decide)
    have hv := (h v).2 (by simp only [plane]; decide)
    have hb := (h b₁).2 (by simp only [plane]; decide)
    have hb' := (h b₂).2 (by simp only [plane]; decide)
    have hp := (h p).2 (by simp only [plane]; decide)
    have hq := (h q).2 (by simp only [plane]; decide)
    have hr := (h r).2 (by simp only [plane]; decide)
    simp only [plane, origin, vec] at hu hv hb hb' hp hq hr
    simp [B,C,hu,hv,hb,hb',hp,hq,hr]
  rintro ⟨hu,hv,hb,hc⟩ i
  unfold B at hb
  unfold C at hc
  cases i <;> simp [plane, origin, first, vec] <;> omega

theorem plane_second (x y : Exp) :
    (plane x second).contains y ↔
      y u = x u ∧ y v = x v ∧ A y = 0 ∧ C y = 0 := by
  constructor
  · intro h
    have hu := (h u).2 (by simp only [plane]; decide)
    have hv := (h v).2 (by simp only [plane]; decide)
    have ha := (h a₁).2 (by simp only [plane]; decide)
    have ha' := (h a₂).2 (by simp only [plane]; decide)
    have hp := (h p).2 (by simp only [plane]; decide)
    have hq := (h q).2 (by simp only [plane]; decide)
    have hr := (h r).2 (by simp only [plane]; decide)
    simp only [plane, origin, vec] at hu hv ha ha' hp hq hr
    simp [A,C,hu,hv,ha,ha',hp,hq,hr]
  rintro ⟨hu,hv,ha,hc⟩ i
  unfold A at ha
  unfold C at hc
  cases i <;> simp [plane, origin, second, vec] <;> omega

def piece (k : ℕ) (x : Exp) :=
  if extra k x then plane x (if sideA k x then first else second) else background k x

theorem piece_self (k : ℕ) (x : Exp) : (piece k x).contains x := by
  unfold piece
  split
  next h =>
    split
    next ha => exact (plane_first _ _).mpr ⟨rfl,rfl,ha.2.2,h.2⟩
    next ha => exact (plane_second _ _).mpr ⟨rfl,rfl,(h.1.resolve_left ha).2.2,h.2⟩
  next h => exact bg_self h

theorem piece_same {k : ℕ} (hk : k%2 = 1) {x y : Exp}
    (hx : x ∈ (ordinary ideal k)ᶜ) (hy : (piece k x).contains y) :
    y ∈ (ordinary ideal k)ᶜ ∧ piece k y = piece k x := by
  rw [standard_iff] at hx ⊢
  by_cases h : extra k x
  · by_cases ha : sideA k x
    · simp [piece,h,ha] at hy
      obtain ⟨hu,hv,hb,hc⟩ := (plane_first _ _).mp hy
      have hy' : sideA k y := ⟨by rw [hu,hv]; exact ha.1, by rw [hu]; exact ha.2.1,hb⟩
      have he : extra k y := ⟨Or.inl hy',hc⟩
      exact ⟨Or.inr he, by simp [piece,h,he,ha,hy',plane,origin,hu,hv]⟩
    have hb := h.1.resolve_left ha
    simp [piece,h,ha] at hy
    obtain ⟨hu,hv,hz,hc⟩ := (plane_second _ _).mp hy
    have hy' : sideB k y := ⟨by rw [hu,hv]; exact hb.1, by rw [hu]; exact hb.2.1,hz⟩
    have he : extra k y := ⟨Or.inr hy',hc⟩
    exact ⟨Or.inr he, by simp [piece,h,he,ha,exclusive hk hy',plane,origin,hu,hv]⟩
  simp [piece,h] at hy
  obtain ⟨hn,he,hb⟩ := bg_same (hx.resolve_right h) hy
  exact ⟨Or.inl hn, by simp [piece,h,he,hb]⟩

theorem piece_bound (k : ℕ) (x : Exp) (i : V) : (piece k x).base i ≤ top k := by
  unfold piece
  split
  next h =>
    have he : x u + x v = 4*k := h.1.elim (fun t => t.1) (fun t => t.1)
    cases i <;> simp [plane,origin,vec,top] <;> omega
  exact bg_bound _ _ _

theorem piece_two (k : ℕ) (x : Exp) : 2 ≤ (piece k x).free.card := by
  unfold piece
  split
  · split <;> simp only [plane] <;> decide
  exact bg_two _ _

end TruthMines.Results.StanleyOscillation
