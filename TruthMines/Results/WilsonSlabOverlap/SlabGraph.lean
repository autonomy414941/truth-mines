module

public import TruthMines.Results.WilsonSlabOverlap.Faces

@[expose] public section

noncomputable section

namespace TruthMines.Results.WilsonSlabOverlap

open MeasureTheory TruthMines.Core.MeasureTheory.GaugeTheory

open WilsonGradient
variable {n : ℕ}

def back (x : Site n) (a : Fin 4) : Site n := Function.update x a (x a - 1)

@[simp] theorem back_shift (x : Site n) (a : Fin 4) : back (shiftSite x a) a = x := by
  simp [shiftSite,back]

@[simp] theorem shift_back (x : Site n) (a : Fin 4) : shiftSite (back x a) a = x := by
  simp [shiftSite,back]

theorem shift_at (x : Site n) (a : Fin 4) : shiftSite x a a = x a + 1 :=
  Function.update_self ..

theorem shift_other (x : Site n) {a c : Fin 4} (h : a ≠ c) : shiftSite x a c = x c :=
  Function.update_of_ne h.symm _ _

def timeFace (x : Site n) (a : Fin 4) (ha : 0 < a) : Face n := ⟨(x,0,a),ha⟩

def low (p : Face n) : Edge n := (p.1.1, 0)
def high (p : Face n) : Edge n := (shiftSite p.1.1 p.1.2.2, 0)

def touches (e : Edge n) (p : Face n) : Prop :=
  p.1.2.1 = 0 ∧ p.1.1 0 = 0 ∧ (low p = e ∨ high p = e)

/-- The two temporal links of an active plaquette are nearest neighbours. -/
abbrev Port := Fin 3 × Bool

def neighbor (e : Edge n) (k : Port) : Edge n :=
  ((if k.2 then shiftSite e.1 k.1.succ else back e.1 k.1.succ), 0)

def portFace (e : Edge n) (k : Port) : Face n :=
  timeFace (if k.2 then e.1 else back e.1 k.1.succ) k.1.succ (Fin.succ_pos _)

theorem touch_port {e : Edge n} {p : Face n} (ht : touches e p) :
    ∃ k, portFace e k = p ∧
      ((low p = e ∧ high p = neighbor e k) ∨ (high p = e ∧ low p = neighbor e k)) := by
  rcases p with ⟨⟨x,a,c⟩,hac⟩
  obtain ⟨rfl,_,h⟩ : a = 0 ∧ x 0 = 0 ∧
      ((x, (0 : Fin 4)) = e ∨ (shiftSite x c, (0 : Fin 4)) = e) := ht
  change 0 < c at hac
  obtain ⟨k,rfl⟩ := Fin.exists_succ_eq_of_ne_zero hac.ne'
  rcases h with rfl|rfl
  · exact ⟨(k,true), rfl, Or.inl ⟨rfl,rfl⟩⟩
  · exact ⟨(k,false), by simp [portFace, timeFace],
        Or.inr ⟨rfl, by simp [low,neighbor]⟩⟩

theorem touch_congr (U W V : Field n) (p : Face n)
    (h : ∀ e, touches e p → W e = V e) :
    plaquetteHolonomy (refresh U W) p = plaquetteHolonomy (refresh U V) p := by
  rcases p with ⟨⟨x,a,c⟩,hac⟩
  change a < c at hac
  have hc : c ≠ 0 := by omega
  have he := shift_other x hc
  by_cases ha : a = 0
  · subst a
    by_cases hx : x 0 = 0
    · have h₁ := h (x,0) ⟨rfl,hx,Or.inl rfl⟩
      have h₂ := h (shiftSite x c,0) ⟨rfl,hx,Or.inr rfl⟩
      simp [plaquetteHolonomy, refresh, hc, he, hx, h₁, h₂]
    · simp [plaquetteHolonomy, refresh, hc, he, hx]
  · simp [plaquetteHolonomy, refresh, ha, hc]

end TruthMines.Results.WilsonSlabOverlap
