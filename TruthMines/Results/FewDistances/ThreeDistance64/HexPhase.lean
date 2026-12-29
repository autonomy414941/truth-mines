module

public import TruthMines.Results.FewDistances.ThreeDistance64.PlanarCrossing

/-! # An exact piecewise-linear phase on the six sides of the hex gauge -/

@[expose] public section

namespace TruthMines.FewDistances.ThreeDistance64

/-- Coordinates are (twice the base-edge coefficient, the median
coefficient). All six phase corners are integral in this chart. -/
def hexCorner : Fin 6 → ℝ × ℝ :=
  ![(2,0),(1,1),(-1,1),(-2,0),(-1,-1),(1,-1)]

/-- A phase point traverses its side linearly in the parameter. -/
def hexSide (i : Fin 6) (t : ℝ) : ℝ × ℝ :=
  (1-t) • hexCorner i+t • hexCorner (i+1)

/-- The closed hexagon is bounded by the horizontal levels ±1
and the four remaining linear side constraints. -/
noncomputable def planarHexGauge (p : ℝ × ℝ) : ℝ :=
  max |p.2| ((|p.1|+|p.2|)/2)

private theorem hex_side_endpoint (i : Fin 6) : hexSide i 1=hexSide (i+1) 0 := by
  simp [hexSide]

/-- Every unit ray has a phase representative on one side, and we
assign a corner to the following side so that t<1 everywhere. -/
theorem exists_hex_phase_of_gauge_one (p : ℝ × ℝ) (hp : planarHexGauge p=1) :
    ∃ (i : Fin 6) (t : ℝ),0≤t ∧ t<1 ∧ p=hexSide i t := by
  have hY : |p.2|≤1 := (le_max_left _ _).trans hp.le
  have hX : |p.1|+|p.2|≤2 := by
    have hh := (le_max_right |p.2| ((|p.1|+|p.2|)/2)).trans hp.le
    linarith only [hh]
  have e : |p.2|=1 ∨ |p.1|+|p.2|=2 := by
    rcases le_total |p.2| ((|p.1|+|p.2|)/2) with h|h
    · rw [planarHexGauge,max_eq_right h] at hp
      exact Or.inr (by linarith only [hp])
    · rw [planarHexGauge,max_eq_left h] at hp
      exact Or.inl hp
  have close : ∃ (i : Fin 6) (t : ℝ),0≤t ∧ t≤1 ∧ p=hexSide i t := by
    rcases e with he|he
    · rcases (abs_eq (by norm_num : (0:ℝ)≤1)).mp he with h|h
      · have hx : |p.1|≤1 := by linarith only [hX,he]
        have hh := abs_le.mp hx
        refine ⟨1,(1-p.1)/2,by linarith only [hh.2],by linarith only [hh.1],Prod.ext ?_ ?_⟩
        · change p.1=(1-(1-p.1)/2)*1+((1-p.1)/2)*(-1)
          ring
        · change p.2=(1-(1-p.1)/2)*1+((1-p.1)/2)*1
          linarith only [h]
      · have hx : |p.1|≤1 := by linarith only [hX,he]
        have hh := abs_le.mp hx
        refine ⟨4,(1+p.1)/2,by linarith only [hh.1],by linarith only [hh.2],Prod.ext ?_ ?_⟩
        · change p.1=(1-(1+p.1)/2)*(-1)+((1+p.1)/2)*1
          ring
        · change p.2=(1-(1+p.1)/2)*(-1)+((1+p.1)/2)*(-1)
          linarith only [h]
    · rcases le_total 0 p.1 with hx|hx <;> rcases le_total 0 p.2 with hy|hy
      · rw [abs_of_nonneg hx,abs_of_nonneg hy] at he
        have hh := (abs_le.mp hY).2
        refine ⟨0,p.2,hy,hh,Prod.ext ?_ ?_⟩
        · change p.1=(1-p.2)*2+p.2*1
          linarith only [he]
        · change p.2=(1-p.2)*0+p.2*1
          ring
      · rw [abs_of_nonneg hx,abs_of_nonpos hy] at he
        have hh := (abs_le.mp hY).1
        refine ⟨5,1+p.2,by linarith only [hh],by linarith only [hy],Prod.ext ?_ ?_⟩
        · change p.1=(1-(1+p.2))*1+(1+p.2)*2
          linarith only [he]
        · change p.2=(1-(1+p.2))*(-1)+(1+p.2)*0
          ring
      · rw [abs_of_nonpos hx,abs_of_nonneg hy] at he
        have hh := (abs_le.mp hY).2
        refine ⟨2,1-p.2,by linarith only [hh],by linarith only [hy],Prod.ext ?_ ?_⟩
        · change p.1=(1-(1-p.2))*(-1)+(1-p.2)*(-2)
          linarith only [he]
        · change p.2=(1-(1-p.2))*1+(1-p.2)*0
          ring
      · rw [abs_of_nonpos hx,abs_of_nonpos hy] at he
        have hh := (abs_le.mp hY).1
        refine ⟨3,-p.2,by linarith only [hy],by linarith only [hh],Prod.ext ?_ ?_⟩
        · change p.1=(1-(-p.2))*(-2)+(-p.2)*(-1)
          linarith only [he]
        · change p.2=(1-(-p.2))*0+(-p.2)*(-1)
          ring
  obtain ⟨i,t,ht,ht',he⟩ := close
  rcases lt_or_eq_of_le ht' with ht'|rfl
  · exact ⟨i,t,ht,ht',he⟩
  · exact ⟨i+1,0,le_rfl,by norm_num,he.trans (hex_side_endpoint i)⟩

private theorem hex_side_turn_shift (i j : Fin 6) (s t : ℝ) :
    projectedArea (hexSide i s) (hexSide j t)=
      projectedArea (hexSide 0 s) (hexSide (j-i) t) := by
  have h2 : (-(2:Fin 6)+1)=5 := by decide
  have h3 : (-(3:Fin 6)+1)=4 := by decide
  have h4 : (-(4:Fin 6)+1)=3 := by decide
  have h5 : (-(5:Fin 6)+1)=2 := by decide
  fin_cases i <;> fin_cases j <;> simp [hexSide,hexCorner,projectedArea,h2,h3,h4,h5] <;> ring

/-- For forward phase differences below one turn, orientation is
positive exactly within the first open half-turn. In particular a
positive determinant determines the strict local lift. -/
theorem hex_side_turn_pos_iff (i j : Fin 6) {s t : ℝ}
    (hs : 0≤s) (hst : s<1) (ht : 0≤t) (htt : t<1) :
    0<projectedArea (hexSide i s) (hexSide j t) ↔
      0<((j-i).val : ℝ)+t-s ∧ ((j-i).val : ℝ)+t-s<3 := by
  rw [hex_side_turn_shift]
  generalize hd : j-i=d
  fin_cases d <;> simp [hexSide,hexCorner,projectedArea]
  · constructor
    · intro h
      constructor <;> nlinarith only [h,hs,hst,ht,htt]
    · intro h
      nlinarith only [h.1]
  · have hp : 0≤s*t := mul_nonneg hs ht
    constructor
    · intro _
      constructor <;> linarith only [hs,hst,ht,htt]
    · intro _
      nlinarith only [hst,hp]
  · have hp : 0≤s*t := mul_nonneg hs ht
    constructor
    · intro _
      constructor <;> linarith only [hs,hst,ht,htt]
    · intro _
      nlinarith only [htt,hp]
  · constructor
    · intro h
      constructor <;> nlinarith only [h,hs,hst,ht,htt]
    · intro h
      nlinarith only [h.2]
  · have hp : 0≤s*t := mul_nonneg hs ht
    constructor
    · intro h
      exfalso
      nlinarith only [h,hst,hp]
    · intro h
      exfalso
      linarith only [h.2,hst,ht]
  · have hp : 0≤s*t := mul_nonneg hs ht
    constructor
    · intro h
      exfalso
      nlinarith only [h,htt,hp]
    · intro h
      exfalso
      linarith only [h.2,hst,ht]

end TruthMines.FewDistances.ThreeDistance64
