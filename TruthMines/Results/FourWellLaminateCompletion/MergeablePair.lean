module

public import TruthMines.Results.FourWellLaminateCompletion.RootOperations

/-! Every incidence in the four-well criterion gives a genuine reduction
of two positive labelled roots to one; no exterior-algebra criterion is
being assumed in place of a rank-one split. -/
@[expose] public noncomputable section
namespace TruthMines.Results.FourWellLaminateCompletion
namespace Root
variable {k n : ℕ} {A : Fin k → Mat n}

/-- Move an already-flat root to any target second row by matching its
weight with a single extra flat leaf. -/
def recenter (x : Root A) (hx : x.X 0=0) (q : Row n) : Root A :=
  join x (plane (2 • q-x.X 1) x.w x.pos) (Or.inl hx)

theorem recenter_info (x : Root A) (hx : x.X 0=0) (q : Row n) :
    let y := recenter x hx q
    y.X = rows 0 q ∧ y.orig=x.orig ∧ y.first=x.first ∧ y.mins=x.mins := by
  dsimp only
  have hw := x.pos
  refine ⟨?_,by simp [recenter,join,plane],?_,?_⟩
  · ext i j
    fin_cases i <;> simp [recenter,join,bary,plane,rows,Matrix.add_apply,Matrix.smul_apply,hx]
    field_simp; ring
  · simp only [recenter,first_join,first_plane,add_zero]
  · simp only [recenter,mins_join,mins_plane,add_zero]

def Mergeable (x y : Root A) : Prop :=
  ∃ z : Root A, z.orig=x.orig+y.orig ∧ z.first=x.first+y.first ∧ z.mins=x.mins+y.mins

theorem mergeable_symm {x y : Root A} (h : Mergeable x y) : Mergeable y x := by
  obtain ⟨z,h₁,h₂,h₃⟩ := h; exact ⟨z,h₁.trans (add_comm ..),h₂.trans (add_comm ..),h₃.trans (add_comm ..)⟩

theorem mergeable_of_flat {x y : Root A} (h : x.X 0=0) : Mergeable x y := by
  let x' := recenter x h (y.X 1)
  obtain ⟨xe,xo,xf,xm⟩ := recenter_info x h (y.X 1)
  have compat : Compatible x'.X y.X := by
    right; refine ⟨0,?_⟩; change x'.X=rows 0 (y.X 1) at xe
    rw [xe,rows_second,sub_self,zero_smul]
  refine ⟨join x' y compat,congrArg (·+y.orig) xo,?_,?_⟩
  · exact (first_join ..).trans (congrArg (·+y.first) xf)
  · exact (mins_join ..).trans (congrArg (·+y.mins) xm)

theorem mergeable_incident (x y : Root A)
    (h : Incident (x.X 0) (x.X 1) (y.X 0) (y.X 1)) : Mergeable x y := by
  rcases h with h | h | ⟨t,ht,he⟩ | ⟨r,s,he⟩
  · exact mergeable_of_flat h
  · exact mergeable_symm (mergeable_of_flat h)
  · let x' := shift x (1/t) (by positivity) 0
    let y' := shift y t ht 0
    obtain ⟨x₀,_,xo,xf,xm⟩ := shift_info x (1/t) (by positivity) 0
    obtain ⟨y₀,_,yo,yf,ym⟩ := shift_info y t ht 0
    have compat : Compatible x'.X y'.X := by
      left; change x'.X 0=_ at x₀; change y'.X 0=_ at y₀
      rw [x₀,y₀,he,smul_smul]
      congr 1
      have ha : 0 < (1+t) := by linarith
      have hb : 0 < (1+1/t) := by positivity
      field_simp; ring
    exact ⟨join x' y' compat,congrArg₂ (·+·) xo yo,
      (first_join ..).trans (congrArg₂ (·+·) xf yf),(mins_join ..).trans (congrArg₂ (·+·) xm ym)⟩
  · let x' := shift x 1 zero_lt_one r
    let y' := shift y 1 zero_lt_one s
    obtain ⟨_,x₁,xo,xf,xm⟩ := shift_info x 1 zero_lt_one r
    obtain ⟨_,y₁,yo,yf,ym⟩ := shift_info y 1 zero_lt_one s
    have compat : Compatible x'.X y'.X := by
      right; refine ⟨0,?_⟩; change x'.X 1=_ at x₁; change y'.X 1=_ at y₁
      rw [x₁,y₁,he,sub_self,zero_smul]
    exact ⟨join x' y' compat,congrArg₂ (·+·) xo yo,
      (first_join ..).trans (congrArg₂ (·+·) xf yf),(mins_join ..).trans (congrArg₂ (·+·) xm ym)⟩

end Root
end TruthMines.Results.FourWellLaminateCompletion
end
