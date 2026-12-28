module

public import TruthMines.Results.FewDistances.ThreeDistance64.TailRunGeometry
public import TruthMines.Results.FewDistances.ThreeDistance64.HexAxialProjection
public import TruthMines.Results.FewDistances.ThreeDistance64.SmallSectorGeometry

/-! # A whole tail interval is controlled by its oriented convex cone -/

@[expose] public section

namespace TruthMines.FewDistances.ThreeDistance64

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {P : Fin 3 → E} {U D : E} {α β r : ℝ} {lam : Fin 3 → ℝ}

/-- In the half of the tail strip specified by a sign, the positive
signed horizontal component is a linear majorant of the median. -/
def inTailCone (η : ℝ) (p : ℝ × ℝ) : Prop :=
  0 < η*p.1 ∧ |p.2| ≤ (3/32)*(η*p.1)

theorem inTailCone_add {η : ℝ} {p q : ℝ × ℝ}
    (hp : inTailCone η p) (hq : inTailCone η q) : inTailCone η (p+q) := by
  change 0<η*(p.1+q.1) ∧ |p.2+q.2| ≤ (3/32)*(η*(p.1+q.1))
  rw [mul_add,mul_add]
  exact ⟨add_pos hp.1 hq.1,(abs_add_le _ _).trans (add_le_add hp.2 hq.2)⟩

theorem inTailCone_smul {η a : ℝ} {p : ℝ × ℝ} (ha : 0<a)
    (hp : inTailCone η p) : inTailCone η (a • p) := by
  unfold inTailCone at *
  change 0<η*(a*p.1) ∧ |a*p.2| ≤ (3/32)*(η*(a*p.1))
  rw [abs_mul,abs_of_pos ha,show η*(a*p.1)=a*(η*p.1) by ring]
  exact ⟨mul_pos ha hp.1,by
    rw [show (3/32:ℝ)*(a*(η*p.1))=a*((3/32)*(η*p.1)) by ring]
    exact mul_le_mul_of_nonneg_left hp.2 ha.le⟩

theorem inTailCone_of_sector {x : ℝ} (hx : 0≤x) (h : smallSectorIndex x%3=0) :
    inTailCone ((-1:ℝ)^(smallSectorIndex x/3)) (liftedHexPhase x) := by
  have H := small_sector_coordinate_shape hx
  dsimp only at H
  rw [if_pos h] at H
  let η : ℝ := (-1:ℝ)^(smallSectorIndex x/3)
  have ht : |(liftedHexPhase x).1|=η*(liftedHexPhase x).1 := by
    have hu : |η|=1 := by simp [η,abs_pow]
    rw [← abs_of_pos H.1,abs_mul,hu,one_mul]
  exact ⟨H.1,H.2.trans_eq (congrArg (fun y : ℝ => (3/32)*y) ht)⟩

theorem inTailCone_interval_chord (C : AxialChart P U D) (x : ℕ → E) (η : ℝ)
    {u v : ℕ} (hv : u≤v)
    (h : ∀ i, u ≤ i → i < v → inTailCone η (C.hexProjected (fun _ => 0) (x (i+1)-x i))) :
    ∀ i j, u ≤ i → i < j → j ≤ v → inTailCone η (C.hexProjected (fun _ => 0) (x j-x i)) := by
  intro i j hui hij hjv
  have h' : ∀ n : ℕ,i+1+n≤v →
      inTailCone η (C.hexProjected (fun _ => 0) (x (i+1+n)-x i)) := by
    intro n
    induction n with
    | zero => intro hj; simpa using h i hui (by omega)
    | succ n ih =>
      intro hj
      let j := i+1+n
      change inTailCone η (C.hexProjected (fun _ => 0) (x (j+1)-x i))
      have hj' : j+1≤v := hj
      have he : x (j+1)-x i=(x j-x i)+(x (j+1)-x j) := by abel
      rw [he,map_add]
      exact inTailCone_add (ih (by omega)) (h j (by unfold j; omega) (by omega))
  have hEq : i+1+(j-(i+1))=j := by omega
  simpa only [hEq] using h' (j-(i+1)) (by omega)

theorem LocalSilhouette.of_pos_smul {c : ℝ} (hc : 0<c) {d : E}
    (L : LocalSilhouette P U D (c • d)) : LocalSilhouette P U D d := by
  have support (p : E) (H : supportsAlong (bipyramidMarks P U D) p (c • d)) :
      supportsAlong (bipyramidMarks P U D) p d := by
    obtain ⟨f,hf,he,hm⟩ := H
    rw [map_smul,smul_eq_mul] at he
    exact ⟨f,hf,(mul_eq_zero.mp he).resolve_left hc.ne',hm⟩
  refine ⟨support _ L.upper,support _ L.lower,?_⟩
  intro i
  rcases L.base i with hp|hp
  · exact Or.inl (support _ hp)
  · right
    intro y hy t he
    refine hp y hy (t/c) (he.trans ?_)
    rw [smul_smul,div_mul_cancel₀ _ hc.ne']

/-- Normalize a chord in a tail cone to signed base-edge coefficient
one. The slope tests transfer either from a local silhouette or
directly from the cross-chord height bound. -/
theorem AxialChart.exists_tail_chord (C : AxialChart P U D)
    (B : BipyramidBalance P U D lam α β) (M : EquilateralBipyramid P U D r)
    (h12 : lam 1≤lam 2) (hε : lam 0≤5/33)
    (hU : Submodule.span ℝ (Set.range (fun i => P i-U))=⊤)
    (hD : Submodule.span ℝ (Set.range (fun i => P i-D))=⊤)
    {η : ℝ} (hη : η=1 ∨ η= -1) {d : E}
    (h : inTailCone η (C.hexProjected (fun _ => 0) d))
    (hL : LocalSilhouette P U D d ∨ |C.height d| ≤ (2/3)*(‖d‖/r)) :
    ∃ c τ s : ℝ,0<c ∧ |τ|≤3/16 ∧ d=c • tailDirection P U D η τ s ∧
      (|s|≤(33/23)*(35/32) ∨ |s|≤(2/3)*(‖tailDirection P U D η τ s‖/r)) := by
  let p := C.hexProjected (fun _ => 0) d
  let z := C.height d
  let c := η*p.1/2
  let τ := p.2/c
  let s := z/c
  have hc : 0<c := div_pos h.1 (by norm_num)
  have hηη : η*η=1 := by rcases hη with rfl|rfl <;> norm_num
  have hτ : |τ|≤(3/16:ℝ) := by
    rw [show τ=p.2/c from rfl,abs_div,abs_of_pos hc,div_le_iff₀ hc]
    exact h.2.trans_eq (by unfold c; ring)
  have h₁ : c*η=p.1/2 := by
    unfold c
    calc
      _ = (η*η)*(p.1/2) := by ring
      _ = _ := by rw [hηη,one_mul]
  have h₂ : c*τ=p.2 := by unfold τ; field_simp [hc.ne']
  have h₃ : c*s=z := by unfold s; field_simp [hc.ne']
  have he : d=c • tailDirection P U D η τ s := by
    rw [C.eq_physicalHexLift d]
    change physicalHexLift P U D p z=_
    simp only [physicalHexLift,tailDirection,smul_add,smul_smul,h₁,h₂,h₃]
  refine ⟨c,τ,s,hc,hτ,he,?_⟩
  rcases hL with hl|hr
  · left
    rw [he] at hl
    exact (LocalSilhouette.of_pos_smul hc hl).tail_slope_bound B h12 hε hη hτ hU hD
  · right
    rw [show s=z/c from rfl,abs_div,abs_of_pos hc,div_le_iff₀ hc]
    change |z|≤_ at hr
    have hn : ‖d‖=c*‖tailDirection P U D η τ s‖ := by
      rw [he,norm_smul,Real.norm_eq_abs,abs_of_pos hc]
    rw [hn] at hr
    exact hr.trans_eq (by ring)

theorem card_le_four_of_tail_chord_shapes (S : Finset ℕ) (x : ℕ → E)
    (B : BipyramidBalance P U D lam α β) (M : EquilateralBipyramid P U D r) (hε : lam 0≤5/33)
    {η : ℝ} (hη : η=1 ∨ η= -1)
    (hs : ∀ i∈S,∀ j∈S,i<j → ∃ c τ s : ℝ,0<c ∧ |τ|≤3/16 ∧
      x j-x i=c • tailDirection P U D η τ s ∧
      (|s|≤(33/23)*(35/32) ∨ |s|≤(2/3)*(‖tailDirection P U D η τ s‖/r)))
    (hu : ∀ i∈S,∀ j∈S,∀ k∈S,i<j → j<k →
      ‖x k-x i‖≤max ‖x j-x i‖ ‖x k-x j‖) :
    S.card≤4 := by
  classical
  have H (i j : ℕ) : ∃ (F : StrongDual ℝ E) (s : ℝ),
      (i∈S ∧ j∈S ∧ i<j) →
      ∃ c τ : ℝ, 0<c ∧ |τ|≤3/16 ∧
        x j-x i=c • tailDirection P U D η τ s ∧
        ‖F‖≤1 ∧ F (tailDirection P U D η τ s)=‖tailDirection P U D η τ s‖ ∧
        (|s|≤(33/23)*(35/32) ∨ |s|≤(2/3)*(‖tailDirection P U D η τ s‖/r)) := by
    by_cases hh : i∈S ∧ j∈S ∧ i<j
    · obtain ⟨c,τ,s,hc,ht,he,hS⟩ := hs i hh.1 j hh.2.1 hh.2.2
      obtain ⟨F,hf,hN⟩ := exists_dual_vector'' ℝ (tailDirection P U D η τ s)
      exact ⟨F,s,fun _ => ⟨c,τ,hc,ht,he,hf,hN,hS⟩⟩
    · exact ⟨0,0,fun hx => (hh hx).elim⟩
  choose F s hFs using H
  let color (i j : ℕ) := tailChordialColor r (F i j) (U-D) (s i j)
  refine card_le_four_of_tail_support S x F color ?_ hu ?_
  · intro i hi j hj hij
    obtain ⟨c,τ,hc,ht,he,hf,hN,hS⟩ := hFs i j ⟨hi,hj,hij⟩
    refine ⟨hf,?_⟩
    rw [he,map_smul,smul_eq_mul,norm_smul,Real.norm_eq_abs,abs_of_pos hc,hN]
  · intro i hi j hj k hk hij hjk hcol
    obtain ⟨c,τ,hc,ht,he,hf,hN,hS⟩ := hFs i j ⟨hi,hj,hij⟩
    obtain ⟨c',τ',hc',ht',he',hf',hN',hS'⟩ := hFs j k ⟨hj,hk,hjk⟩
    have h₁ := M.tail_positive_on_equal_color B hε hη ht ht' hf hf' hN hN' hS hS' hcol
    have h₂ := M.tail_positive_on_equal_color B hε hη ht' ht hf' hf hN' hN hS' hS hcol.symm
    rw [he',he,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
    exact ⟨mul_pos hc' h₁,mul_pos hc h₂⟩

end TruthMines.FewDistances.ThreeDistance64
