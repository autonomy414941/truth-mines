module

public import TruthMines.Results.FewDistances.ThreeDistance64.GapSubdivision
public import TruthMines.Results.FewDistances.ThreeDistance64.HexSideVariation
public import TruthMines.Results.FewDistances.ThreeDistance64.HexWeightPotential

/-! # Angular variation across side corners follows a single exact budget -/

@[expose] public section

namespace TruthMines.FewDistances.ThreeDistance64

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem norm_le_of_same_side_bounds (F : ℝ → E) (V : ℝ → ℝ) {a b : ℝ}
    (ha : 0≤a) (hab : a≤b)
    (h : ∀ (n : ℕ) (u v : ℝ),a≤u → u≤v → v≤b → (n:ℝ)≤u → v≤(n:ℝ)+1 →
      ‖F v-F u‖≤V v-V u) :
    ‖F b-F a‖≤V b-V a := by
  have H (n : ℕ) (u v : ℝ) (hu : a≤u) (huv : u≤v) (hv : v≤b) (hn : v≤n) :
      ‖F v-F u‖≤V v-V u := by
    induction n generalizing u v with
    | zero =>
      have he : u=v := by linarith only [ha,hu,huv,hn,Nat.cast_zero (R := ℝ)]
      simp [he]
    | succ n ih =>
      by_cases hvn : v≤(n:ℝ)
      · exact ih u v hu huv hv hvn
      · have hvn := le_of_not_ge hvn
        by_cases hun : (n:ℝ)≤u
        · exact h n u v hu huv hv hun (by simpa only [Nat.cast_succ] using hn)
        · have hun := le_of_not_ge hun
          have hl := ih u (n:ℝ) hu hun (hvn.trans hv) le_rfl
          have hr := h n (n:ℝ) v (hu.trans hun) hvn hv le_rfl (by simpa only [Nat.cast_succ] using hn)
          calc
            _ = ‖(F v-F n)+(F n-F u)‖ := by rw [show (F v-F n)+(F n-F u)=F v-F u by abel]
            _ ≤ ‖F v-F n‖+‖F n-F u‖ := norm_add_le _ _
            _ ≤ (V v-V n)+(V n-V u) := add_le_add hr hl
            _ = _ := by ring
  apply H (⌊b⌋₊+1) a b le_rfl hab le_rfl
  simpa only [Nat.cast_add,Nat.cast_one] using (Nat.lt_floor_add_one b).le

private theorem projectedArea_self (x : ℝ × ℝ) : projectedArea x x=0 := by
  unfold projectedArea
  ring

/-- The positive turn between successive normalized rays permits
interpolating over every side corner without losing the determinant
constraints. The norm cost is the difference of two potential values. -/
theorem norm_change_across_hex_sides {P : Fin 3 → E} {U D : E} {r a b z₀ z₁ : ℝ}
    (M : EquilateralBipyramid P U D r) (ha : 0≤a) (hab : a<b) (hDist : b-a<3)
    (δ : Fin 6 → ℝ) (hδ : ∀ i,0<δ i)
    (hTilt : ∀ i,0≤tiltedTurn (δ i • hexSideStep i) (liftedHexPhase a) (liftedHexPhase b) z₀ z₁ ∧
      0≤tiltedTurn ((-δ i) • hexSideStep i) (liftedHexPhase a) (liftedHexPhase b) z₀ z₁) :
    let w := fun i => 1+1/δ i
    ‖physicalHexLift P U D (liftedHexPhase b) z₁-physicalHexLift P U D (liftedHexPhase a) z₀‖≤
      r*(hexWeightPotential w b-hexWeightPotential w a) := by
  let p := liftedHexPhase a
  let q := liftedHexPhase b
  let w : Fin 6 → ℝ := fun i => 1+1/δ i
  let coeff (s : ℝ) := orientedGapCoefficients p q (liftedHexPhase s)
  let z (s : ℝ) := (coeff s).1*z₀+(coeff s).2*z₁
  let F (s : ℝ) := physicalHexLift P U D (liftedHexPhase s) (z s)
  let V (s : ℝ) := r*hexWeightPotential w s
  have hPQ : 0<projectedArea p q := liftedHexPhase_area_pos_of_dist_lt_three ha hab hDist
  have hza : z a=z₀ := by simp [z,coeff,p,q,orientedGapCoefficients,projectedArea_self,div_self hPQ.ne']
  have hzb : z b=z₁ := by simp [z,coeff,p,q,orientedGapCoefficients,projectedArea_self,div_self hPQ.ne']
  have hbnd : ‖F b-F a‖≤V b-V a := by
    apply norm_le_of_same_side_bounds F V ha hab.le
    intro n u v hau huv hvb hnu hvn
    let i := Fin.ofNat 6 n
    have hdet : 0≤projectedArea (liftedHexPhase u) (liftedHexPhase v) := by
      rcases eq_or_lt_of_le huv with he|he
      · rw [he,projectedArea_self]
      · exact (liftedHexPhase_area_pos_of_dist_lt_three (ha.trans hau) he
          (by linarith only [hDist,hau,hvb])).le
    have ht₁ := tiltedTurn_of_oriented_subgap (c := liftedHexPhase u) (d := liftedHexPhase v)
      (δ i • hexSideStep i) z₀ z₁ hPQ hdet (hTilt i).1
    have ht₂ := tiltedTurn_of_oriented_subgap (c := liftedHexPhase u) (d := liftedHexPhase v)
      ((-δ i) • hexSideStep i) z₀ z₁ hPQ hdet (hTilt i).2
    let s := u-(n:ℝ)
    let t := v-(n:ℝ)
    have hs₁ : 0≤s := sub_nonneg.mpr hnu
    have ht₁' : 0≤t := sub_nonneg.mpr (hnu.trans huv)
    have hs₂ : s≤1 := by unfold s; linarith only [huv,hvn]
    have ht₂' : t≤1 := by unfold t; linarith only [hvn]
    have hU : liftedHexPhase u=hexSide i s := by
      conv_lhs => rw [show u=(n:ℝ)+s by unfold s; ring]
      exact liftedHexPhase_on_closed_side n s hs₁ hs₂
    have hV : liftedHexPhase v=hexSide i t := by
      conv_lhs => rw [show v=(n:ℝ)+t by unfold t; ring]
      exact liftedHexPhase_on_closed_side n t ht₁' ht₂'
    change 0≤tiltedTurn (δ i • hexSideStep i) (liftedHexPhase u) (liftedHexPhase v) (z u) (z v) at ht₁
    change 0≤tiltedTurn ((-δ i) • hexSideStep i) (liftedHexPhase u) (liftedHexPhase v) (z u) (z v) at ht₂
    rw [hU,hV] at ht₁ ht₂
    have H := norm_change_along_same_hex_side M i (hδ i) ht₁ ht₂
    have hVu : V u=r*(hexWeightPrefix w n+s*w i) := by
      change r*hexWeightPotential w u=_
      conv_lhs => rw [show u=(n:ℝ)+s by unfold s; ring]
      rw [hexWeightPotential_on_closed_side w n hs₁ hs₂]
    have hVv : V v=r*(hexWeightPrefix w n+t*w i) := by
      change r*hexWeightPotential w v=_
      conv_lhs => rw [show v=(n:ℝ)+t by unfold t; ring]
      rw [hexWeightPotential_on_closed_side w n ht₁' ht₂']
    change ‖physicalHexLift P U D (liftedHexPhase v) (z v)-
      physicalHexLift P U D (liftedHexPhase u) (z u)‖≤V v-V u
    rw [hU,hV,hVu,hVv,show r*(hexWeightPrefix w n+t*w i)-r*(hexWeightPrefix w n+s*w i)=
      r*(1+1/δ i)*(t-s) by unfold w; ring]
    exact H
  change ‖physicalHexLift P U D (liftedHexPhase b) z₁-physicalHexLift P U D (liftedHexPhase a) z₀‖≤
    r*(hexWeightPotential w b-hexWeightPotential w a)
  change ‖physicalHexLift P U D (liftedHexPhase b) (z b)-physicalHexLift P U D (liftedHexPhase a) (z a)‖≤
    r*hexWeightPotential w b-r*hexWeightPotential w a at hbnd
  simpa only [hza,hzb,mul_sub] using hbnd

end TruthMines.FewDistances.ThreeDistance64
