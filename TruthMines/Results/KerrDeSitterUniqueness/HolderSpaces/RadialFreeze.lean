/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.KerrDeSitterUniqueness.HolderSpaces.SmallCoefficient

/-! # Small Hölder extensions of radial coefficient errors -/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

open Set Metric
open scoped NNReal ContDiff Topology

namespace TruthMines.Results.KerrDeSitterUniqueness.HolderSpaces

open TruthMines.Core.Analysis.HolderSpaces

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {m : ℕ} {α : ℝ≥0}

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem radius_bound {k δ : ℝ} (hk : 0 < k) (hδ : 0 < δ) (hδ₁ : δ ≤ 1)
    {x : E} (h : |(k^2*‖x‖^2-1)/δ| < 2) : ‖x‖ ≤ 2/k := by
  have hh := (abs_lt.mp h).2
  have hq := (div_lt_iff₀ hδ).1 hh
  have hsq : (k*‖x‖)^2 ≤ 3 := by nlinarith
  apply (le_div_iff₀ hk).2
  by_contra! hn
  have hpos : 0 ≤ k*‖x‖ := by positivity
  nlinarith

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem cutoff_lipschitz {ψ : ℝ → ℝ} {C : ℝ≥0}
    (hL : LipschitzWith C ψ) (hB : ∀ x, ‖ψ x‖ ≤ C)
    (hs : ∀ x, ψ x ≠ 0 → |x| < 2) {k δ : ℝ} (hk : 0 < k) (hδ : 0 < δ) (hδ₁ : δ ≤ 1) :
    LipschitzWith (⟨5*k*C,by positivity⟩ : ℝ≥0) (fun x : E=>δ*ψ ((k^2*‖x‖^2-1)/δ)) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  let a := fun x : E=>δ*ψ ((k^2*‖x‖^2-1)/δ)
  have hb (x : E) : ‖a x‖ ≤ C := by
    rw [show a x=δ*ψ ((k^2*‖x‖^2-1)/δ) from rfl, norm_mul,Real.norm_of_nonneg hδ.le]
    exact (mul_le_mul_of_nonneg_left (hB _) hδ.le).trans (by nlinarith [C.coe_nonneg])
  have hR (x : E) (hx : a x ≠ 0) : ‖x‖ ≤ 2/k :=
    radius_bound hk hδ hδ₁ (hs _ fun h => hx (by simp [a,h]))
  have hnear (x y : E) (hx : a x ≠ 0) (hxy : dist x y≤1/k) :
      dist (a x) (a y) ≤ 5*k*C*dist x y := by
    have hxR := hR x hx
    have hnorm : |‖x‖-‖y‖|≤dist x y := by rw [dist_eq_norm]; exact abs_norm_sub_norm_le _ _
    have hyR : ‖y‖≤3/k := calc
      _ ≤ ‖x‖+dist x y := by linarith [(abs_le.mp hnorm).1]
      _ ≤ 2/k+1/k := add_le_add hxR hxy
      _ = _ := by ring
    have hsum : ‖x‖+‖y‖≤5/k := (add_le_add hxR hyR).trans_eq (by ring)
    have hψ := hL.dist_le_mul ((k^2*‖x‖^2-1)/δ) ((k^2*‖y‖^2-1)/δ)
    rw [Real.dist_eq] at hψ
    rw [Real.dist_eq,show a x-a y=δ*(ψ ((k^2*‖x‖^2-1)/δ)-ψ ((k^2*‖y‖^2-1)/δ)) by dsimp [a]; ring,
      abs_mul,abs_of_pos hδ]
    refine (mul_le_mul_of_nonneg_left hψ hδ.le).trans ?_
    rw [Real.dist_eq, show (k^2*‖x‖^2-1)/δ-(k^2*‖y‖^2-1)/δ =
          k^2*(‖x‖-‖y‖)*(‖x‖+‖y‖)/δ by ring,abs_div,abs_of_pos hδ,abs_mul,abs_mul,
        abs_of_nonneg (sq_nonneg k),abs_of_nonneg (by positivity : 0≤‖x‖+‖y‖)]
    have hmul := mul_le_mul hnorm hsum (by positivity) dist_nonneg
    have hmul' := mul_le_mul_of_nonneg_left hmul (show 0≤k^2*C by positivity)
    calc
      _ = k^2*C*(|‖x‖-‖y‖| * (‖x‖+‖y‖)) := by field_simp
      _ ≤ k^2*C*(dist x y*(5/k)) := hmul'
      _ = _ := by field_simp
  change dist (a x) (a y) ≤ 5*k*C*dist x y
  by_cases hd : dist x y ≤ 1/k
  · by_cases hx : a x=0
    · by_cases hy : a y=0
      · simp [hx,hy]; positivity
      · rw [dist_comm (a x),dist_comm x y]
        exact hnear y x hy (by rwa [dist_comm])
    · exact hnear x y hx hd
  · rw [dist_eq_norm]
    have h := (_root_.norm_sub_le (a x) (a y)).trans (add_le_add (hb x) (hb y))
    have hh : 1 < k*dist x y := by
      have := (div_lt_iff₀ hk).1 (lt_of_not_ge hd)
      linarith [mul_comm k (dist x y)]
    exact h.trans (by nlinarith [mul_nonneg C.coe_nonneg (sub_nonneg.mpr hh.le)])

private theorem radialCutoff_compact {ψ : ℝ → ℝ} (hs : ∀ x, ψ x ≠ 0 → |x|<2)
    {k δ : ℝ} (hk : 0 < k) (hδ : 0 < δ) (hδ₁ : δ≤1) :
    HasCompactSupport (fun x : E=>δ*ψ ((k^2*‖x‖^2-1)/δ)) := by
  apply (isCompact_closedBall (0:E) (2/k)).of_isClosed_subset isClosed_closure
  apply closure_minimal _ isClosed_closedBall
  intro x hx
  rw [mem_closedBall,dist_zero_right]
  apply radius_bound hk hδ hδ₁ (hs _ _)
  exact fun he => hx (by simp [he])

/-- The actual coefficient 1-k²|x|² on a thin annulus admits a smooth
bounded extension whose zeroth Hölder norm is arbitrarily small.
No uniformity of its high-order norm is asserted or needed. -/
theorem exists_radial_freeze (m : ℕ) (α : ℝ≥0) (hα₁ : α < 1) {k ε : ℝ}
    (hk : 0 < k) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∃ a : BoundedHolder E ℝ m α,
      ‖a.lowerHolder (Nat.zero_le m) hα₁.le‖ ≤ ε ∧
      ∀ x : E, |k^2*‖x‖^2-1| ≤ δ → a x=1-k^2*‖x‖^2 := by
  obtain ⟨χ,hχ,hχc,hχs,hχone⟩ := exists_compact_neighborhood_cutoff
    (K := Icc (-1:ℝ) 1) (U := Ioo (-2:ℝ) 2) isCompact_Icc isOpen_Ioo (by intro x hx; exact ⟨by linarith [hx.1],by linarith [hx.2]⟩)
  let ψ : ℝ → ℝ := fun t=> -t*χ t
  have hψ : ContDiff ℝ ∞ ψ := contDiff_id.neg.mul hχ
  have hψc : HasCompactSupport ψ := HasCompactSupport.mul_left hχc
  have hψs : ∀ t, ψ t ≠ 0 → |t|<2 := by
    intro t ht
    have ht' : χ t ≠ 0 := fun h => ht (by simp [ψ,h])
    exact abs_lt.mpr (hχs (subset_closure ht'))
  let P : BoundedHolder ℝ ℝ 1 α := BoundedHolder.ofFun ψ (hasBoundedHolder_of_compactSupport hα₁.le hψ hψc)
  have hP : (P : ℝ→ℝ)=ψ := BoundedHolder.coe_ofFun _ _
  let C := ‖P‖₊
  have hL : LipschitzWith C ψ := by
    apply lipschitzWith_of_nnnorm_fderiv_le (𝕜:=ℝ) (hψ.differentiable (by simp))
    intro x
    rw [← hP,← NNReal.coe_le_coe,coe_nnnorm,← norm_iteratedFDeriv_one]
    exact ((P.norm_le_iff C).1 le_rfl).1 1 le_rfl x
  have hB (t : ℝ) : ‖ψ t‖ ≤ C := by rw [← hP]; exact P.norm_apply_le t
  obtain ⟨η,hη,hsmall⟩ := exists_norm_zero_small_of_lipschitz (E:=E) (F:=ℝ)
    hα₁ (⟨5*k*C,by positivity⟩ : ℝ≥0) hε
  let δ := min (1/2) (η/(C+1))
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ₁ : δ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  let f : E→ℝ := fun x=>δ*ψ ((k^2*‖x‖^2-1)/δ)
  have hf : ContDiff ℝ ∞ f := contDiff_const.mul (hψ.comp
    (((contDiff_const.mul (contDiff_norm_sq ℝ)).sub contDiff_const).div_const δ))
  have hfc := radialCutoff_compact (E:=E) hψs hk hδ hδ₁.le
  let a : BoundedHolder E ℝ m α := BoundedHolder.ofFun f (hasBoundedHolder_of_compactSupport hα₁.le hf hfc)
  have ha : (a : E→ℝ)=f := BoundedHolder.coe_ofFun _ _
  refine ⟨δ,hδ,hδ₁,a,?_ ,?_⟩
  · apply hsmall
    · rw [BoundedHolder.coe_lowerHolder,ha]
      exact cutoff_lipschitz hL hB hψs hk hδ hδ₁.le
    · intro x
      rw [show a.lowerHolder (Nat.zero_le m) hα₁.le x=f x by rw [BoundedHolder.coe_lowerHolder,ha]]
      dsimp [f]
      rw [abs_mul,abs_of_pos hδ]
      refine (mul_le_mul_of_nonneg_left (hB _) hδ.le).trans ?_
      have hh := (le_div_iff₀ (show 0<(C:ℝ)+1 by positivity)).1 (min_le_right (1/2:ℝ) (η/(C+1)))
      linarith
  · intro x hx
    rw [show a x=f x from congrFun ha x]
    have ht : (k^2*‖x‖^2-1)/δ ∈ Icc (-1:ℝ) 1 := by
      refine ⟨(le_div_iff₀ hδ).2 ?_,(div_le_iff₀ hδ).2 ?_⟩ <;> linarith [(abs_le.mp hx).1,(abs_le.mp hx).2]
    have hχt := (hχone _ ht).eq_of_nhds
    dsimp [f,ψ]
    rw [hχt]
    field_simp
    ring

end TruthMines.Results.KerrDeSitterUniqueness.HolderSpaces
end
