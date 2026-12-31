/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.KerrDeSitterUniqueness.AngularSchauder.ZonalGeometry
public import TruthMines.Results.KerrDeSitterUniqueness.AngularSchauder.CosineHolder
public import TruthMines.Results.KerrDeSitterUniqueness.AngularSchauder.DoubleRadialBound
public import TruthMines.Results.KerrDeSitterUniqueness.HolderSpaces.CutoffSplit

/-! # Uniform localized zonal lift on the actual Euclidean product -/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

open Set Filter Function
open scoped NNReal ContDiff Topology

namespace TruthMines.Results.KerrDeSitterUniqueness.AngularSchauder

open TruthMines.Core.Analysis.HolderSpaces
open TruthMines.Results.KerrDeSitterUniqueness.HolderSpaces

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y] [Nontrivial X] [Nontrivial Y]

/-- The actual Euclidean product of the two zonal ambient spaces. -/
abbrev ZonalProduct (X Y : Type*) := WithLp 2 (ZonalSpace X × ZonalSpace Y)

/-- Degree-zero homogeneous extension in the two radial coordinates. -/
def zonalLift (f : ℝ × ℝ → ℝ) (z : ZonalProduct X Y) : ℝ :=
  f (Real.arccos (zonalCos z.fst),Real.arccos (zonalCos z.snd))

private theorem zonalCos_abs_le_one {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (x : ZonalSpace V) : |zonalCos x| ≤ 1 := by
  by_cases hx : x=0
  · simp [hx,zonalCos]
  · rw [zonalCos,abs_div,abs_of_nonneg (norm_nonneg _),div_le_one (norm_pos_iff.mpr hx)]
    exact WithLp.norm_fst_le ℝ x

theorem zonalCos_arccos {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (x : ZonalSpace V) : Real.cos (Real.arccos (zonalCos x)) = zonalCos x :=
  Real.cos_arccos (abs_le.mp (zonalCos_abs_le_one x)).1 (abs_le.mp (zonalCos_abs_le_one x)).2

theorem IsCosinePolynomial.eq_of_cos_eq {f : ℝ × ℝ → ℝ} (hf : IsCosinePolynomial f)
    (z w : ℝ × ℝ) (h₁ : Real.cos z.1 = Real.cos w.1) (h₂ : Real.cos z.2 = Real.cos w.2) :
    f z = f w := by
  apply hf.induction
  · intro a b
    simp [cosineMonomial,h₁,h₂]
  · rfl
  · intro f g hf hg
    exact congrArg₂ (·+·) hf hg
  · intro c f hf
    exact congrArg (c • ·) hf

private def poleOpen {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (s : Bool) : Set (ZonalSpace V) :=
  {x | 0 < ‖x‖+(if s then -x.fst else x.fst)}

private theorem poleOpen_isOpen {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (s : Bool) : IsOpen (poleOpen (V := V) s) := by
  have hc : Continuous (fun x : ZonalSpace V => x.fst) := (WithLp.fstL 2 ℝ ℝ V).continuous
  cases s
  · exact isOpen_lt continuous_const (continuous_norm.add hc)
  · exact isOpen_lt continuous_const (continuous_norm.add hc.neg)

private theorem poleOpen_covers {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {x : ZonalSpace V} (hx : x ≠ 0) : x ∈ poleOpen false ∪ poleOpen true := by
  have hr := norm_pos_iff.mpr hx
  change (0 < ‖x‖+x.fst) ∨ (0 < ‖x‖+-x.fst)
  by_cases h : 0 ≤ x.fst
  · exact Or.inl (by linarith)
  · exact Or.inr (by linarith)

private def poleVector {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (s : Bool) (x : ZonalSpace V) : V := if s then southAngleVector x else northAngleVector x

private theorem poleVector_smooth {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (s : Bool) {x : ZonalSpace V} (hx : x ∈ poleOpen s) :
    ContDiffAt ℝ ∞ (poleVector s) x := by
  have hx0 : x ≠ 0 := by
    intro h; subst x
    cases s <;> simp [poleOpen] at hx
  cases s with
  | false => exact northAngleVector_smooth hx0 hx
  | true => exact southAngleVector_smooth hx0 (by simpa [poleOpen,sub_eq_add_neg] using hx)

private theorem poleVector_cos {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (s : Bool) {x : ZonalSpace V} (hx : x ∈ poleOpen s) :
    Real.cos (‖poleVector s x‖+(if s then Real.pi else 0)) = zonalCos x := by
  cases s with
  | false => simpa [poleVector] using northAngleVector_cos hx
  | true => simpa [poleVector] using southAngleVector_cos (by simpa [poleOpen,sub_eq_add_neg] using hx)

private def patchSet (s t : Bool) : Set (ZonalProduct X Y) :=
  {z | z.fst ∈ poleOpen s ∧ z.snd ∈ poleOpen t}

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] [Nontrivial X] [Nontrivial Y] in
private theorem patchSet_isOpen (s t : Bool) : IsOpen (patchSet (X := X) (Y := Y) s t) :=
  ((poleOpen_isOpen s).preimage (WithLp.fstL 2 ℝ (ZonalSpace X) (ZonalSpace Y)).continuous).inter
    ((poleOpen_isOpen t).preimage (WithLp.sndL 2 ℝ (ZonalSpace X) (ZonalSpace Y)).continuous)

private def patchMap (s t : Bool) (z : ZonalProduct X Y) : X × Y :=
  (poleVector s z.fst,poleVector t z.snd)

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] [Nontrivial X] [Nontrivial Y] in
private theorem patchMap_smooth (s t : Bool) {z : ZonalProduct X Y} (hz : z ∈ patchSet s t) :
    ContDiffAt ℝ ∞ (patchMap s t) z :=
  ((poleVector_smooth s hz.1).comp z (WithLp.fstL 2 ℝ (ZonalSpace X) (ZonalSpace Y)).contDiff.contDiffAt).prodMk
    ((poleVector_smooth t hz.2).comp z (WithLp.sndL 2 ℝ (ZonalSpace X) (ZonalSpace Y)).contDiff.contDiffAt)

/-- Uniform norm estimate on a single actual chart cutoff. -/
private theorem exists_one_chart_bound (m : ℕ) (α : ℝ≥0) (hα : 0 < α) (hα₁ : α ≤ 1)
    (s t : Bool) {χ : ZonalProduct X Y → ℝ} (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (hsupp : tsupport χ ⊆ patchSet s t) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : BoundedHolder (ℝ × ℝ) ℝ m α, IsCosinePolynomial (u : ℝ × ℝ → ℝ) →
      ∃ v : BoundedHolder (ZonalProduct X Y) ℝ m α,
        (v : ZonalProduct X Y → ℝ) = (fun z => χ z*zonalLift u z) ∧ ‖v‖ ≤ C*‖u‖ := by
  obtain ⟨φ,hφ,hφc,hφeq⟩ := exists_compact_smooth_extension hc
    (patchSet_isOpen s t) hsupp (fun z hz => patchMap_smooth s t hz)
  obtain ⟨A,hA,ha⟩ := exists_doubleRadial_bound (X := X) (Y := Y) m α hα hα₁
  obtain ⟨B,hB,hb⟩ := exists_compactMap_Holder_bound (G := ℝ) m α hα₁ hφ hφc
  let coeff : BoundedHolder (ZonalProduct X Y) ℝ m α := BoundedHolder.ofFun χ (hasBoundedHolder_of_compactSupport hα₁ hχ hc)
  have hcoeff : (coeff : ZonalProduct X Y → ℝ) = χ := BoundedHolder.coe_ofFun _ _
  refine ⟨(4*2^m)*‖coeff‖*B*A*2,by positivity,?_⟩
  intro u hu
  let c : ℝ × ℝ := (if s then Real.pi else 0,if t then Real.pi else 0)
  let u' := BoundedHolder.affineHolder (ContinuousLinearMap.id ℝ (ℝ × ℝ)) c
    ContinuousLinearMap.norm_id_le hα₁ u
  have hu' : (u' : ℝ × ℝ → ℝ) = fun z => u (z.1+c.1,z.2+c.2) := by
    funext z
    simp [u']
    rfl
  have hpoly' : IsCosinePolynomial (u' : ℝ × ℝ → ℝ) := by
    rw [hu']
    exact hu.translate_pole s t
  obtain ⟨v,hv,hvnorm⟩ := ha u' hpoly'
  obtain ⟨w,hw,hwnorm⟩ := hb v
  refine ⟨BoundedHolder.mulHolder hα₁ coeff w,?_ ,?_⟩
  · funext z
    rw [BoundedHolder.mulHolder_apply,hcoeff,hw,Function.comp_apply,hv]
    by_cases hz : χ z = 0
    · simp [hz]
    · have hzK : z ∈ tsupport χ := subset_closure hz
      have hzU := hsupp hzK
      rw [(hφeq z hzK).eq_of_nhds, doubleRadial,hu']
      congr 1
      apply hu.eq_of_cos_eq
      · exact (poleVector_cos s hzU.1).trans (zonalCos_arccos z.fst).symm
      · exact (poleVector_cos t hzU.2).trans (zonalCos_arccos z.snd).symm
  · have huNorm := BoundedHolder.norm_affineHolder_le (ContinuousLinearMap.id ℝ (ℝ × ℝ)) c
        ContinuousLinearMap.norm_id_le hα₁ u
    have hwNorm := hwnorm.trans (mul_le_mul_of_nonneg_left
      (hvnorm.trans (mul_le_mul_of_nonneg_left huNorm hA)) hB)
    exact (BoundedHolder.norm_mulHolder_le hα₁ coeff w).trans
      ((mul_le_mul_of_nonneg_left hwNorm (by positivity)).trans_eq (by ring))

/-- A compact coefficient away from the two genuine origins localizes
the actual double homogeneous lift. The estimate is uniform in the
cosine polynomial, with no angular cutoff or pole exclusions. -/
theorem exists_zonalLift_cutoff_bound (m : ℕ) (α : ℝ≥0) (hα : 0 < α) (hα₁ : α ≤ 1)
    {χ : ZonalProduct X Y → ℝ} (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (haway : ∀ z ∈ tsupport χ, z.fst ≠ 0 ∧ z.snd ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : BoundedHolder (ℝ × ℝ) ℝ m α, IsCosinePolynomial (u : ℝ × ℝ → ℝ) →
      ∃ v : BoundedHolder (ZonalProduct X Y) ℝ m α,
        (v : ZonalProduct X Y → ℝ) = (fun z => χ z*zonalLift u z) ∧ ‖v‖ ≤ C*‖u‖ := by
  let U : Bool → Set (ZonalProduct X Y) := fun s => {z | z.fst ∈ poleOpen s}
  let V : Bool → Set (ZonalProduct X Y) := fun t => {z | z.snd ∈ poleOpen t}
  have hU (s : Bool) : IsOpen (U s) :=
    (poleOpen_isOpen s).preimage (WithLp.fstL 2 ℝ (ZonalSpace X) (ZonalSpace Y)).continuous
  have hV (t : Bool) : IsOpen (V t) :=
    (poleOpen_isOpen t).preimage (WithLp.sndL 2 ℝ (ZonalSpace X) (ZonalSpace Y)).continuous
  have hcovU : tsupport χ ⊆ U false ∪ U true :=
    fun z hz => poleOpen_covers (haway z hz).1
  have hcovV : tsupport χ ⊆ V false ∪ V true :=
    fun z hz => poleOpen_covers (haway z hz).2
  obtain ⟨χ₀,χ₁,h₀,h₁,hc₀,hc₁,hs₀,hs₁,he⟩ := exists_cutoff_split hχ hc (hU false) (hU true) hcovU
  obtain ⟨χ₀₀,χ₀₁,h₀₀,h₀₁,hc₀₀,hc₀₁,hs₀₀,hs₀₁,he₀⟩ :=
    exists_cutoff_split h₀ hc₀ (hV false) (hV true) ((hs₀.trans inter_subset_left).trans hcovV)
  obtain ⟨χ₁₀,χ₁₁,h₁₀,h₁₁,hc₁₀,hc₁₁,hs₁₀,hs₁₁,he₁⟩ :=
    exists_cutoff_split h₁ hc₁ (hV false) (hV true) ((hs₁.trans inter_subset_left).trans hcovV)
  obtain ⟨A,hA,hA'⟩ := exists_one_chart_bound m α hα hα₁ false false h₀₀ hc₀₀
    (fun z hz => ⟨(hs₀ (hs₀₀ hz).1).2,(hs₀₀ hz).2⟩)
  obtain ⟨B,hB,hB'⟩ := exists_one_chart_bound m α hα hα₁ false true h₀₁ hc₀₁
    (fun z hz => ⟨(hs₀ (hs₀₁ hz).1).2,(hs₀₁ hz).2⟩)
  obtain ⟨C,hC,hC'⟩ := exists_one_chart_bound m α hα hα₁ true false h₁₀ hc₁₀
    (fun z hz => ⟨(hs₁ (hs₁₀ hz).1).2,(hs₁₀ hz).2⟩)
  obtain ⟨D,hD,hD'⟩ := exists_one_chart_bound m α hα hα₁ true true h₁₁ hc₁₁
    (fun z hz => ⟨(hs₁ (hs₁₁ hz).1).2,(hs₁₁ hz).2⟩)
  refine ⟨A+B+C+D,by positivity,?_⟩
  intro u hu
  obtain ⟨p,hp,hpn⟩ := hA' u hu
  obtain ⟨q,hq,hqn⟩ := hB' u hu
  obtain ⟨r,hr,hrn⟩ := hC' u hu
  obtain ⟨s,hs,hsn⟩ := hD' u hu
  refine ⟨p+q+r+s,?_,?_⟩
  · funext z
    simp only [BoundedHolder.add_apply,hp,hq,hr,hs]
    rw [he,he₀,he₁]
    ring
  · calc
      _ ≤ ‖p+q+r‖+‖s‖ := norm_add_le _ _
      _ ≤ (‖p+q‖+‖r‖)+‖s‖ := add_le_add (norm_add_le _ _) le_rfl
      _ ≤ (‖p‖+‖q‖)+‖r‖+‖s‖ := by linarith [norm_add_le p q]
      _ ≤ _ := by nlinarith

end TruthMines.Results.KerrDeSitterUniqueness.AngularSchauder
end
