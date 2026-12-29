module

public import TruthMines.Results.FiveBody.VisitEstimates

/-!
# Passage Ordering, Billing, and Pointwise Coverage

Reordering, invariant visits, visit speeds/clearance, unique closest pair, passages, fast/slow payments, slab tests, visit bills, passage charge, cost split, coverage, and pointwise reduction.
-/

@[expose] public section

noncomputable section

namespace TruthMines.FiveBody

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology

/-!
## Reordering just the three internal labels
-/

section

variable {ι : Type*} {M : ι → ℝ} (hm : ∀ i, 0 < M i)
    (p : Fin 5 ≃ ι) (r : Fin 3 ≃ Fin 3) (q u : ℝ → Config ι) (t : ℝ)

def reorder : Fin 5 ≃ ι :=
  finSumFinEquiv.symm.trans ((Equiv.sumCongr r (Equiv.refl (Fin 2))).trans
    (finSumFinEquiv.trans p))

lemma reorder_inner (i : Fin 3) : reorder p r (Fin.castAdd 2 i) = p (Fin.castAdd 2 (r i)) := by
  simp [reorder]
  rw [finSumFinEquiv_symm_apply_castAdd]
  rfl

lemma reorder_outer (i : Fin 2) : reorder p r (Fin.natAdd 3 i) = p (Fin.natAdd 3 i) := by
  simp [reorder]
  rw [finSumFinEquiv_symm_apply_natAdd]
  rfl

lemma re_mass (i : Fin 3) :
    (labelMasses M hm (reorder p r)).internal i = (labelMasses M hm p).internal (r i) := by
  have he (f : Fin 5 ≃ ι) (j : Fin 3) :
      (labelMasses M hm f).internal j = M (f (Fin.castAdd 2 j)) := by fin_cases j <;> rfl
  rw [he,he,reorder_inner]

lemma re_mass_total :
    (labelMasses M hm (reorder p r)).triple.total = (labelMasses M hm p).triple.total := by
  rw [← Masses.internal_total,← Masses.internal_total]
  simp only [re_mass]
  exact r.sum_comp _

lemma re_positions (i : Fin 3) :
    (labeled q u (reorder p r)).internal t i = (labeled q u p).internal t (r i) := by
  have he (f : Fin 5 ≃ ι) (j : Fin 3) :
      (labeled q u f).internal t j = q t (f (Fin.castAdd 2 j)) := by fin_cases j <;> rfl
  rw [he,he,reorder_inner]

lemma re_velocities (i : Fin 3) :
    (labeled q u (reorder p r)).internalVelocity t i = (labeled q u p).internalVelocity t (r i) := by
  have he (f : Fin 5 ≃ ι) (j : Fin 3) :
      (labeled q u f).internalVelocity t j = u t (f (Fin.castAdd 2 j)) := by fin_cases j <;> rfl
  rw [he,he,reorder_inner]

lemma re_left : (labeled q u (reorder p r)).left = (labeled q u p).left :=
  congrArg (particle q u) (reorder_outer p r 0)

lemma re_right : (labeled q u (reorder p r)).right = (labeled q u p).right :=
  congrArg (particle q u) (reorder_outer p r 1)

lemma re_center : (labeled q u (reorder p r)).cluster (labelMasses M hm (reorder p r)) =
    (labeled q u p).cluster (labelMasses M hm p) := by
  let m := labelMasses M hm p
  let m' := labelMasses M hm (reorder p r)
  apply Motion.mk.injEq _ _ _ _ |>.mpr
  constructor
  · funext s
    change m'.barycenter ((labeled q u (reorder p r)).internal s) =
      m.barycenter ((labeled q u p).internal s)
    apply smul_right_injective Space m'.triple.total_pos.ne'
    dsimp only
    rw [← Masses.internal_moment,show m'.triple.total = m.triple.total from re_mass_total hm p r,
      ← Masses.internal_moment]
    simp only [moment,m',m,re_mass,re_positions]
    exact r.sum_comp (fun j => (labelMasses M hm p).internal j • (labeled q u p).internal s j)
  · funext s
    change m'.barycenter ((labeled q u (reorder p r)).internalVelocity s) =
      m.barycenter ((labeled q u p).internalVelocity s)
    apply smul_right_injective Space m'.triple.total_pos.ne'
    dsimp only
    rw [← Masses.internal_moment,show m'.triple.total = m.triple.total from re_mass_total hm p r,
      ← Masses.internal_moment]
    simp only [moment,m',m,re_mass,re_velocities]
    exact r.sum_comp (fun j => (labelMasses M hm p).internal j • (labeled q u p).internalVelocity s j)

end

/-!
## Invariance of a visit, its size derivative and spin under reordering
-/

section

variable {ι : Type*} {M : ι → ℝ} (hm : ∀ i, 0 < M i)
    (p : Fin 5 ≃ ι) (r : Fin 3 ≃ Fin 3) (q u : ℝ → Config ι) (t : ℝ)

lemma re_size :
    (labeled q u (reorder p r)).size (labelMasses M hm (reorder p r)) =
      (labeled q u p).size (labelMasses M hm p) := by
  funext s
  rw [System.size,System.size,System.size_identity,System.size_identity,re_center]
  simp only [inertia,re_mass,re_positions]
  exact congrArg Real.sqrt (r.sum_comp (fun j => (labelMasses M hm p).internal j *
    ‖(labeled q u p).internal s j - ((labeled q u p).cluster (labelMasses M hm p)).q s‖^2))

lemma re_gap :
    (labeled q u (reorder p r)).clearance₃ (labelMasses M hm (reorder p r)) =
      (labeled q u p).clearance₃ (labelMasses M hm p) := by
  funext s
  rw [System.clearance₃,System.clearance₃,System.out,System.out,re_left,re_right,re_center]

lemma re_rotation :
    (labeled q u (reorder p r)).rotation (labelMasses M hm (reorder p r)) =
      (labeled q u p).rotation (labelMasses M hm p) := by
  funext s
  rw [System.rotation_identity,System.rotation_identity,re_center,
    cluster_rotation,cluster_rotation]
  simp only [re_mass,re_positions,re_velocities]
  exact r.sum_comp (fun j => (labelMasses M hm p).internal j • spin
    ((labeled q u p).internal s j - ((labeled q u p).cluster (labelMasses M hm p)).q s)
    ((labeled q u p).internalVelocity s j))

lemma re_rate [Fintype ι] {I : Set ℝ} (h : Regular M q u I) (ht : t ∈ I) :
    (labeled q u (reorder p r)).rate (labelMasses M hm (reorder p r)) t =
      (labeled q u p).rate (labelMasses M hm p) t := by
  have he := (h.newton hm (reorder p r) ht).size_deriv (h.binary_ne (reorder p r) ht)
  rw [re_size] at he
  exact he.unique ((h.newton hm p ht).size_deriv (h.binary_ne p ht))

lemma re_closest_iff :
    (labeled q u (reorder p r)).Closest (labelMasses M hm (reorder p r)) t ↔
      let x := (labeled q u p).internal t
      ‖x (r 1)-x (r 0)‖ ≤ ‖x (r 2)-x (r 0)‖ ∧
        ‖x (r 1)-x (r 0)‖ ≤ ‖x (r 2)-x (r 1)‖ := by
  rw [System.closest_iff]
  dsimp only
  simp only [← re_positions]
  rfl

def canonical (r : Fin 3 ≃ Fin 3) : Prop :=
  r = Equiv.refl _ ∨ r = Equiv.swap 1 2 ∨ r = Equiv.swap 0 2

theorem choose_closest :
    ∃ r : Fin 3 ≃ Fin 3, (labeled q u (reorder p r)).Closest (labelMasses M hm (reorder p r)) t ∧
      ((labeled q u p).Closest (labelMasses M hm p) t → reorder p r = p) ∧ canonical r := by
  let x := (labeled q u p).internal t
  have hid : reorder p (Equiv.refl _) = p := by
    ext i
    fin_cases i <;> rfl
  by_cases h : (labeled q u p).Closest (labelMasses M hm p) t
  · exact ⟨Equiv.refl _,by rw [hid]; exact h,fun _ => hid,Or.inl rfl⟩
  have he : ¬ (‖x 1-x 0‖ ≤ ‖x 2-x 0‖ ∧ ‖x 1-x 0‖ ≤ ‖x 2-x 1‖) :=
    mt System.closest_iff.mpr h
  rcases le_total ‖x 2-x 0‖ ‖x 2-x 1‖ with hl|hr
  · refine ⟨Equiv.swap 1 2,(re_closest_iff hm p _ q u t).mpr ?_,fun hh => (h hh).elim,
      Or.inr (Or.inl rfl)⟩
    change ‖x 2-x 0‖ ≤ ‖x 1-x 0‖ ∧ ‖x 2-x 0‖ ≤ ‖x 1-x 2‖
    rw [norm_sub_rev (x 1) (x 2)]
    exact ⟨le_of_not_gt fun hu => he ⟨hu.le,hu.le.trans hl⟩,hl⟩
  · refine ⟨Equiv.swap 0 2,(re_closest_iff hm p _ q u t).mpr ?_,fun hh => (h hh).elim,
      Or.inr (Or.inr rfl)⟩
    change ‖x 1-x 2‖ ≤ ‖x 0-x 2‖ ∧ ‖x 1-x 2‖ ≤ ‖x 0-x 1‖
    rw [norm_sub_rev (x 1),norm_sub_rev (x 0) (x 2),norm_sub_rev (x 0) (x 1)]
    exact ⟨hr,le_of_not_gt fun hu => he ⟨hu.le.trans hr,hu.le⟩⟩

end

/-!
## Speeds of the effective centers during an isolated visit
-/

section

namespace System

structure Speeds (X : System) (m : Masses) (U t : ℝ) : Prop where
  first : ‖(X.binary m).u t‖ ≤ U
  third : ‖X.third.u t‖ ≤ U
  left : ‖X.left.u t‖ ≤ U
  right : ‖X.right.u t‖ ≤ U

structure OuterSpeeds (X : System) (m : Masses) (U t : ℝ) : Prop where
  triple : ‖(X.cluster m).u t‖ ≤ U
  left : ‖X.left.u t‖ ≤ U
  right : ‖X.right.u t‖ ≤ U

variable {X : System} {m : Masses} {U t : ℝ}

lemma Speeds.outer (h : X.Speeds m U t) : X.OuterSpeeds m U t :=
  ⟨m.triple.center_norm h.first h.third,h.left,h.right⟩

lemma Speeds.messenger (h : X.Speeds m U t) :
    ‖X.momentum m t‖ ≤ m.triple.μ * (2*U) := by
  rw [momentum,norm_smul,Real.norm_of_nonneg m.triple.μ_pos.le,two_mul]
  exact mul_le_mul_of_nonneg_left (norm_sub_le_of_le h.third h.first) m.triple.μ_pos.le

end System

variable {ι : Type*} [Fintype ι] {M : ι → ℝ} {hm : ∀ i, 0 < M i}
    (p : Fin 5 ≃ ι) {q u : ℝ → Config ι} {t d B U Q : ℝ}

theorem Guard.visit_speeds (h : Guard hm d B (q t) (u t)) (hu : SpeedCap M B U)
    (hi : (labeled q u p).Isolated (labelMasses M hm p) Q t) (hd : 2*d ≤ Q)
    (hc : (labeled q u p).Closest (labelMasses M hm p) t) :
    (labeled q u p).Speeds (labelMasses M hm p) U t := by
  have he : d ≤ Q/2 := by linarith
  have ha : d ≤ ‖q t (p 4)-q t (p 3)‖ :=
    (he.trans (half_le_self hi.positive.le)).trans (le_min_iff.mp hi.gap).1
  have h₃ : ‖u t (p 3)‖ ≤ U := by
    apply hu.single h
    intro i hn
    obtain ⟨a,rfl⟩ := p.surjective i
    fin_cases a
    · rw [norm_sub_rev]; exact he.trans (hi.between 0 0)
    · rw [norm_sub_rev]; exact he.trans (hi.between 1 0)
    · rw [norm_sub_rev]; exact he.trans (hi.between 2 0)
    · exact (hn rfl).elim
    · exact ha
  have h₄ : ‖u t (p 4)‖ ≤ U := by
    apply hu.single h
    intro i hn
    obtain ⟨a,rfl⟩ := p.surjective i
    rw [norm_sub_rev]
    fin_cases a
    · exact he.trans (hi.between 0 1)
    · exact he.trans (hi.between 1 1)
    · exact he.trans (hi.between 2 1)
    · exact ha
    · exact (hn rfl).elim
  rcases le_total d ‖q t (p 1)-q t (p 0)‖ with hr|hr
  · have hs (i : ι) := hu.single h i fun j hij => hr.trans
      (labeled_separation hm p hi hc i j hij)
    exact ⟨(labelMasses M hm p).pair.center_norm (hs _) (hs _),hs _,h₃,h₄⟩
  have hij := p.injective.ne (by decide : (0:Fin 5) ≠ 1)
  have hh := h.others_far hij hr (p.injective.ne (by decide : (0:Fin 5) ≠ 2))
    (p.injective.ne (by decide))
  refine ⟨hu.group h _ _ hij (by linarith [h.positive]),?_,h₃,h₄⟩
  change ‖u t (p 2)‖ ≤ U
  apply hu.single h
  intro i hn
  obtain ⟨a,rfl⟩ := p.surjective i
  fin_cases a
  · rw [norm_sub_rev]; exact hh.1
  · rw [norm_sub_rev]; exact hh.2
  · exact (hn rfl).elim
  · exact he.trans (hi.between 2 0)
  · exact he.trans (hi.between 2 1)

theorem Guard.outer_speeds (h : Guard hm d B (q t) (u t)) (hu : SpeedCap M B U)
    (hs : (labeled q u p).size (labelMasses M hm p) t ≤ 2)
    (hq : Q ≤ (labeled q u p).clearance₃ (labelMasses M hm p) t)
    (hQ : ∀ r, 4*(labelMasses M hm (reorder p r)).extent ≤ Q) (hd : 2*d ≤ Q) :
    (labeled q u p).OuterSpeeds (labelMasses M hm p) U t := by
  obtain ⟨r,hc,_⟩ := choose_closest hm p q u t
  have hi : (labeled q u (reorder p r)).Isolated (labelMasses M hm (reorder p r)) Q t :=
    ⟨by rwa [re_size],by rwa [re_gap],hQ r⟩
  have he := (h.visit_speeds (reorder p r) hu hi hd hc).outer
  exact ⟨by rw [← re_center hm p r]; exact he.triple,
    by rw [← re_left p r]; exact he.left,by rw [← re_right p r]; exact he.right⟩

end

/-!
## An exterior distance attaining the minimum at entry

Choose a single edge at entry and follow it even if the minimum changes
hands. Its rate can be integrated without differentiating a minimum.
-/

section

namespace System
variable (X : System) (m : Masses)

def edge : Fin 3 → Motion := ![X.out,X.left-X.cluster m,X.right-X.cluster m]
def edgeSize (i : Fin 3) (t : ℝ) := ‖(X.edge m i).q t‖
def edgeRate (i : Fin 3) (t : ℝ) :=
  ⟪(X.edge m i).q t,(X.edge m i).u t⟫ / X.edgeSize m i t

lemma edge_lower (i : Fin 3) (t : ℝ) : X.clearance₃ m t ≤ X.edgeSize m i t := by
  fin_cases i
  · exact min_le_left _ _
  · exact (min_le_right _ _).trans (min_le_left _ _)
  · exact (min_le_right _ _).trans (min_le_right _ _)

lemma edge_at (t : ℝ) : ∃ i, X.edgeSize m i t = X.clearance₃ m t := by
  rw [clearance₃]
  rcases min_choice ‖X.out.q t‖
      (min ‖X.left.q t-(X.cluster m).q t‖ ‖X.right.q t-(X.cluster m).q t‖) with h|h
  · exact ⟨0,h.symm⟩
  rw [h]
  rcases min_choice ‖X.left.q t-(X.cluster m).q t‖ ‖X.right.q t-(X.cluster m).q t‖ with h'|h'
  · exact ⟨1,h'.symm⟩
  · exact ⟨2,h'.symm⟩

variable {X m} {t a b U : ℝ}

lemma Newton.edge_moves (h : X.Newton m t) (i : Fin 3) : (X.edge m i).Moves t := by
  fin_cases i
  · exact h.exterior
  · exact h.q₄.sub h.cluster
  · exact h.q₅.sub h.cluster

lemma Newton.edge_cont (h : X.Newton m t) (i : Fin 3) : ContinuousAt (X.edge m i).u t := by
  fin_cases i
  · exact (h.u₅.sub h.u₄).continuous
  · exact (h.u₄.sub h.cluster_accel).continuous
  · exact (h.u₅.sub h.cluster_accel).continuous

lemma Newton.edge_deriv (h : X.Newton m t) (hp : 0 < X.clearance₃ m t) (i : Fin 3) :
    HasDerivAt (X.edgeSize m i) (X.edgeRate m i t) t ∧ ContinuousAt (X.edgeRate m i) t := by
  have he := hp.trans_le (X.edge_lower m i t)
  have hc := (h.edge_moves i).continuous
  exact ⟨norm_deriv (h.edge_moves i) (norm_pos_iff.mp he),
    (hc.inner (𝕜 := ℝ) (h.edge_cont i)).div hc.norm he.ne'⟩

lemma Newton.clearance_cont (h : X.Newton m t) : ContinuousAt (X.clearance₃ m) t :=
  (h.edge_moves 0).continuous.norm.inf
    ((h.edge_moves 1).continuous.norm.inf (h.edge_moves 2).continuous.norm)

lemma OuterSpeeds.edge_speed (h : X.OuterSpeeds m U t) (i : Fin 3) :
    ‖(X.edge m i).u t‖ ≤ 2*U := by
  rw [two_mul]
  fin_cases i
  · exact norm_sub_le_of_le h.right h.left
  · exact norm_sub_le_of_le h.left h.triple
  · exact norm_sub_le_of_le h.right h.triple

lemma OuterSpeeds.rate_bound (h : X.OuterSpeeds m U t) (hp : 0 < X.clearance₃ m t) (i : Fin 3) :
    X.edgeRate m i t ≤ 2*U := by
  rw [edgeRate,div_le_iff₀' (hp.trans_le (X.edge_lower m i t))]
  exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (h.edge_speed i) (norm_nonneg _))

lemma gap_change (hab : a ≤ b) (hn : ∀ t ∈ Icc a b, X.Newton m t)
    (hu : ∀ t ∈ Icc a b, X.OuterSpeeds m U t) :
    X.clearance₃ m b - X.clearance₃ m a ≤ (2*U)*(b-a) := by
  obtain ⟨i,hi⟩ := X.edge_at m a
  have he : ‖(X.edge m i).q b-(X.edge m i).q a‖ ≤ (b-a)*(2*U) :=
    change_le_const hab (fun t ht => ⟨_,(hn t ht).edge_moves i,(hu t ht).edge_speed i⟩)
  have hb := X.edge_lower m i b
  unfold edgeSize at hi hb
  linarith only [he,hb,hi,norm_sub_norm_le ((X.edge m i).q b) ((X.edge m i).q a)]

end System

end

/-!
## Transport of work to the chart of a fast reference point

A canonical chart is one of the three with the original ordering of
the inner pair or a swap with the third particle.
-/

section

namespace System

def Strict (X : System) (m : Masses) (t : ℝ) :=
  margin m.pair (X.x.q t) ((X.y m).q t) < 0

lemma strict_iff {X : System} {m : Masses} {t : ℝ} :
    X.Strict m t ↔ ‖X.second.q t-X.first.q t‖ < ‖X.third.q t-X.first.q t‖ ∧
    ‖X.second.q t-X.first.q t‖ < ‖X.third.q t-X.second.q t‖ := by
  unfold Strict margin
  simp only [x,y,binary,Motion.bary,Motion.sub_q,PairMass.particle_one,
    PairMass.particle_two,sub_neg,lt_min_iff]

lemma Strict.closest {X : System} {m : Masses} {t : ℝ} (h : X.Strict m t) :
    X.Closest m t := le_of_lt h

end System

variable {ι : Type*} {M : ι → ℝ} (hm : ∀ i, 0 < M i)
    (p : Fin 5 ≃ ι) (r : Fin 3 ≃ Fin 3) (q u : ℝ → Config ι) (t : ℝ)

lemma strict_chart (hr : canonical r) (hc : (labeled q u p).Closest (labelMasses M hm p) t)
    (hs : (labeled q u (reorder p r)).Strict (labelMasses M hm (reorder p r)) t) :
    reorder p r = p := by
  let x := (labeled q u p).internal t
  have he : ‖x 1-x 0‖ ≤ ‖x 2-x 0‖ ∧ ‖x 1-x 0‖ ≤ ‖x 2-x 1‖ := System.closest_iff.mp hc
  have h₁ : ‖x (r 1)-x (r 0)‖ < ‖x (r 2)-x (r 0)‖ ∧
      ‖x (r 1)-x (r 0)‖ < ‖x (r 2)-x (r 1)‖ := by
    unfold x
    simp only [← re_positions]
    exact System.strict_iff.mp hs
  rcases hr with rfl|rfl|rfl
  · ext i
    fin_cases i <;> rfl
  · exact (he.1.not_gt h₁.1).elim
  · have hh : ‖x 1-x 2‖ < ‖x 0-x 1‖ := h₁.2
    rw [norm_sub_rev (x 1),norm_sub_rev (x 0)] at hh
    exact (he.2.not_gt hh).elim

lemma work_eq (v : ℝ) :
    let m := labelMasses M hm p
    let X := labeled q u p
    workTerm hm (p 0) (p 1) (p 2) v (q t) (u t) =
      ‖m.triple.μ⁻¹ • X.momentum m t‖/‖(X.y m).q t‖^4/v^6 := by
  dsimp only
  rw [System.momentum,inv_smul_smul₀ (labelMasses M hm p).triple.μ_pos.ne']
  rfl

lemma hard_closest {A v : ℝ} (hv : 0 < v) (hs : Safe hm A v (q t) (u t))
    (ha : (massesAt hm (p 0) (p 1)).hardRadius ≤ A/2)
    (he : binding hm (q t) (u t) (p 0) (p 1) ≤ -(v^2/2)) :
    (labeled q u p).Closest (labelMasses M hm p) t := by
  let m := labelMasses M hm p
  let X := labeled q u p
  have hx : ‖X.x.q t‖ ≤ (A/v^2)/2 := by
    rw [div_right_comm]
    exact (m.pair.hard_bound hv he).trans (div_le_div_of_nonneg_right ha (sq_nonneg _))
  have hy : A/v^2 ≤ ‖(X.y m).q t‖ :=
    hs.exterior hv (p.injective.ne (by decide)) ha he
      ⟨p 2,p.injective.ne (by decide),p.injective.ne (by decide)⟩
  have hh := m.pair.source_gap (q₁ := X.first.q t) (q₂ := X.second.q t)
    (P := X.third.q t) hx hy
  exact System.closest_iff.mpr ⟨hx.trans hh.1,hx.trans hh.2⟩

end

/-!
## Specializing the visit conditions to a stopped trajectory

Here U is the upper speed of singles and group centers in units of v.
-/

section

variable {ι : Type*} [Fintype ι] {M : ι → ℝ} {hm : ∀ i, 0 < M i}
    {p : Fin 5 ≃ ι} {q u : ℝ → Config ι} {a b c t T Q v U E : ℝ}

structure Passage (hm : ∀ i, 0 < M i) (p : Fin 5 ≃ ι) (q u : ℝ → Config ι)
    (a b Q v U E : ℝ) : Prop where
  regular : Regular M q u (Icc a b)
  energy : ∀ t ∈ Icc a b, |totalEnergy M (q t) (u t)| ≤ E
  isolated : ∀ t ∈ Icc a b, (labeled q u p).Isolated (labelMasses M hm p) Q t
  outer : ∀ t ∈ Icc a b, (labeled q u p).OuterSpeeds (labelMasses M hm p) (U*v) t
  speed : ∀ t ∈ Icc a b, (labeled q u p).Closest (labelMasses M hm p) t →
    (labeled q u p).Speeds (labelMasses M hm p) (U*v) t
  entry : (labeled q u p).size (labelMasses M hm p) a = 2 ∨
    (labeled q u p).clearance₃ (labelMasses M hm p) a = Q

abbrev visitTimes (hm : ∀ i, 0 < M i) (p : Fin 5 ≃ ι) (q u : ℝ → Config ι) (Q T : ℝ) :=
  visitRegion ((labeled q u p).size (labelMasses M hm p))
    ((labeled q u p).clearance₃ (labelMasses M hm p)) Q T

def Enters (hm : ∀ i, 0 < M i) (p : Fin 5 ≃ ι) (q u : ℝ → Config ι) (Q a : ℝ) :=
  (labeled q u p).size (labelMasses M hm p) a = 2 ∨
    (labeled q u p).clearance₃ (labelMasses M hm p) a = Q

theorem Stopped.passage [DecidableEq ι] {A B : ℝ} (h : Stopped hm A B v T q u)
    (hp : Parameters hm A B U) (hv : 0 < v) (hz : Box M E (q 0,u 0))
    (hQ : ∀ f, 4*(labelMasses M hm f).extent ≤ Q) (hd : 2*(1/v^2) ≤ Q)
    (hs : Icc a b ⊆ visitTimes hm p q u Q T) (he : Enters hm p q u Q a)
    (r : Fin 3 ≃ Fin 3) : Passage hm (reorder p r) q u a b Q v U E := by
  have ht : Icc a b ⊆ Icc 0 T := fun s hu => (hs hu).1
  have hi (s) (hu : s ∈ Icc a b) :
      (labeled q u (reorder p r)).Isolated (labelMasses M hm (reorder p r)) Q s :=
    ⟨by rw [re_size]; exact (hs hu).2.1,by rw [re_gap]; exact (hs hu).2.2,hQ _⟩
  refine ⟨h.regular.mono ht,?_,hi,?_,?_,?_⟩
  · intro s hu
    rw [h.regular.conserve_energy (ht hu)]
    exact hz.energy
  · intro s hu
    exact (h.guard hp hv s (ht hu)).outer_speeds _ (hp.speed_cap hv)
      (hi s hu).size (hi s hu).gap (fun _ => hQ _) hd
  · intro s hu hc
    exact (h.guard hp hv s (ht hu)).visit_speeds _ (hp.speed_cap hv) (hi s hu) hd hc
  · rw [re_size,re_gap]
    exact he

namespace Passage

lemma newton (h : Passage hm p q u a b Q v U E) (t : ℝ) (ht : t ∈ Icc a b) :
    (labeled q u p).Newton (labelMasses M hm p) t := h.regular.newton hm p ht

lemma torque (h : Passage hm p q u a b Q v U E) {s : ℝ}
    (ht : t ∈ Icc a b) (hs : s ∈ Icc a b) :
    let m := labelMasses M hm p
    let X := labeled q u p
    ‖X.rotation m t-X.rotation m s‖ ≤ (b-a)*(88*m.outer.total/Q^3) :=
  System.visit_torque h.newton h.isolated ht hs

lemma size_deriv (h : Passage hm p q u a b Q v U E) (t : ℝ) (ht : t ∈ Icc a b) :
    let m := labelMasses M hm p
    let X := labeled q u p
    HasDerivAt (X.size m) (X.rate m t) t :=
  (h.newton t ht).size_deriv (h.regular.binary_ne p ht)

lemma rate_cont (h : Passage hm p q u a b Q v U E) :
    ContinuousOn ((labeled q u p).rate (labelMasses M hm p)) (Icc a b) :=
  fun _ ht => ((h.newton _ ht).rate_cont (h.regular.binary_ne p ht)).continuousWithinAt

end Passage

end

/-!
## Fast-visit estimate on a stopped Newtonian trajectory

All derivatives, the energy bound and persistence of the closest pair
are consequences of the equations and the stopping estimates.
-/

section

open Real

variable {ι : Type*} [Fintype ι] {M : ι → ℝ} {hm : ∀ i, 0 < M i}
    {p : Fin 5 ≃ ι} {q u : ℝ → Config ι} {a b c t T Q v U E : ℝ}

def inward (X : System) (m : Masses) (t : ℝ) :=
  ENNReal.ofReal (incomingWeight (X.momentum m t) ‖X.rotation m t‖ * (-X.rate m t))

def HitsInterior (X : System) (m : Masses) (Q c : ℝ) :=
  X.size m c ≤ 1 ∧ 4*Q < X.clearance₃ m c

namespace Passage

variable {C K H t₀ : ℝ} {f g : ℝ → ENNReal}

theorem fast (h : Passage hm p q u a b Q v U E) (hv : 0 < v) (hu : 0 < U)
    (hC : 0 < C) (hH : 4 ≤ H) (hK : 4 ≤ K) (hc : c ∈ Icc a b) (ht : t₀ ∈ Icc a b)
    (m : Masses) (hm' : m = labelMasses M hm p) (X : System) (hX : X = labeled q u p)
    (hU : 2*m.triple.μ*U ≤ C) (hA : 128*momentumLimit hm p E ≤ K)
    (hF : 128*π*(8*m.triple.μ*m.total) ≤ m.triple.μ⁻¹*K)
    (hL : (b-a)*(88*m.outer.total/Q^3)*(C*v) ≤ 1)
    (hs : 2*(U*v)*(4*m.extent/(m.triple.μ⁻¹*(H/2))) ≤ 3*Q)
    (h₀ : X.Closest m t₀) (h₁ : H ≤ 1+‖X.momentum m t₀‖)
    (h₂ : K < (1+‖X.momentum m t₀‖)*‖X.rotation m t₀‖) (hi : HitsInterior X m Q c)
    (hf : ∀ t ∈ Icc a b, X.Strict m t →
      f t ≤ ENNReal.ofReal (workTerm hm (p 0) (p 1) (p 2) v (q t) (u t)))
    (hg : ∀ t ∈ Icc a b, X.Strict m t → H/4 ≤ ‖X.momentum m t‖ →
      1 ≤ X.size m t → X.rate m t < 0 → inward X m t ≤ g t) :
    (∫⁻ t in Icc a b, f t) ≤ ENNReal.ofReal (512000*π*C^6) * ∫⁻ t in Icc a b, g t := by
  subst m X
  let m := labelMasses M hm p
  let X := labeled q u p
  let w := ‖X.momentum m t₀‖
  let L := ‖X.rotation m t₀‖/2
  have hw : H/2 ≤ w := by unfold w; linarith
  have hw' : 1 ≤ w := by linarith
  have hp := m.triple.μ_pos
  have hρ := inv_pos.mpr hp
  have ht' := m.total_pos
  have hE := (abs_nonneg _).trans (h.energy t₀ ht)
  have he := momentumLimit_nonneg hm p hE
  have h₃ : K < 4*w*L := by
    refine h₂.trans_le ?_
    change (1+w)*‖X.rotation m t₀‖ ≤ _
    unfold L
    linarith only [mul_le_mul_of_nonneg_right hw' (norm_nonneg (X.rotation m t₀))]
  have hl : 0 < L := pos_of_mul_pos_right (lt_trans (by linarith : 0 < K) h₃) (by linarith)
  have hb : w ≤ C*v := by
    apply ((h.speed t₀ ht h₀).messenger).trans
    linarith only [mul_le_mul_of_nonneg_right hU hv.le]
  have hT : (b-a)*(88*m.outer.total/Q^3) ≤ L := by
    apply le_of_mul_le_mul_right _ (mul_pos hC hv)
    linarith only [hL,h₃,hK,mul_le_mul_of_nonneg_right hb hl.le]
  have hgap := System.gap_change hc.1
    (fun s hz => h.newton s (Icc_subset_Icc_right hc.2 hz))
    (fun s hz => h.outer s (Icc_subset_Icc_right hc.2 hz))
  refine fast_visit (m := m.pair) (x := X.x.q) (y := (X.y m).q) (z := X.innerMomentum m)
    (p := X.momentum m) (S := X.size m) (d := X.rate m) (Q := X.clearance₃ m)
    (Y := m.extent) (Z := 2*(U*v)) hc ht hw' hρ he (F := 8*m.triple.μ*m.total)
    (by positivity) hl hv hC hb (by linarith only [hA,h₃]) ?_ (by linarith only [hK,h₃]) rfl h₀
    (fun t hz => (h.newton t hz).inner.continuous.continuousWithinAt)
    (fun t hz => (h.newton t hz).momentum_cont.continuousWithinAt)
    (fun t hz => (h.newton t hz).messenger_deriv)
    (fun t hz => (System.extent_bound (h.isolated t hz).size).2)
    (by change ‖X.rotation m t₀‖ = 2*L; unfold L; ring)
    (fun t hz => (h.torque hz ht).trans hT)
    (fun t hz hc' => labeled_momentum hm p (h.isolated t hz) hc'
      (h.regular.binary_ne p hz) (h.energy t hz))
    (fun t hz hc' => (h.isolated t hz).momentum_deriv (h.newton t hz) hc'
      (h.regular.binary_ne p hz))
    h.size_deriv h.rate_cont h.entry hi.1 hi.2 (by positivity) hgap ?_ ?_ ?_
  · change 32*π*(8*m.triple.μ*m.total) < m.triple.μ⁻¹*w*L
    linarith only [hF,mul_lt_mul_of_pos_left h₃ hρ]
  · have hh : 0 < H := by linarith
    apply le_trans _ hs
    have := m.extent_pos
    gcongr
  · intro t hz hc'
    have hh := hf t hz hc'
    rwa [work_eq hm p q u t v] at hh
  · intro t hz hc' hw'' hs' hd
    exact hg t hz hc' (by linarith) hs' hd

end Passage

end

/-!
## Slow visits with changes of the closest pair

Select a chart pointwise with priority for the original pair when tied.
No regularity of the selection is required.
-/

section

variable {ι : Type*} [Fintype ι] {M : ι → ℝ} {hm : ∀ i, 0 < M i}
    {p : Fin 5 ≃ ι} {q u : ℝ → Config ι} {a b c t T Q v U E : ℝ}

def Selected (hm : ∀ i, 0 < M i) (p : Fin 5 ≃ ι) (q u : ℝ → Config ι) (t : ℝ)
    (r : Fin 3 ≃ Fin 3) :=
  (labeled q u (reorder p r)).Closest (labelMasses M hm (reorder p r)) t ∧
  ((labeled q u p).Closest (labelMasses M hm p) t → reorder p r = p) ∧ canonical r

def messenger (hm : ∀ i, 0 < M i) (p : Fin 5 ≃ ι) (q u : ℝ → Config ι) (t : ℝ) :=
  (labeled q u p).momentum (labelMasses M hm p) t

def Narrow (hm : ∀ i, 0 < M i) (p : Fin 5 ≃ ι) (q u : ℝ → Config ι) (t K H : ℝ) :=
  ∀ r, Selected hm p q u t r → 1+‖messenger hm (reorder p r) q u t‖ < H →
    ‖(labeled q u p).rotation (labelMasses M hm p) t‖ ≤ K/H

omit [Fintype ι] in
lemma same_order (p : Fin 5 ≃ ι) : reorder p (Equiv.refl _) = p := by
  ext i
  fin_cases i <;> rfl

namespace Passage

variable {K H : ℝ} {g : ℝ → ENNReal}

theorem slow (h : Passage hm p q u a b Q v U E) (hH : 0 < H) (hK : 0 ≤ K) (hc : c ∈ Icc a b)
    (m : Masses) (hm' : m = labelMasses M hm p) (X : System) (hX : X = labeled q u p)
    (hL : (b-a)*(88*m.outer.total/Q^3) ≤ K/H)
    (hi : HitsInterior X m Q c) (hsmall : Narrow hm p q u c K H)
    (hl : ∀ t ∈ Icc a b, ∀ r, Selected hm p q u t r →
      H ≤ 1+‖messenger hm (reorder p r) q u t‖ →
      (1+‖messenger hm (reorder p r) q u t‖)*‖X.rotation m t‖ ≤ K)
    (hin : ∀ t ∈ Icc a b, ∀ r, Selected hm p q u t r →
      ‖X.rotation m t‖ ≤ 2*K/H → 1 ≤ X.size m t → X.rate m t < 0 →
      ENNReal.ofReal (incomingWeight (messenger hm (reorder p r) q u t) ‖X.rotation m t‖ *
        (-X.rate m t)) ≤ g t)
    (hout : ∀ t ∈ Icc a b, ∀ r, Selected hm p q u t r →
      ‖X.rotation m t‖ ≤ 2*K/H → X.clearance₃ m t ≤ 2*Q →
      ∀ i, 0 < X.edgeRate m i t → ENNReal.ofReal (X.edgeRate m i t / Q) ≤ g t) :
    ENNReal.ofReal (1/(1+2*K)^3) ≤ ∫⁻ t in Icc a b, g t := by
  subst m X
  let m := labelMasses M hm p
  let X := labeled q u p
  have he (t : ℝ) : ∃ r, Selected hm p q u t r := choose_closest hm p q u t
  choose r hr using he
  let P (t : ℝ) := messenger hm (reorder p (r t)) q u t
  have hq := (h.isolated c hc).positive
  have hqc : 2*Q ≤ X.clearance₃ m c := by linarith [hi.2]
  refine slow_visit (p := P) (P := X.rotation m) (S := X.size m) (d := X.rate m)
    (Q := X.clearance₃ m) hc hH hK hq (fun t ht => (h.torque ht hc).trans hL)
    (hsmall _ (hr c)) (fun t ht => hl t ht _ (hr t)) h.size_deriv h.rate_cont
    h.entry hi.1 hqc (fun t ht => hin t ht _ (hr t)) ?_
  intro _
  obtain ⟨i,hi'⟩ := X.edge_at m a
  have hd (t) (ht : t ∈ Icc a b) := (h.newton t ht).edge_deriv
    (hq.trans_le (h.isolated t ht).gap) i
  exact ⟨X.edgeSize m i,X.edgeRate m i,hi',fun t _ => X.edge_lower m i t,
    fun t ht => (hd t ht).1,fun t ht => (hd t ht).2.continuousWithinAt,
    fun t ht hs' hq' => hout t ht _ (hr t) hs' hq' i⟩

end Passage

end

/-!
## Common quantitative hypotheses for all visit charges
-/

section

open Real

variable {ι : Type*} [Fintype ι] {M : ι → ℝ} {hm : ∀ i, 0 < M i}
    {p : Fin 5 ≃ ι} {q u : ℝ → Config ι} {a b c t T Q v U E : ℝ}

variable {C K H L : ℝ} {g : ℝ → ENNReal}

/-- A spin tolerance L for the inner slab, a high speed threshold H
and a fixed impact threshold K. U and C multiply the stopping speed. -/
structure VisitConstants (hm : ∀ i, 0 < M i) (E v U Q C K H L : ℝ) : Prop where
  speed : 0 < v
  base : 0 < U
  upper : 0 < C
  high : 4 ≤ H
  impact : 4 ≤ K
  outer : 2*(1/v^2) ≤ Q
  isolated : ∀ p, 4*(labelMasses M hm p).extent ≤ Q
  relative : ∀ p, 2*(labelMasses M hm p).triple.μ*U ≤ C
  energy : ∀ p, 128*momentumLimit hm p E ≤ K
  impulse : ∀ p, let m := labelMasses M hm p
    128*π*(8*m.triple.μ*m.total) ≤ m.triple.μ⁻¹*K
  path : ∀ p, let m := labelMasses M hm p
    2*(U*v)*(4*m.extent/(m.triple.μ⁻¹*(H/2))) ≤ 3*Q
  error : ∀ p, let m := labelMasses M hm p
    let e := E*(88*m.outer.total/Q^3)
    e*(C*v) ≤ 1 ∧ e ≤ K/H ∧ e ≤ L/2

def Slabs (X : System) (m : Masses) (Q K H L t : ℝ) (cost : ENNReal) :=
  X.Isolated m Q t → X.Closest m t →
  ((‖X.rotation m t‖ ≤ L → 1 ≤ X.size m t → X.rate m t < 0 →
    H/4 ≤ ‖X.momentum m t‖ ∨ ‖X.rotation m t‖ ≤ 2*K/H → inward X m t ≤ cost) ∧
   (‖X.rotation m t‖ ≤ 2*K/H → X.clearance₃ m t ≤ 2*Q →
    ∀ i, 0 < X.edgeRate m i t → ENNReal.ofReal (X.edgeRate m i t / Q) ≤ cost))

def Important (hm : ∀ i, 0 < M i) (p : Fin 5 ≃ ι) (q u : ℝ → Config ι) (Q K H L t : ℝ) :=
  let X := labeled q u p
  let m := labelMasses M hm p
  HitsInterior X m Q t ∧ ‖X.rotation m t‖ ≤ L/2 ∧ Narrow hm p q u t K H

omit [Fintype ι] in
lemma re_edge_rate (hm : ∀ i, 0 < M i) (p : Fin 5 ≃ ι) (r : Fin 3 ≃ Fin 3)
    (q u : ℝ → Config ι) (i : Fin 3) (t : ℝ) :
    (labeled q u (reorder p r)).edgeRate (labelMasses M hm (reorder p r)) i t =
      (labeled q u p).edgeRate (labelMasses M hm p) i t := by
  simp only [System.edgeRate,System.edgeSize,System.edge,System.out,re_left,re_right,re_center]

namespace Passage

lemma spin_ceiling (h : Passage hm p q u a b Q v U E)
    (hc : c ∈ Icc a b) (hi : Important hm p q u Q K H L c)
    (hw : VisitConstants hm E v U Q C K H L) (hb : b-a ≤ E)
    (ht : t ∈ Icc a b) :
    ‖(labeled q u p).rotation (labelMasses M hm p) t‖ ≤ L := by
  let m := labelMasses M hm p
  have hp := m.outer.total_pos
  have hq := (h.isolated c hc).positive
  have he := (h.torque ht hc).trans (mul_le_mul_of_nonneg_right hb (by positivity))
  have hl := he.trans (hw.error p).2.2
  exact (norm_le_norm_sub_add _ ((labeled q u p).rotation m c)).trans
    ((add_le_add hl hi.2.1).trans_eq (add_halves L))

lemma elapsed (h : Passage hm p q u a b Q v U E) (hc : c ∈ Icc a b) (hb : b-a ≤ E) :
    (b-a)*(88*(labelMasses M hm p).outer.total/Q^3) ≤
      E*(88*(labelMasses M hm p).outer.total/Q^3) := by
  have hq := (h.isolated c hc).positive
  have hp := (labelMasses M hm p).outer.total_pos
  exact mul_le_mul_of_nonneg_right hb (by positivity)

end Passage

end

/-!
## Work and triple-stop tests on the same visit

At a triple stop the angular momentum is so small that a fast passage
cannot contain any of its test states. Thus a density supported on these
states can be handled by the same visit summation as the work.
-/

section

open Real
variable {ι : Type*} [Fintype ι] {M : ι → ℝ} {hm : ∀ i, 0 < M i}
    {p : Fin 5 ≃ ι} {q u : ℝ → Config ι} {a b c t T Q v U E : ℝ}

variable {C K H L : ℝ} {f g : ℝ → ENNReal}

def AdmissibleWork (hm : ∀ i, 0 < M i) (p : Fin 5 ≃ ι) (q u : ℝ → Config ι)
    (C K v t : ℝ) (cost : ENNReal) :=
  let X := labeled q u p
  let m := labelMasses M hm p
  C*v*‖X.rotation m t‖ ≤ K/4 ∨
    (X.Closest m t ∧ cost ≤ ENNReal.ofReal (workTerm hm (p 0) (p 1) (p 2) v (q t) (u t)))

def MeetsSlabs (hm : ∀ i, 0 < M i) (p : Fin 5 ≃ ι) (q u : ℝ → Config ι)
    (Q K H L t : ℝ) (cost : ENNReal) :=
  ∀ r, Slabs (labeled q u (reorder p r)) (labelMasses M hm (reorder p r)) Q K H L t cost

def Rapid (hm : ∀ i, 0 < M i) (p : Fin 5 ≃ ι) (q u : ℝ → Config ι)
    (K H t : ℝ) (r : Fin 3 ≃ Fin 3) :=
  Selected hm p q u t r ∧ H ≤ 1+‖messenger hm (reorder p r) q u t‖ ∧
    K < (1+‖messenger hm (reorder p r) q u t‖)*‖(labeled q u p).rotation (labelMasses M hm p) t‖

namespace Passage

lemma large_spin (h : Passage hm p q u a b Q v U E)
    (hw : VisitConstants hm E v U Q C K H L) (hb : b-a ≤ E)
    {t₀ : ℝ} (ht : t₀ ∈ Icc a b)
    (hc : (labeled q u p).Closest (labelMasses M hm p) t₀)
    (hH : H ≤ 1+‖messenger hm p q u t₀‖)
    (hK : K < (1+‖messenger hm p q u t₀‖) * ‖(labeled q u p).rotation (labelMasses M hm p) t₀‖)
    (s : ℝ) (hs : s ∈ Icc a b) :
    K/4 < C*v*‖(labeled q u p).rotation (labelMasses M hm p) s‖ := by
  let m := labelMasses M hm p
  let X := labeled q u p
  have hc' := mul_pos hw.upper hw.speed
  have hh : ‖messenger hm p q u t₀‖ ≤ C*v := by
    refine ((h.speed t₀ ht hc).messenger).trans ?_
    linarith only [mul_le_mul_of_nonneg_right (hw.relative p) hw.speed.le]
  have hu : 1+‖messenger hm p q u t₀‖ ≤ 2*(C*v) := by linarith [hw.high]
  have hf := hK.trans_le (mul_le_mul_of_nonneg_right hu (norm_nonneg _))
  have he := (h.torque ht hs).trans (h.elapsed ht hb)
  have he' := (mul_le_mul_of_nonneg_right he hc'.le).trans (hw.error p).1
  have hn := mul_le_mul_of_nonneg_left (norm_sub_norm_le (X.rotation m t₀)
    (X.rotation m s)) hc'.le
  linarith only [hf,he',hn,hw.impact]

theorem rapid_visit (h : Passage hm p q u a b Q v U E)
    (hall : ∀ r, Passage hm (reorder p r) q u a b Q v U E)
    (hw : VisitConstants hm E v U Q C K H L) (hb : b-a ≤ E)
    (hc : c ∈ Icc a b) (hi : Important hm p q u Q K H L c)
    (hf : ∀ t ∈ Icc a b, f t ≠ 0 → AdmissibleWork hm p q u C K v t (f t))
    (hg : ∀ t ∈ Icc a b, MeetsSlabs hm p q u Q K H L t (g t))
    {t₀ : ℝ} (ht : t₀ ∈ Icc a b) (r : Fin 3 ≃ Fin 3)
    (hr : Rapid hm p q u K H t₀ r) :
    (∫⁻ t in Icc a b, f t) ≤ ENNReal.ofReal (512000*π*C^6) * ∫⁻ t in Icc a b, g t := by
  obtain ⟨⟨hc₀,_,hcan⟩,hH,hK⟩ := hr
  let j := reorder p r
  let m := labelMasses M hm j
  let X := labeled q u j
  have hK' : K < (1+‖messenger hm j q u t₀‖) * ‖X.rotation m t₀‖ := by
    unfold X m j
    rwa [re_rotation]
  have he := (hall r).large_spin hw hb ht hc₀ hH hK'
  have hu : HitsInterior X m Q c := by
    unfold HitsInterior X m j
    rw [re_size,re_gap]
    exact hi.1
  refine (hall r).fast hw.speed hw.base hw.upper hw.high hw.impact hc ht m rfl X rfl
    (hw.relative j) (hw.energy j) (hw.impulse j)
    ((mul_le_mul_of_nonneg_right ((hall r).elapsed hc hb)
      (mul_pos hw.upper hw.speed).le).trans (hw.error j).1) (hw.path j) hc₀ hH hK' hu ?_ ?_
  · intro s hs hs'
    by_cases hz : f s = 0
    · exact hz.le.trans bot_le
    have hn := he s hs
    rw [re_rotation] at hn
    obtain ⟨hcl,hb'⟩ := (hf s hs hz).resolve_left hn.not_ge
    have hjs := strict_chart hm p r q u s hcan hcl hs'
    rwa [hjs]
  · intro s hs hcl hbig hsize hrate
    have hs' := h.spin_ceiling hc hi hw hb hs
    refine (hg s hs r ((hall r).isolated s hs) hcl.closest).1 ?_ hsize hrate (Or.inl hbig)
    rwa [re_rotation]

end Passage

end

/-!
## The fast and slow alternatives on the same pair of incoming slabs
-/

section

open Real
variable {ι : Type*} [Fintype ι] {M : ι → ℝ} {hm : ∀ i, 0 < M i}
    {p : Fin 5 ≃ ι} {q u : ℝ → Config ι} {a b c t T Q v U E : ℝ}

variable {C K H L : ℝ} {f g : ℝ → ENNReal}

theorem Passage.charge (hall : ∀ r, Passage hm (reorder p r) q u a b Q v U E)
    (hw : VisitConstants hm E v U Q C K H L) (hb : b-a ≤ E)
    (hc : c ∈ Icc a b) (hi : Important hm p q u Q K H L c)
    (hf : ∀ t ∈ Icc a b, f t ≠ 0 → AdmissibleWork hm p q u C K v t (f t))
    (hg : ∀ t ∈ Icc a b, MeetsSlabs hm p q u Q K H L t (g t)) :
    ENNReal.ofReal (1/(1+2*K)^3) ≤ (∫⁻ t in Icc a b, g t) ∨
    (∫⁻ t in Icc a b, f t) ≤ ENNReal.ofReal (512000*π*C^6) * ∫⁻ t in Icc a b, g t := by
  have h := hall (Equiv.refl _)
  rw [same_order] at h
  by_cases he : ∃ t ∈ Icc a b, ∃ r, Rapid hm p q u K H t r
  · obtain ⟨s,hs,r,hr⟩ := he
    exact Or.inr (h.rapid_visit hall hw hb hc hi hf hg hs r hr)
  left
  let X := labeled q u p
  let m := labelMasses M hm p
  refine h.slow (by linarith [hw.high]) (by linarith [hw.impact]) hc m rfl X rfl
    ((h.elapsed hc hb).trans (hw.error p).2.1) hi.1 hi.2.2 ?_ ?_ ?_
  · intro s hs r hr hu
    exact le_of_not_gt (fun hn => he ⟨s,hs,r,hr,hu,hn⟩)
  · intro s hs r hr hrot hsize hrate
    have hh := (hg s hs r ((hall r).isolated s hs) hr.1).1
    unfold inward at hh
    rw [re_size,re_rate hm p r q u s h.regular hs,re_rotation] at hh
    exact hh (h.spin_ceiling hc hi hw hb hs) hsize hrate (Or.inr hrot)
  · intro s hs r hr hrot hgap i hrate
    have hh := (hg s hs r ((hall r).isolated s hs) hr.1).2
    simp only [re_rotation,re_gap,re_edge_rate] at hh
    exact hh hrot hgap i hrate

theorem Stopped.sum_charges [DecidableEq ι] {A B : ℝ} (h : Stopped hm A B v T q u)
    (hp : Parameters hm A B U) (hz : Box M E (q 0,u 0)) (hT : T ≤ E)
    (hw : VisitConstants hm E v U Q C K H L)
    (h₀ : (labeled q u p).clearance₃ (labelMasses M hm p) 0 < Q)
    {s : Set ℝ} (hs : ∀ t ∈ s, t ∈ Icc 0 T ∧ Important hm p q u Q K H L t)
    (hf : ∀ t ∈ Icc 0 T, f t ≠ 0 → AdmissibleWork hm p q u C K v t (f t))
    (hg : ∀ t ∈ Icc 0 T, MeetsSlabs hm p q u Q K H L t (g t)) :
    ENNReal.ofReal (1/(1+2*K)^3) ≤ (∫⁻ t in Icc 0 T, g t) ∨
    (∫⁻ t in s, f t) ≤ ENNReal.ofReal (512000*π*C^6) * ∫⁻ t in Icc 0 T, g t := by
  let X := labeled q u p
  let m := labelMasses M hm p
  have hn t ht := h.regular.newton hm p (t := t) ht
  have hQ : 0 < Q := lt_of_lt_of_le (by have := hw.speed; positivity) hw.outer
  have hS : ContinuousOn (X.size m) (Icc 0 T) := fun t ht =>
    ((hn t ht).size_deriv (h.regular.binary_ne p ht)).continuousAt.continuousWithinAt
  have hD : ContinuousOn (X.clearance₃ m) (Icc 0 T) := fun t ht =>
    (hn t ht).clearance_cont.continuousWithinAt
  apply sum_incoming hS hD h₀ _ f g
  · rintro a b hab hi he ⟨c,hc,hc'⟩
    have hsub : Icc a b ⊆ Icc 0 T := fun _ hh => (hi hh).1
    have ha := (hsub (left_mem_Icc.mpr hab.le)).1
    have hb := (hsub (right_mem_Icc.mpr hab.le)).2
    exact Passage.charge (h.passage hp hw.speed hz hw.isolated hw.outer hi he) hw
      (by linarith) (Ioc_subset_Icc_self hc') (hs c hc).2
      (fun t ht => hf t (hsub ht)) (fun t ht => hg t (hsub ht))
  · intro t ht
    obtain ⟨ht',⟨hs',hq'⟩,_⟩ := hs t ht
    exact ⟨ht',hs'.trans_lt (by norm_num),lt_trans (by linarith) hq'⟩

end

/-!
## Splitting the work at the instantaneous phase cost

Charge the part already dominated by the phase cost directly. The
complement can have arbitrary measurability because we only need
an upper bound for the integral of a nonnegative indicator.
-/

section

open Real
variable {ι : Type*} [Fintype ι] {M : ι → ℝ} {hm : ∀ i, 0 < M i}
    {p : Fin 5 ≃ ι} {q u : ℝ → Config ι} {a b c t T Q v U E : ℝ}

variable {C K H L : ℝ} {f g : ℝ → ENNReal}

lemma charge_remainder {s : Set ℝ} (hs : MeasurableSet s) (hg : AEMeasurable g (volume.restrict s))
    {D : ENNReal}
    (h : let R := {t ∈ s | g t < f t}
         (∫⁻ t in R, R.indicator f t) ≤ D) :
    (∫⁻ t in s, f t) ≤ (∫⁻ t in s, g t) + D := by
  let R := {t ∈ s | g t < f t}
  have he : (∫⁻ t, R.indicator f t) ≤ D := by
    have hu := lintegral_indicator_le (μ := volume) (R.indicator f) R
    rw [indicator_indicator,inter_self] at hu
    exact hu.trans h
  refine le_trans (b := ∫⁻ t in s, g t + R.indicator f t)
    (setLIntegral_mono' hs ?_) ?_
  · intro t ht
    rcases lt_or_ge (g t) (f t) with h'|h'
    · rw [indicator_of_mem (show t ∈ R from ⟨ht,h'⟩)]
      exact le_add_self
    · exact h'.trans le_self_add
  · rw [lintegral_add_left' hg]
    exact add_le_add le_rfl ((setLIntegral_le_lintegral _ _).trans he)

def Covered (hm : ∀ i, 0 < M i) (p : Fin 5 ≃ ι) (q u : ℝ → Config ι) (Q C K H L v t : ℝ)
    (price cost : ENNReal) :=
  price ≤ cost ∨
    (Important hm p q u Q K H L t ∧ AdmissibleWork hm p q u C K v t price)

theorem Stopped.compare_cost [DecidableEq ι] {A B : ℝ} (h : Stopped hm A B v T q u)
    (hp : Parameters hm A B U) (hz : Box M E (q 0,u 0)) (hT : T ≤ E)
    (hw : VisitConstants hm E v U Q C K H L)
    (h₀ : (labeled q u p).clearance₃ (labelMasses M hm p) 0 < Q)
    (hg : ∀ t ∈ Icc 0 T, MeetsSlabs hm p q u Q K H L t (g t))
    (hm' : AEMeasurable g (volume.restrict (Icc 0 T)))
    (ha : a ∈ Icc 0 T)
    (hf : ∀ t ∈ Icc a T, Covered hm p q u Q C K H L v t (f t) (g t)) :
    ENNReal.ofReal (1/(1+2*K)^3) ≤ (∫⁻ t in Icc 0 T, g t) ∨
    (∫⁻ t in Icc a T, f t) ≤ (1+ENNReal.ofReal (512000*π*C^6)) * ∫⁻ t in Icc 0 T, g t := by
  classical
  let R := {t ∈ Icc a T | g t < f t}
  have hsub : Icc a T ⊆ Icc 0 T := Icc_subset_Icc_left ha.1
  have he (t : ℝ) (ht : t ∈ R) := (hf t ht.1).resolve_left ht.2.not_ge
  have hi : ∀ t ∈ R, t ∈ Icc 0 T ∧ Important hm p q u Q K H L t :=
    fun t ht => ⟨hsub ht.1,(he t ht).1⟩
  have hh : ∀ t ∈ Icc 0 T, R.indicator f t ≠ 0 →
      AdmissibleWork hm p q u C K v t (R.indicator f t) := by
    intro t _ hn
    have ht : t ∈ R := by by_contra hu; simp [hu] at hn
    rw [indicator_of_mem ht]
    exact (he t ht).2
  rcases h.sum_charges hp hz hT hw h₀ hi hh hg with h'|h'
  · exact Or.inl h'
  right
  rw [add_mul,one_mul]
  exact (charge_remainder measurableSet_Icc (hm'.mono_measure
    (Measure.restrict_mono hsub le_rfl)) h').trans
    (add_le_add (lintegral_mono_set hsub) le_rfl)

end

/-!
## Pointwise coverage implies a uniform lower bound for occupation
-/

section

open Real
variable {ι : Type*} [Fintype ι] {M : ι → ℝ} {hm : ∀ i, 0 < M i}
    {p : Fin 5 ≃ ι} {q u : ℝ → Config ι} {a b c t T Q v U E : ℝ}

variable {C K H L : ℝ} {f g : ℝ → ENNReal}

variable [DecidableEq ι] {A B : ℝ}

def workMax (hm : ∀ i, 0 < M i) :=
  1 + ∑ i, ∑ j, ENNReal.ofReal (workFactor hm i j)

def multiplier (hm : ∀ i, 0 < M i) (K C : ℝ) :=
  ENNReal.ofReal (1+2*K)^3 + workMax hm*(1+ENNReal.ofReal (512000*π*C^6))

lemma multiplier_finite (hm : ∀ i, 0 < M i) (K C : ℝ) : multiplier hm K C ≠ ⊤ := by
  have hw : workMax hm ≠ ⊤ := by
    unfold workMax
    exact ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top,ENNReal.sum_ne_top.mpr fun _ _ =>
      ENNReal.sum_ne_top.mpr fun _ _ => ENNReal.ofReal_ne_top⟩
  unfold multiplier
  exact ENNReal.add_ne_top.mpr ⟨by finiteness,ENNReal.mul_ne_top hw (by finiteness)⟩

lemma workFactor_le (hm : ∀ i, 0 < M i) (i j : ι) :
    ENNReal.ofReal (workFactor hm i j) ≤ workMax hm := by
  apply le_trans _ le_add_self
  exact (Finset.single_le_sum (f := fun b => ENNReal.ofReal (workFactor hm i b))
    (fun _ _ => bot_le) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun a => ∑ b, ENNReal.ofReal (workFactor hm a b))
        (fun _ _ => bot_le) (Finset.mem_univ i))

lemma multiply_cost {w P G : ENNReal} (hK : 4 ≤ K) (hw : w ≤ workMax hm) (hp : 1 ≤ w*P)
    (h : ENNReal.ofReal (1/(1+2*K)^3) ≤ G ∨
      P ≤ (1+ENNReal.ofReal (512000*π*C^6))*G) :
    1 ≤ multiplier hm K C * G := by
  rw [multiplier,add_mul]
  rcases h with hl|hu
  · have hh : 0 < 1+2*K := by linarith
    have he : ENNReal.ofReal (1+2*K)^3 * ENNReal.ofReal (1/(1+2*K)^3) = 1 := by
      rw [← ENNReal.ofReal_pow hh.le,← ENNReal.ofReal_mul (by positivity),
        mul_one_div_cancel (by positivity),ENNReal.ofReal_one]
    exact (he.symm.le.trans (mul_le_mul_right hl _)).trans le_self_add
  · rw [mul_assoc]
    exact (hp.trans (mul_le_mul' hw hu)).trans le_add_self

structure Covers (hm : ∀ i, 0 < M i) (p : Fin 5 ≃ ι) (q u : ℝ → Config ι)
    (A Q C K H L v U t : ℝ) (cost : ENNReal) : Prop where
  slabs : Slabs (labeled q u p) (labelMasses M hm p) Q K H L t cost
  hard : binding hm (q t) (u t) (p 0) (p 1) ≤ -(v^2/2) →
    Covered hm p q u Q C K H L v t
      (ENNReal.ofReal (workTerm hm (p 0) (p 1) (p 2) v (q t) (u t))) cost
  triple : diameter (q t) (p 0) (p 1) (p 2) ≤ enlarged A v →
    Covered hm p q u Q C K H L v t (ENNReal.ofReal (1/duration U v)) cost

omit [DecidableEq ι] in
lemma start_clearance (hm : ∀ i, 0 < M i) (p : Fin 5 ≃ ι) (hz : Box M E (q 0,u 0))
    (hQ : 2*E < Q) : (labeled q u p).clearance₃ (labelMasses M hm p) 0 < Q := by
  have he : ‖q 0‖ ≤ E := (norm_prod_le_iff.mp hz.size).1
  exact (min_le_left _ _).trans_lt ((positions_separation he (p 3) (p 4)).trans_lt hQ)

omit [Fintype ι] [DecidableEq ι] in
lemma interval_charge (hu : 0 < U) (hv : 0 < v) (T : ℝ) :
    1 ≤ 1 * ∫⁻ _t in Icc (T-duration U v) T, ENNReal.ofReal (1/duration U v) := by
  have hd : 0 < duration U v := by unfold duration; positivity
  rw [one_mul,setLIntegral_const,Real.volume_Icc,sub_sub_cancel,
    ← ENNReal.ofReal_mul (by positivity),one_div,inv_mul_cancel₀ hd.ne',ENNReal.ofReal_one]

theorem Payment.charge (e : Fin 5 ≃ ι) (h : Payment hm A U v T q u)
    (hs : Stopped hm A B v T q u) (hp : Parameters hm A B U)
    (hz : Box M E (q 0,u 0)) (hT : T ≤ E) (hw : VisitConstants hm E v U Q C K H L)
    (hQ : 2*E < Q) (hg : AEMeasurable g (volume.restrict (Icc 0 T)))
    (hc : ∀ p t, t ∈ Icc 0 T → Covers hm p q u A Q C K H L v U t (g t)) :
    1 ≤ multiplier hm K C * ∫⁻ t in Icc 0 T, g t := by
  obtain ⟨i,j,k,hij,hik,hjk,he⟩ := h
  obtain ⟨p,rfl,rfl,rfl⟩ := order_triple e hij hik hjk
  have hh t (ht : t ∈ Icc 0 T) : MeetsSlabs hm p q u Q K H L t (g t) :=
    fun r => (hc (reorder p r) t ht).slabs
  have h₀ := start_clearance hm p hz hQ
  rcases he with ⟨a,ha,ht,hu⟩|⟨ha,ht⟩
  · apply multiply_cost hw.impact (workFactor_le hm _ _) hu
    exact hs.compare_cost hp hz hT hw h₀ hh hg ha fun t h' =>
      (hc p t (Icc_subset_Icc_left ha.1 h')).hard (ht t h')
  · have hh' : T-duration U v ∈ Icc 0 T :=
      ⟨sub_nonneg.mpr ha,sub_le_self _ (hp.duration_pos hw.speed).le⟩
    apply multiply_cost hw.impact (show 1 ≤ workMax hm from le_self_add)
      (interval_charge hw.base hw.speed T)
    exact hs.compare_cost hp hz hT hw h₀ hh hg hh' fun t h' =>
      (hc p t (Icc_subset_Icc_left hh'.1 h')).triple (ht t h')

end

/-!
## Reduction to instantaneous phase tests

Only the volume decay and the pointwise coverage of the phase tests
remain as inputs. In particular there is no hypothesis on any integrated
cost along trajectories, on the number of visits, or on their endpoints.
-/

section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {M : ι → ℝ} {hm : ∀ i, 0 < M i}
    {A B U : ℝ}

def Pointwise (hm : ∀ i, 0 < M i) (A B U E C K v Q H L : ℝ)
    (G : FullPhase ι → ENNReal) :=
  VisitConstants hm E v U Q C K H L ∧ 2*E < Q ∧
  ∀ (T : ℝ) (q u : ℝ → Config ι), T ∈ Icc 0 E → Box M E (q 0,u 0) →
    Stopped hm A B v T q u →
    ∀ p t, t ∈ Icc 0 T → Covers hm p q u A Q C K H L v U t (G (q t,u t))

theorem global_of_pointwise (e : Fin 5 ≃ ι) (hp : Parameters hm A B U)
    (h : ∀ E : ℝ, 1 ≤ E → ∃ (C K : ℝ) (w : ℕ → ℝ) (G : ℕ → FullPhase ι → ENNReal),
      (∀ n, 0 < w n) ∧ Tendsto w atTop atTop ∧ (∀ n, Measurable (G n)) ∧
      Tendsto (fun n => ∫⁻ z, G n z) atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, ∃ Q H L, Pointwise hm A B U E C K (w n) Q H L (G n)) :
    volume (Failure M) = 0 := by
  apply global_of_costs e hp
  intro E hE
  obtain ⟨C,K,w,G,hw,hl,hg,hvol,hcost⟩ := h E hE
  let c := multiplier hm K C
  have hc : c ≠ ⊤ := multiplier_finite hm K C
  refine ⟨w,fun n z => c * G n z,hw,hl,fun n => measurable_const.mul (hg n),?_,?_⟩
  · simp only [lintegral_const_mul' _ _ hc]
    simpa using ENNReal.Tendsto.const_mul hvol (Or.inr hc)
  · filter_upwards [hcost] with n hn
    obtain ⟨Q,H,L,hv,hQ,ht⟩ := hn
    intro T q u hT hz hs hu
    have hh : ContinuousOn (fun t => (q t,u t)) (Icc 0 T) :=
      fun t h' => ((hs.regular.position t h').prodMk (hs.regular.velocity t h')).continuousAt.continuousWithinAt
    rw [lintegral_const_mul' _ _ hc]
    exact hu.charge e hs hp hz hT.2 hv hQ ((hg n).comp_aemeasurable
      (hh.aemeasurable measurableSet_Icc)) (ht T q u hT hz hs)

end

end TruthMines.FiveBody
