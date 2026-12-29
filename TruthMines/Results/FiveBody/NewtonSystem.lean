module

public import TruthMines.Results.FiveBody.Occupation
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.ODE.ExistUnique

/-!
# Newtonian System, Conservation, and Local Lifetime

Five-body system setup, force bounds, Newton field, occupation theorem, labels/orders, conservation laws, virial/spin/torque, vanishing sets, continuation, and lifetime.
-/

@[expose] public section

noncomputable section

namespace TruthMines.FiveBody

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology

/-!
## Five-body system with a designated binary, messenger and two outer labels

These designations specify an order of the labels. The equations
include all ten pair interactions without a distance truncation.
-/

section

structure Masses where
  pair : PairMass
  third : ℝ
  positive : 0 < third
  outer : PairMass

namespace Masses

def triple (m : Masses) : PairMass := ⟨m.pair.total,m.third,m.pair.total_pos,m.positive⟩
def total (m : Masses) := m.pair.total + m.third + m.outer.total
def external (m : Masses) : Fin 3 → ℝ := ![m.third,m.outer.a,m.outer.b]
def internal (m : Masses) : Fin 3 → ℝ := ![m.pair.a,m.pair.b,m.third]

variable (m : Masses)
lemma total_pos : 0 < m.total := add_pos (add_pos m.pair.total_pos m.positive) m.outer.total_pos
lemma external_pos (i : Fin 3) : 0 < m.external i := by
  fin_cases i
  · exact m.positive
  · exact m.outer.ha
  · exact m.outer.hb

lemma internal_pos (i : Fin 3) : 0 < m.internal i := by
  fin_cases i
  · exact m.pair.ha
  · exact m.pair.hb
  · exact m.positive

lemma external_sum : ∑ i, m.external i ≤ m.total := by
  simp [external, Fin.sum_univ_succ,total,PairMass.total]
  linarith [m.pair.ha,m.pair.hb]

lemma internal_sum : ∑ i, m.internal i ≤ m.total := by
  simp [internal, Fin.sum_univ_succ,total,PairMass.total]
  linarith [m.outer.ha,m.outer.hb]

end Masses

structure System where
  first : Motion
  second : Motion
  third : Motion
  left : Motion
  right : Motion

namespace System

variable (X : System) (m : Masses)

def external (t : ℝ) : Fin 3 → Space := ![X.third.q t,X.left.q t,X.right.q t]
def internal (t : ℝ) : Fin 3 → Space := ![X.first.q t,X.second.q t,X.third.q t]
def binary := Motion.bary m.pair X.first X.second
def cluster := Motion.bary m.triple (X.binary m) X.third

def x := X.second - X.first
def y := X.third - X.binary m
def out := X.right - X.left

def energy (t : ℝ) := m.pair.energy (X.x.q t) (X.x.u t)
def momentum (t : ℝ) := m.triple.μ • (X.y m).u t

def thirdForce (t : ℝ) :=
  m.pair.a • grav (X.first.q t - X.third.q t) +
  m.pair.b • grav (X.second.q t - X.third.q t) +
  m.outer.a • grav (X.left.q t - X.third.q t) +
  m.outer.b • grav (X.right.q t - X.third.q t)

/-- Newton's equations in position and velocity variables, with G = 1. -/
structure Newton (t : ℝ) : Prop where
  q₁ : X.first.Moves t
  q₂ : X.second.Moves t
  q₃ : X.third.Moves t
  q₄ : X.left.Moves t
  q₅ : X.right.Moves t
  u₁ : X.first.Accel t (m.pair.b • grav (X.second.q t - X.first.q t) +
    field m.external (X.external t) (X.first.q t))
  u₂ : X.second.Accel t (m.pair.a • grav (X.first.q t - X.second.q t) +
    field m.external (X.external t) (X.second.q t))
  u₃ : X.third.Accel t (X.thirdForce m t)
  u₄ : X.left.Accel t (m.outer.b • grav (X.right.q t - X.left.q t) +
    field m.internal (X.internal t) (X.left.q t))
  u₅ : X.right.Accel t (m.outer.a • grav (X.left.q t - X.right.q t) +
    field m.internal (X.internal t) (X.right.q t))

variable {X m} {t : ℝ}

lemma Newton.binary (h : X.Newton m t) : (X.binary m).Moves t :=
  h.q₁.bary m.pair h.q₂

lemma Newton.binary_accel (h : X.Newton m t) :
    (X.binary m).Accel t (m.pair.center (field m.external (X.external t) (X.first.q t))
      (field m.external (X.external t) (X.second.q t))) := by
  rw [← PairMass.center_acceleration]
  exact h.u₁.bary m.pair h.u₂

lemma Newton.relative (h : X.Newton m t) : (X.y m).Moves t := h.q₃.sub h.binary
lemma Newton.inner (h : X.Newton m t) : X.x.Moves t := h.q₂.sub h.q₁
lemma Newton.exterior (h : X.Newton m t) : X.out.Moves t := h.q₅.sub h.q₄

def offsets (X : System) (m : Masses) (t : ℝ) (i : Fin 3) :=
  X.external t i - (X.binary m).q t

lemma Newton.inner_accel (h : X.Newton m t) :
    X.x.Accel t (m.pair.acceleration (X.x.q t)
      (m.pair.externalForce m.external (X.x.q t) (X.offsets m t))) := by
  have he := h.u₂.sub h.u₁
  rw [PairMass.relative_acceleration] at he
  exact he

lemma Newton.outer_accel (h : X.Newton m t) :
    X.out.Accel t ((-m.outer.total) • grav (X.out.q t) +
      (field m.internal (X.internal t) (X.right.q t) -
        field m.internal (X.internal t) (X.left.q t))) := by
  have he := h.u₅.sub h.u₄
  rw [PairMass.relative_acceleration,PairMass.acceleration,← PairMass.field_difference,
    ← neg_smul] at he
  exact he

end System

end

/-!
## Force bounds for separated groups
-/

section

lemma grav_le {d : ℝ} (hd : 0 < d) {x : Space} (h : d ≤ ‖x‖) :
    ‖grav x‖ ≤ 1/d^2 := by rw [grav_norm]; gcongr

lemma source_bound {d m : ℝ} {x : Space} (hm : 0 ≤ m) (hd : 0 < d) (h : d ≤ ‖x‖) :
    ‖m • grav x‖ ≤ m/d^2 := by
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hm,← mul_one_div]
  exact mul_le_mul_of_nonneg_left (grav_le hd h) hm

lemma field_bound {ι : Type*} [Fintype ι] {d M : ℝ} {w : ι → ℝ} {Q : ι → Space} {P : Space}
    (hw : ∀ i, 0 < w i) (hM : ∑ i, w i ≤ M) (hd : 0 < d)
    (h : ∀ i, d ≤ ‖Q i - P‖) : ‖field w Q P‖ ≤ M/d^2 := by
  calc
    _ ≤ ∑ i, ‖w i • grav (Q i - P)‖ := norm_sum_le _ _
    _ ≤ ∑ i, w i/d^2 := Finset.sum_le_sum fun i _ => source_bound (hw i).le hd (h i)
    _ ≤ _ := by rw [← Finset.sum_div]; gcongr

lemma PairMass.center_norm (m : PairMass) {x y : Space} {R : ℝ} (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) :
    ‖m.center x y‖ ≤ R := by
  rw [← mul_le_mul_iff_right₀ m.total_pos,← abs_of_pos m.total_pos,
    ← Real.norm_eq_abs,← norm_smul,m.momentum]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos m.ha,abs_of_pos m.hb,
    Real.norm_eq_abs,abs_of_pos m.total_pos,total,add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left hx m.ha.le) (mul_le_mul_of_nonneg_left hy m.hb.le)

/-- Distance from a far source to each component, given the center distance. -/
lemma PairMass.source_gap (m : PairMass) {q₁ q₂ P : Space} {d : ℝ}
    (hr : ‖q₂ - q₁‖ ≤ d/2) (hd : d ≤ ‖P - m.center q₁ q₂‖) :
    d/2 ≤ ‖P-q₁‖ ∧ d/2 ≤ ‖P-q₂‖ := by
  have he (z : Space) (hz : ‖z‖ ≤ ‖q₂-q₁‖) :
      d/2 ≤ ‖P - m.center q₁ q₂ + z‖ := by
    have := norm_sub_norm_le (P - m.center q₁ q₂) (P - m.center q₁ q₂ + z)
    rw [sub_add_cancel_left,norm_neg] at this
    linarith
  exact ⟨by simpa only [m.particle_one] using he _ (m.left_norm _),
    by simpa only [m.particle_two] using he _ (m.right_norm _)⟩

namespace System

variable {X : System} {m : Masses} {t d : ℝ}

lemma Newton.bound_binary (h : X.Newton m t) (hd : 0 < d)
    (hr : ‖X.x.q t‖ ≤ d/2) (hgap : ∀ i, d ≤ ‖X.offsets m t i‖) :
    ∃ a, (X.binary m).Accel t a ∧ ‖a‖ ≤ 4*m.total/d^2 := by
  have he (i : Fin 3) := m.pair.source_gap (q₁ := X.first.q t) (q₂ := X.second.q t)
    (P := X.external t i) hr (hgap i)
  refine ⟨_,h.binary_accel,?_⟩
  rw [show 4*m.total/d^2 = m.total/(d/2)^2 by ring]
  exact m.pair.center_norm
    (field_bound m.external_pos m.external_sum (half_pos hd) fun i => (he i).1)
    (field_bound m.external_pos m.external_sum (half_pos hd) fun i => (he i).2)

lemma third_bound (hd : 0 < d) (hr : ‖X.x.q t‖ ≤ d/2)
    (hy : d ≤ ‖(X.y m).q t‖)
    (hl : d ≤ ‖X.left.q t - X.third.q t‖) (hz : d ≤ ‖X.right.q t - X.third.q t‖) :
    ‖X.thirdForce m t‖ ≤ 4*m.total/d^2 := by
  obtain ⟨h₁,h₂⟩ := m.pair.source_gap (q₁ := X.first.q t) (q₂ := X.second.q t)
    (P := X.third.q t) hr hy
  rw [norm_sub_rev] at h₁ h₂
  unfold thirdForce
  have h₃ := source_bound m.outer.ha.le (half_pos hd) ((half_le_self hd.le).trans hl)
  have h₄ := source_bound m.outer.hb.le (half_pos hd) ((half_le_self hd.le).trans hz)
  have h₅ := source_bound m.pair.ha.le (half_pos hd) h₁
  have h₆ := source_bound m.pair.hb.le (half_pos hd) h₂
  have hb := norm_add_le_of_le (norm_add_le_of_le (norm_add_le_of_le h₅ h₆) h₃) h₄
  refine hb.trans ?_
  rw [← add_div,← add_div,← add_div,show 4*m.total/d^2 = m.total/(d/2)^2 by ring]
  exact div_le_div_of_nonneg_right (by
    unfold Masses.total PairMass.total; linarith [m.positive]) (by positivity)

end System

end

/-!
## Newtonian force on configuration space

The zero term at equal labels is part of the ordered-pair sum. The
force is measurable everywhere, with uniform local bounds on separated
configurations.
-/

section

abbrev Config (ι : Type*) := ι → Space

variable {ι : Type*} [Fintype ι]

def force (m : ι → ℝ) (q : Config ι) : Config ι := fun i => field m q (q i)

def Separated (d : ℝ) (q : Config ι) := ∀ i j, i ≠ j → d ≤ ‖q j-q i‖

lemma measurable_grav : Measurable grav := by
  unfold grav
  fun_prop

lemma measurable_force (m : ι → ℝ) : Measurable (force m) := by
  apply Measurable.of_eval
  intro i
  apply Finset.measurable_fun_sum
  intro j _
  have he : Measurable (fun c : Config ι => c j - c i) := by fun_prop
  exact (measurable_const (a := m j)).smul (measurable_grav.comp he)

variable {m : ι → ℝ} {d : ℝ} {q w : Config ι}

lemma force_bound (hm : ∀ i, 0 < m i) (hd : 0 < d) (hs : Separated d q) :
    ‖force m q‖ ≤ (∑ i, m i)/d^2 := by
  have hh : 0 ≤ ∑ i, m i := Finset.sum_nonneg fun i _ => (hm i).le
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  unfold force field
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_div]
  refine Finset.sum_le_sum fun j _ => ?_
  by_cases he : i = j
  · subst j
    simp only [sub_self,grav,smul_zero,norm_zero]
    exact div_nonneg (hm i).le (sq_nonneg _)
  · exact source_bound (hm j).le hd (hs i j he)

lemma separation_change (q w : Config ι) (i j : ι) :
    ‖(w j-w i)-(q j-q i)‖ ≤ 2*‖w-q‖ := by
  rw [show (w j-w i)-(q j-q i) = (w-q) j - (w-q) i by simp only [Pi.sub_apply]; abel,
    two_mul]
  exact norm_sub_le_of_le (norm_le_pi_norm _ _) (norm_le_pi_norm _ _)

lemma force_variation (hm : ∀ i, 0 < m i) (hd : 0 < d) (hs : Separated d q)
    (hw : ‖w-q‖ ≤ d/4) : ‖force m w - force m q‖ ≤
      ((∑ i, m i)*(44/d^3))*‖w-q‖ := by
  have hh : 0 ≤ ∑ i, m i := Finset.sum_nonneg fun i _ => (hm i).le
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  simp only [Pi.sub_apply,force,field,← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  rw [mul_assoc,Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos (hm j)]
  apply mul_le_mul_of_nonneg_left _ (hm j).le
  by_cases he : i = j
  · subst j
    simp only [sub_self,norm_zero]
    positivity
  have h₁ := hs i j he
  have h₂ := separation_change q w i j
  have h₃ := grav_variation (norm_pos_iff.mp (hd.trans_le h₁))
    (show ‖(w j-w i)-(q j-q i)‖ ≤ ‖q j-q i‖/2 by linarith)
  rw [add_sub_cancel] at h₃
  refine h₃.trans ?_
  rw [show 44/d^3*‖w-q‖ = 22*(2*‖w-q‖)/d^3 by ring]
  gcongr

end

/-!
## Position-velocity occupation for the Newtonian N-body problem

Collision-free compact segments automatically supply the local constants
needed for convergence of the measure-preserving approximation. No
uniform lower bound across different initial points is needed.
-/

section

variable {ι : Type*} [Fintype ι]

abbrev FullPhase (ι : Type*) := Config ι × Config ι

structure Regular (m : ι → ℝ) (q u : ℝ → Config ι) (I : Set ℝ) : Prop where
  position : ∀ t ∈ I, HasDerivAt q (u t) t
  velocity : ∀ t ∈ I, HasDerivAt u (force m (q t)) t
  free : ∀ t ∈ I, Function.Injective (q t)

variable {m : ι → ℝ} {q u : ℝ → Config ι} {T : ℝ}

lemma Regular.mono {s t : Set ℝ} (h : Regular m q u t) (hst : s ⊆ t) :
    Regular m q u s :=
  ⟨fun _ ht => h.position _ (hst ht), fun _ ht => h.velocity _ (hst ht),
    fun _ ht => h.free _ (hst ht)⟩

lemma Regular.uniform_gap (hT : 0 ≤ T) (h : Regular m q u (Icc 0 T)) :
    ∃ d > 0, ∀ t ∈ Icc 0 T, Separated d (q t) := by
  have hc : ContinuousOn q (Icc 0 T) :=
    fun t ht => (h.position t ht).continuousAt.continuousWithinAt
  have he : ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ i j, i ≠ j →
      ∀ t ∈ Icc 0 T, d ≤ ‖q t j - q t i‖ := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ h' => (h' hij).elim
    have hu : ContinuousOn (fun t => ‖q t j - q t i‖) (Icc 0 T) :=
      (((continuous_apply j).comp_continuousOn hc).sub
        ((continuous_apply i).comp_continuousOn hc)).norm
    obtain ⟨t,ht,hm⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hT) hu
    have hh := norm_pos_iff.mpr (sub_ne_zero.mpr ((h.free t ht).ne (Ne.symm hij)))
    filter_upwards [(eventually_lt_nhds hh).filter_mono
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))] with d hd
    exact fun _ s hs => hd.le.trans ((isMinOn_iff.mp hm) s hs)
  obtain ⟨d,h₀,hd⟩ := (eventually_mem_nhdsWithin.and he).exists
  exact ⟨d,h₀,fun t ht i j hij => hd i j hij t ht⟩

lemma Regular.segment (hm : ∀ i, 0 < m i) (hT : 0 ≤ T) (h : Regular m q u (Icc 0 T)) :
    ∃ A r, Splitting.Segment (force m) q u T A r := by
  obtain ⟨d,hd,hs⟩ := h.uniform_gap hT
  have hc : ContinuousOn u (Icc 0 T) :=
    fun t ht => (h.velocity t ht).continuousAt.continuousWithinAt
  obtain ⟨V,hV⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  let M := ∑ i, m i
  let A := max (max 1 V) (max (M/d^2) (M*(44/d^3)))
  refine ⟨A,d/4,?_,by positivity,h.position,h.velocity,?_,?_,?_⟩
  · exact (le_max_left _ _).trans (le_max_left _ _)
  · exact fun t ht => (hV t ht).trans ((le_max_right _ _).trans (le_max_left _ _))
  · exact fun t ht => (force_bound hm hd (hs t ht)).trans
      ((le_max_left _ _).trans (le_max_right _ _))
  · intro t ht y hy
    exact (force_variation hm hd (hs t ht) hy).trans (mul_le_mul_of_nonneg_right
      ((le_max_right _ _).trans (le_max_right _ _)) (norm_nonneg _))

set_option synthInstance.maxSize 512 in
/-- The expected occupation bound on the full phase space. It applies
also when s is defined by existence of a suitable stopping segment. -/
theorem newton_occupation (hm : ∀ i, 0 < m i) {G : FullPhase ι → ENNReal}
    (hG : Measurable G) {c : ENNReal} {s : Set (FullPhase ι)}
    (hs : ∀ z ∈ s, ∃ (τ : ℝ) (x v : ℝ → Config ι), τ ∈ Icc 0 T ∧ (x 0,v 0) = z ∧
      Regular m x v (Icc 0 τ) ∧ c ≤ ∫⁻ t in Icc 0 τ, G (x t,v t)) :
    c * volume s ≤ (∫⁻ y, G y) * ENNReal.ofReal T := by
  apply Splitting.occupation (measurable_force m) hG
  intro z hz
  obtain ⟨τ,x,v,ht,he,hr,hc⟩ := hs z hz
  obtain ⟨A,r,h⟩ := hr.segment hm ht.1
  exact ⟨τ,A,r,x,v,ht.2,he,h,hc⟩

end

/-!
## Relabeling an arbitrary regular trajectory

Any ordering of the five labels chooses the two members of a binary,
a messenger, and the two outer singles. The acceleration formulas in
that order follow from the same full configuration-space force.
-/

section

variable {ι : Type*} [Fintype ι] {m : ι → ℝ} (hm : ∀ i, 0 < m i) (e : Fin 5 ≃ ι)

def labelMasses (w : ι → ℝ) (hw : ∀ i, 0 < w i) (r : Fin 5 ≃ ι) : Masses :=
  ⟨⟨w (r 0),w (r 1),hw _,hw _⟩,w (r 2),hw _,⟨w (r 3),w (r 4),hw _,hw _⟩⟩

def particle (q u : ℝ → Config ι) (i : ι) : Motion :=
  ⟨fun t => q t i,fun t => u t i⟩

def labeled (q u : ℝ → Config ι) (r : Fin 5 ≃ ι) : System :=
  ⟨particle q u (r 0),particle q u (r 1),particle q u (r 2),
    particle q u (r 3),particle q u (r 4)⟩

variable {q u : ℝ → Config ι} {I : Set ℝ} {t : ℝ}

lemma Regular.moves (h : Regular m q u I) (ht : t ∈ I) (i : ι) :
    (particle q u i).Moves t := hasDerivAt_pi.mp (h.position t ht) i

lemma grav_zero : grav 0 = 0 := by simp [grav]

include hm in
theorem Regular.newton (h : Regular m q u I) (ht : t ∈ I) :
    (labeled q u e).Newton (labelMasses m hm e) t := by
  refine ⟨h.moves ht _,h.moves ht _,h.moves ht _,h.moves ht _,h.moves ht _,?_,?_,?_,?_,?_⟩
  all_goals
    simp only [labeled,labelMasses,Masses.external,Masses.internal,System.thirdForce,
      System.external,System.internal,field,Fin.sum_univ_succ,Matrix.cons_val_zero,
      Matrix.cons_val_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
    apply HasDerivAt.congr_deriv (hasDerivAt_pi.mp (h.velocity t ht) _)
    unfold force field
    rw [← e.sum_comp]
    simp [Fin.sum_univ_succ,particle,grav_zero]
  all_goals abel

lemma Regular.binary_ne (h : Regular m q u I) (ht : t ∈ I) :
    (labeled q u e).x.q t ≠ 0 :=
  sub_ne_zero.mpr ((h.free t ht).ne (e.injective.ne (by decide : (1:Fin 5) ≠ 0)))

end

/-!
## Ordering labels around specified particles and disjoint pairs
-/

section

variable {ι : Type*} {i j k l : ι}

lemma order_pair (e : Fin 5 ≃ ι) (hij : i ≠ j) :
    ∃ p : Fin 5 ≃ ι, p 0 = i ∧ p 1 = j := by
  classical
  let f := e.trans (Equiv.swap (e 0) i)
  have he : f 0 = i := Equiv.swap_apply_left _ _
  refine ⟨f.trans (Equiv.swap (f 1) j),?_,Equiv.swap_apply_left _ _⟩
  rw [Equiv.trans_apply,Equiv.swap_apply_of_ne_of_ne (f.injective.ne (by decide)) (he ▸ hij)]
  exact he

lemma order_triple (e : Fin 5 ≃ ι) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ∃ p : Fin 5 ≃ ι, p 0 = i ∧ p 1 = j ∧ p 2 = k := by
  classical
  obtain ⟨f,rfl,rfl⟩ := order_pair e hij
  refine ⟨f.trans (Equiv.swap (f 2) k),?_,?_,Equiv.swap_apply_left _ _⟩
  · exact Equiv.swap_apply_of_ne_of_ne (f.injective.ne (by decide)) hik
  · exact Equiv.swap_apply_of_ne_of_ne (f.injective.ne (by decide)) hjk

lemma order_disjoint (e : Fin 5 ≃ ι) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hil : i ≠ l) (hjl : j ≠ l) (hkl : k ≠ l) :
    ∃ p : Fin 5 ≃ ι, p 0 = i ∧ p 1 = j ∧ p 3 = k ∧ p 4 = l := by
  classical
  obtain ⟨f,rfl,rfl,rfl⟩ := order_triple e hij hik hjk
  let g := f.trans (Equiv.swap (f 3) l)
  have h₀ : g 0 = f 0 := Equiv.swap_apply_of_ne_of_ne (f.injective.ne (by decide)) hil
  have h₁ : g 1 = f 1 := Equiv.swap_apply_of_ne_of_ne (f.injective.ne (by decide)) hjl
  have h₂ : g 2 = f 2 := Equiv.swap_apply_of_ne_of_ne (f.injective.ne (by decide)) hkl
  have h₃ : g 3 = l := Equiv.swap_apply_left _ _
  let a : Fin 5 ≃ Fin 5 := (Equiv.swap 3 2).trans (Equiv.swap 4 3)
  exact ⟨a.trans g,h₀,h₁,h₂,h₃⟩

end

/-!
## Internal force, torque, work and virial identities

Use ordered sums with a factor one half for potential energy.
The self terms vanish, including in the virial formula.
-/

section

variable {ι : Type*} [Fintype ι]

def moment (m : ι → ℝ) (q : Config ι) := ∑ i, m i • q i
def totalSpin (m : ι → ℝ) (q u : Config ι) := ∑ i, m i • spin (q i) (u i)
def kinetic (m : ι → ℝ) (u : Config ι) := ∑ i, (m i/2)*‖u i‖^2
def potential (m : ι → ℝ) (q : Config ι) :=
  (∑ i, ∑ j, m i * m j * newton (q j-q i))/2
def totalEnergy (m : ι → ℝ) (q u : Config ι) := kinetic m u + potential m q
def inertia (m : ι → ℝ) (q : Config ι) := ∑ i, m i * ‖q i‖^2
def mixed (m : ι → ℝ) (q u : Config ι) := ∑ i, m i * ⟪q i,u i⟫

lemma spin_sum (x : Space) (v : ι → Space) :
    spin x (∑ i, v i) = ∑ i, spin x (v i) :=
  map_sum (spinMap x) _ _

private lemma antisymmetric (f : ι → ι → Space) (h : ∀ i j, f i j + f j i = 0) :
    ∑ i, ∑ j, f i j = 0 := by
  have he : (∑ i, ∑ j, f i j) + ∑ j, ∑ i, f j i = 0 := by
    conv_lhs => rhs; rw [Finset.sum_comm]
    simp only [← Finset.sum_add_distrib,h,Finset.sum_const_zero]
  rwa [← two_smul ℝ,smul_eq_zero_iff_right (by norm_num : (2:ℝ) ≠ 0)] at he

lemma internal_force (m : ι → ℝ) (q : Config ι) : moment m (force m q) = 0 := by
  simp only [moment,force,field,Finset.smul_sum]
  apply antisymmetric
  intro i j
  rw [← neg_sub (q j) (q i),grav_neg]
  module

lemma internal_torque (m : ι → ℝ) (q : Config ι) : totalSpin m q (force m q) = 0 := by
  simp only [totalSpin,force,field,spin_sum,Finset.smul_sum]
  apply antisymmetric
  intro i j
  have he : spin (q j - q i) (grav (q j - q i)) = 0 := by
    rw [grav,spin_smul_right,spin_self,smul_zero]
  rw [spin_sub_left,sub_eq_zero] at he
  rw [← neg_sub (q j) (q i),grav_neg,spin_smul_right,spin_smul_right,← neg_one_smul ℝ (grav _),spin_smul_right,he]
  module

lemma internal_work (m : ι → ℝ) (q u : Config ι) :
    (∑ i, ∑ j, m i * m j * ⟪grav (q j-q i),u j-u i⟫)/2 =
      -mixed m (force m q) u := by
  simp only [mixed,force,field,sum_inner,real_inner_smul_left,Finset.mul_sum]
  let f (i j : ι) := m i * (m j * ⟪grav (q j-q i),u i⟫)
  have he : ∀ i j, m i * m j * ⟪grav (q j-q i),u j-u i⟫ = -(f j i + f i j) := by
    intro i j
    unfold f
    rw [← neg_sub (q j) (q i),grav_neg,inner_neg_left,inner_sub_right]
    ring
  simp only [he,Finset.sum_neg_distrib,Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j => f j i)]
  unfold f
  ring

lemma radial_virial (x : Space) : ⟪grav x,x⟫ = -newton x := by
  rw [grav,real_inner_smul_left,real_inner_self_eq_norm_sq,newton,neg_neg]
  by_cases hx : x = 0
  · simp [hx]
  · have := norm_pos_iff.mpr hx
    field_simp

lemma internal_virial (m : ι → ℝ) (q : Config ι) :
    mixed m (force m q) q = potential m q := by
  have h := internal_work m q q
  simp only [radial_virial,mul_neg,Finset.sum_neg_distrib,neg_div,neg_inj] at h
  exact h.symm

end

/-!
## Conservation along a regular solution, and the virial derivatives
-/

section

variable {ι : Type*} [Fintype ι] {m : ι → ℝ} {q u : ℝ → Config ι} {I : Set ℝ} {t : ℝ}

namespace Regular

lemma center_deriv (h : Regular m q u I) (ht : t ∈ I) :
    HasDerivAt (fun s => moment m (q s)) (moment m (u t)) t :=
  HasDerivAt.fun_sum fun i _ => (hasDerivAt_pi.mp (h.position t ht) i).const_smul (m i)

lemma momentum_deriv (h : Regular m q u I) (ht : t ∈ I) :
    HasDerivAt (fun s => moment m (u s)) 0 t := by
  rw [← internal_force m (q t)]
  exact HasDerivAt.fun_sum fun i _ => (hasDerivAt_pi.mp (h.velocity t ht) i).const_smul (m i)

lemma spin_deriv (h : Regular m q u I) (ht : t ∈ I) :
    HasDerivAt (fun s => totalSpin m (q s) (u s)) 0 t := by
  rw [← internal_torque m (q t)]
  exact HasDerivAt.fun_sum fun i _ =>
    (Motion.orbit_deriv (h.moves ht i) (hasDerivAt_pi.mp (h.velocity t ht) i)).const_smul (m i)

lemma pair_deriv (h : Regular m q u I) (ht : t ∈ I) (i j : ι) :
    HasDerivAt (fun s => TruthMines.FiveBody.newton (q s j-q s i)) ⟪grav (q t j-q t i),u t j-u t i⟫ t := by
  by_cases he : j = i
  · subst j
    simp only [sub_self,inner_zero_right]
    exact hasDerivAt_const _ _
  · exact newton_deriv ((hasDerivAt_pi.mp (h.position t ht) j).fun_sub
      (hasDerivAt_pi.mp (h.position t ht) i)) (sub_ne_zero.mpr ((h.free t ht).ne he))

lemma potential_deriv (h : Regular m q u I) (ht : t ∈ I) :
    HasDerivAt (fun s => potential m (q s)) (-mixed m (force m (q t)) (u t)) t := by
  rw [← internal_work]
  exact (HasDerivAt.fun_sum (u := Finset.univ) fun i _ => HasDerivAt.fun_sum
    (u := Finset.univ) fun j _ => (h.pair_deriv ht i j).const_mul (m i*m j)).div_const 2

lemma kinetic_deriv (h : Regular m q u I) (ht : t ∈ I) :
    HasDerivAt (fun s => kinetic m (u s)) (mixed m (force m (q t)) (u t)) t := by
  unfold kinetic mixed
  apply HasDerivAt.fun_sum
  intro i _
  convert (hasDerivAt_pi.mp (h.velocity t ht) i).norm_sq.const_mul (m i/2) using 1
  rw [real_inner_comm]
  ring

lemma energy_deriv (h : Regular m q u I) (ht : t ∈ I) :
    HasDerivAt (fun s => totalEnergy m (q s) (u s)) 0 t := by
  have he := (h.kinetic_deriv ht).add (h.potential_deriv ht)
  rw [add_neg_cancel] at he
  exact he

lemma inertia_deriv (h : Regular m q u I) (ht : t ∈ I) :
    HasDerivAt (fun s => inertia m (q s)) (2*mixed m (q t) (u t)) t := by
  unfold inertia mixed
  rw [Finset.mul_sum]
  apply HasDerivAt.fun_sum
  intro i _
  convert (hasDerivAt_pi.mp (h.position t ht) i).norm_sq.const_mul (m i) using 1
  ring

lemma mixed_deriv (h : Regular m q u I) (ht : t ∈ I) :
    HasDerivAt (fun s => mixed m (q s) (u s))
      (kinetic m (u t) + totalEnergy m (q t) (u t)) t := by
  rw [totalEnergy,← internal_virial,← add_assoc,add_comm]
  simp only [mixed,kinetic,← Finset.sum_add_distrib]
  apply HasDerivAt.fun_sum
  intro i _
  convert ((hasDerivAt_pi.mp (h.position t ht) i).inner ℝ
    (hasDerivAt_pi.mp (h.velocity t ht) i)).const_mul (m i) using 1
  rw [real_inner_self_eq_norm_sq,real_inner_comm]
  ring

end Regular

end

/-!
## Conservation and position control on regular initial segments

The full inertia satisfies I'' = 2(K+E). Using only its one-sided
curvature bound relates its terminal value to the terminal mixed moment.
-/

section

lemma stationary {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {t : ℝ} (ht : 0 ≤ t) (h : ∀ s ∈ Icc 0 t, HasDerivAt f 0 s) :
    f t = f 0 := by
  have he := change_le_const (f := f) ht (C := 0) fun s hs => ⟨_,h s hs,(norm_zero).le⟩
  rwa [mul_zero,norm_le_zero_iff,sub_eq_zero] at he

variable {ι : Type*} [Fintype ι] {m : ι → ℝ} {q u : ℝ → Config ι} {T t : ℝ}

lemma kinetic_nonneg (hm : ∀ i, 0 < m i) (v : Config ι) : 0 ≤ kinetic m v :=
  Finset.sum_nonneg fun i _ => mul_nonneg (half_pos (hm i)).le (sq_nonneg _)

namespace Regular

lemma conserve_energy (h : Regular m q u (Icc 0 T)) (ht : t ∈ Icc 0 T) :
    totalEnergy m (q t) (u t) = totalEnergy m (q 0) (u 0) :=
  stationary (f := fun s => totalEnergy m (q s) (u s)) ht.1
    fun _ hs => h.energy_deriv (Icc_subset_Icc_right ht.2 hs)

lemma conserve_spin (h : Regular m q u (Icc 0 T)) (ht : t ∈ Icc 0 T) :
    totalSpin m (q t) (u t) = totalSpin m (q 0) (u 0) :=
  stationary (f := fun s => totalSpin m (q s) (u s)) ht.1
    fun _ hs => h.spin_deriv (Icc_subset_Icc_right ht.2 hs)

lemma conserve_momentum (h : Regular m q u (Icc 0 T)) (ht : t ∈ Icc 0 T) :
    moment m (u t) = moment m (u 0) :=
  stationary (f := fun s => moment m (u s)) ht.1
    fun _ hs => h.momentum_deriv (Icc_subset_Icc_right ht.2 hs)

lemma center_position (h : Regular m q u (Icc 0 T)) (ht : t ∈ Icc 0 T) :
    moment m (q t) = t • moment m (u 0) + moment m (q 0) := by
  have he : ‖(t-0) • moment m (u 0) + moment m (q 0) - moment m (q t)‖ ≤ (t-0)*0 := by
    refine Splitting.remainder (x := fun s => moment m (q s)) (u := fun s => moment m (u s))
      ht.1 (fun _ hs => h.center_deriv (Icc_subset_Icc_right ht.2 hs)) ?_
    intro s hs
    rw [h.conserve_momentum (Icc_subset_Icc_right ht.2 hs),sub_self,norm_zero]
  rwa [sub_zero,mul_zero,norm_le_zero_iff,sub_eq_zero,eq_comm] at he

theorem virial (h : Regular m q u (Icc 0 T)) (hm : ∀ i, 0 < m i) (ht : t ∈ Icc 0 T) :
    inertia m (q t) ≤ inertia m (q 0) + 2*t*mixed m (q t) (u t) +
      2*t^2*|totalEnergy m (q 0) (u 0)| := by
  let C := |totalEnergy m (q 0) (u 0)|
  let g (s : ℝ) := 2*s*mixed m (q s) (u s) - inertia m (q s)
  have he : (t-0)*(-(2*t*C)) ≤ g t - g 0 := by
    apply increase_le_change ht.1
    intro s hs
    have hs' : s ∈ Icc 0 T := Icc_subset_Icc_right ht.2 hs
    have h₁ := (((hasDerivAt_id' s).const_mul 2).mul (h.mixed_deriv hs')).sub
      (h.inertia_deriv hs')
    refine ⟨_,h₁,?_⟩
    rw [h.conserve_energy hs']
    have hh : -C ≤ kinetic m (u s) + totalEnergy m (q 0) (u 0) :=
      (neg_abs_le _).trans (le_add_of_nonneg_left (kinetic_nonneg hm _))
    have hc : 0 ≤ C := abs_nonneg _
    nlinarith only [mul_le_mul_of_nonneg_left hh hs.1,mul_le_mul_of_nonneg_right hs.2 hc]
  unfold g C at he
  linarith only [he]

end Regular

end

/-!
## External torque about a moving center

Internal interactions cancel identically. Subtract any common exterior
acceleration before estimating the torque.
-/

section

variable {ι : Type*} [Fintype ι] {m : ι → ℝ} {q u : ℝ → Config ι} {t : ℝ}

def clusterSpin (m : ι → ℝ) (x v : Config ι) (c : Space) :=
  totalSpin m x v - spin c (moment m v)

lemma cluster_rotation (m : ι → ℝ) (x v : Config ι) (c : Space) :
    clusterSpin m x v c = ∑ i, m i • spin (x i - c) (v i) := by
  simp only [clusterSpin,totalSpin,moment,spin_sum,spin_smul_right,spin_sub_left,
    smul_sub,Finset.sum_sub_distrib]

lemma cluster_cancel {x a : Config ι} {c : Space} {M : ℝ} (hc : moment m x = M • c)
    (hM : ∑ i, m i = M) (g : Space) :
    clusterSpin m x (force m x + a) c =
      ∑ i, m i • spin (x i-c) (a i-g) := by
  have he : (∑ i, m i • spin (x i-c) g) = 0 := by
    have hu : (∑ i, m i • (x i-c)) = 0 := by
      simp only [smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul,hM]
      exact sub_eq_zero.mpr hc
    have ha := congrArg (spin g) hu
    rw [spin_sum,show spin g 0 = 0 from map_zero (spinMap g)] at ha
    simp only [spin_smul_left,spin_swap g,Finset.sum_neg_distrib,neg_eq_zero] at ha
    exact ha
  have hz : (∑ i, m i • spin (x i-c) (force m x i)) = 0 := by
    rw [← cluster_rotation,clusterSpin,internal_torque,internal_force,
      show spin c 0 = 0 from map_zero (spinMap c),sub_zero]
  simp only [cluster_rotation,Pi.add_apply,spin_add_right,spin_sub,smul_add,smul_sub,
    Finset.sum_add_distrib,Finset.sum_sub_distrib,hz,he,zero_add,sub_zero]

lemma cluster_deriv {c : ℝ → Space} {v : Space} {a : Config ι} {M : ℝ}
    (hx : ∀ i, HasDerivAt (fun s => q s i) (u t i) t)
    (hu : ∀ i, HasDerivAt (fun s => u s i) (force m (q t) i+a i) t)
    (hc : HasDerivAt c v t)
    (hq : moment m (q t) = M • c t) (hv : moment m (u t) = M • v)
    (hM : ∑ i, m i = M) (g : Space) :
    HasDerivAt (fun s => clusterSpin m (q s) (u s) (c s))
      (∑ i, m i • spin (q t i-c t) (a i-g)) t := by
  have he : HasDerivAt (fun s => totalSpin m (q s) (u s))
      (totalSpin m (q t) (force m (q t)+a)) t := by
    apply HasDerivAt.fun_sum
    intro i _
    have hi := spin_deriv (hx i) (hu i)
    rw [spin_self,add_zero] at hi
    exact hi.const_smul (m i)
  have hm : HasDerivAt (fun s => moment m (u s)) (moment m (force m (q t)+a)) t :=
    HasDerivAt.fun_sum fun i _ => (hu i).const_smul (m i)
  have hg := spin_deriv hc hm
  rw [hv,spin_smul_right,spin_self,smul_zero,add_zero] at hg
  rw [← cluster_cancel (a := a) hq hM]
  exact he.sub hg

end

/-!
## Tidal torque from all exterior sources

The bound is linear in the cluster inertia and inverse cubic in the
distance from the moving center to the exterior sources.
-/

section

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {m : ι → ℝ} {w : κ → ℝ}
    {Q : Config κ} {c x : Space} {d : ℝ}

lemma tidal_field (hw : ∀ i, 0 < w i) (hd : 0 < d) (hs : ∀ j, d ≤ ‖Q j-c‖)
    (hx : ‖x-c‖ ≤ d/2) :
    ‖field w Q x - field w Q c‖ ≤ (∑ j, w j) * (22*‖x-c‖/d^3) := by
  rw [field,field,← Finset.sum_sub_distrib,Finset.sum_mul]
  apply (norm_sum_le _ _).trans
  refine Finset.sum_le_sum fun j _ => ?_
  rw [← smul_sub,norm_smul,Real.norm_of_nonneg (hw j).le]
  have hj := hs j
  have he := grav_variation (norm_pos_iff.mp (hd.trans_le hj))
    (show ‖c-x‖ ≤ ‖Q j-c‖/2 by rw [norm_sub_rev]; linarith)
  rw [sub_add_sub_cancel,norm_sub_rev c x] at he
  exact mul_le_mul_of_nonneg_left (he.trans (by gcongr)) (hw j).le

lemma tidal_torque (hm : ∀ i, 0 < m i) (hw : ∀ i, 0 < w i)
    (hd : 0 < d) (hs : ∀ j, d ≤ ‖Q j-c‖) {q : Config ι} (hx : ∀ i, ‖q i-c‖ ≤ d/2) :
    ‖∑ i, m i • spin (q i-c) (field w Q (q i)-field w Q c)‖ ≤
      (22*(∑ j, w j)/d^3) * inertia m (fun i => q i-c) := by
  unfold inertia
  rw [Finset.mul_sum]
  apply (norm_sum_le _ _).trans
  refine Finset.sum_le_sum fun i _ => ?_
  rw [norm_smul,Real.norm_of_nonneg (hm i).le]
  refine (mul_le_mul_of_nonneg_left ((norm_spin_le _ _).trans
    (mul_le_mul_of_nonneg_left (tidal_field hw hd hs (hx i)) (norm_nonneg _))) (hm i).le).trans_eq ?_
  ring

theorem cluster_torque {q u : ℝ → Config ι} {t M : ℝ} {b : ℝ → Space} {v : Space}
    (hm : ∀ i, 0 < m i) (hw : ∀ j, 0 < w j) (hd : 0 < d)
    (hs : ∀ j, d ≤ ‖Q j-b t‖) (hx : ∀ i, ‖q t i-b t‖ ≤ d/2)
    (hp : ∀ i, HasDerivAt (fun s => q s i) (u t i) t)
    (hu : ∀ i, HasDerivAt (fun s => u s i) (force m (q t) i+field w Q (q t i)) t)
    (hc : HasDerivAt b v t) (hq : moment m (q t) = M • b t)
    (hv : moment m (u t) = M • v) (hM : ∑ i, m i = M) :
    ∃ a, HasDerivAt (fun s => clusterSpin m (q s) (u s) (b s)) a t ∧
      ‖a‖ ≤ (22*(∑ j, w j)/d^3)*inertia m (fun i => q t i-b t) :=
  ⟨_,cluster_deriv (q := q) (u := u) (a := fun i => field w Q (q t i))
    hp hu hc hq hv hM (field w Q (b t)),tidal_torque hm hw hd hs hx⟩

end

/-!
## Vanishing occupation costs for pointwise eventual tests

Different initial states may need different scale cutoffs before the
test succeeds. Only the phase functions need to be measurable.
-/

section

lemma null_by_tails {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (P : ℕ → α → Prop) {s : Set α} (hs : ∀ x ∈ s, ∀ᶠ n in atTop, P n x)
    {F : ℕ → ENNReal} (hf : Tendsto F atTop (𝓝 0))
    (h : ∀ n, μ {x | P n x} ≤ F n) : μ s = 0 := by
  let S (N : ℕ) := {x | ∀ n ≥ N, P n x}
  have he : s ⊆ ⋃ N, S N := fun x hx => mem_iUnion.mpr (eventually_atTop.1 (hs x hx))
  apply measure_mono_null he
  apply measure_iUnion_null
  intro N
  apply nonpos_iff_eq_zero.mp
  apply le_of_tendsto_of_tendsto tendsto_const_nhds hf
  filter_upwards [eventually_ge_atTop N] with n hn
  exact (measure_mono (fun x hx => hx n hn : S N ⊆ {x | P n x})).trans (h n)

variable {ι : Type*} [Fintype ι] {m : ι → ℝ} {T : ℝ} {s : Set (FullPhase ι)}

def Pays (m : ι → ℝ) (T : ℝ) (G : FullPhase ι → ENNReal) (z : FullPhase ι) : Prop :=
  ∃ (τ : ℝ) (q u : ℝ → Config ι), τ ∈ Icc 0 T ∧ (q 0,u 0) = z ∧
    Regular m q u (Icc 0 τ) ∧ 1 ≤ ∫⁻ t in Icc 0 τ, G (q t,u t)

theorem null_by_occupation (hm : ∀ i, 0 < m i) (G : ℕ → FullPhase ι → ENNReal)
    (hg : ∀ n, Measurable (G n)) {F : ℕ → ENNReal}
    (hf : Tendsto F atTop (𝓝 0)) (hb : ∀ n, (∫⁻ z, G n z) ≤ F n)
    (hs : ∀ z ∈ s, ∀ᶠ n in atTop, Pays m T (G n) z) :
    volume s = 0 := by
  have hh : Tendsto (fun n => ENNReal.ofReal T * F n) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul (a := ENNReal.ofReal T) hf
      (Or.inr ENNReal.ofReal_ne_top)
  apply null_by_tails (fun n => Pays m T (G n)) hs hh
  intro n
  have hu := newton_occupation hm (hg n) (c := 1) (T := T)
    (s := {z | Pays m T (G n) z}) (fun _ hz => hz)
  rw [one_mul,mul_comm] at hu
  exact hu.trans (mul_le_mul_right (hb n) _)

end

/-!
## Joining regular segments with the same phase point
-/

section

def splice {E : Type*} (T : ℝ) (x y : ℝ → E) (t : ℝ) := if t ≤ T then x t else y t

lemma splice_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T s : ℝ} {x y : ℝ → E} {v : E} (he : x T = y T)
    (hx : s ≤ T → HasDerivAt x v s) (hy : T ≤ s → HasDerivAt y v s) :
    HasDerivAt (splice T x y) v s := by
  rcases lt_trichotomy s T with h|rfl|h
  · apply (hx h.le).congr_of_eventuallyEq
    filter_upwards [eventually_lt_nhds h] with u hu
    exact ite_eq_left hu.le
  · have hl : HasDerivWithinAt (splice s x y) v (Iic s) s :=
      (hx le_rfl).hasDerivWithinAt.congr (fun _ ht => ite_eq_left ht) (ite_eq_left le_rfl)
    have hr : HasDerivWithinAt (splice s x y) v (Ici s) s := by
      apply (hy le_rfl).hasDerivWithinAt.congr_of_mem _ self_mem_Ici
      intro t ht
      rcases (show s ≤ t from ht).eq_or_lt with rfl|hu
      · exact (ite_eq_left le_rfl).trans he
      · exact ite_eq_right hu.not_ge
    exact (hl.union hr).hasDerivAt (by rw [Iic_union_Ici]; exact univ_mem)
  · apply (hy h.le).congr_of_eventuallyEq
    filter_upwards [eventually_gt_nhds h] with u hu
    exact ite_eq_right hu.not_ge

variable {ι : Type*} [Fintype ι] {m : ι → ℝ} {T b : ℝ} {q u x y : ℝ → Config ι}

theorem Regular.append (h : Regular m q u (Icc 0 T)) (h' : Regular m x y (Icc T b))
    (he : (q T,u T) = (x T,y T)) :
    Regular m (splice T q x) (splice T u y) (Icc 0 b) := by
  obtain ⟨hq,hu⟩ := Prod.mk.inj he
  have hr {f g : ℝ → Config ι} (hh : f T = g T) {s : ℝ} (hs : T ≤ s) :
      splice T f g s = g s := by
    rcases hs.eq_or_lt with rfl|ht
    · exact (ite_eq_left le_rfl).trans hh
    · exact ite_eq_right ht.not_ge
  constructor
  · intro s hs
    apply splice_deriv hq
    · intro ht
      rw [splice,ite_eq_left ht]
      exact h.position s ⟨hs.1,ht⟩
    · intro ht
      rw [hr hu ht]
      exact h'.position s ⟨ht,hs.2⟩
  · intro s hs
    apply splice_deriv hu
    · intro ht
      rw [splice,ite_eq_left ht]
      exact h.velocity s ⟨hs.1,ht⟩
    · intro ht
      rw [hr hq ht]
      exact h'.velocity s ⟨ht,hs.2⟩
  · intro s hs
    rcases le_total s T with ht|ht
    · rw [splice,ite_eq_left ht]
      exact h.free s ⟨hs.1,ht⟩
    · rw [hr hq ht]
      exact h'.free s ⟨ht,hs.2⟩

end

/-!
## Uniform local bounds for the first-order Newton system
-/

section

open Metric

variable {ι : Type*} [Fintype ι] {m : ι → ℝ} {d V t T : ℝ} {z : FullPhase ι}

def vectorField (m : ι → ℝ) (z : FullPhase ι) : FullPhase ι := (z.2,force m z.1)

omit [Fintype ι] in
lemma Separated.free (h : Separated d z.1) (hd : 0 < d) : Function.Injective z.1 := by
  intro i j he
  by_contra hn
  have he' := h i j hn
  rw [he,sub_self,norm_zero] at he'
  exact hd.not_ge he'

lemma Separated.ball (h : Separated d z.1) (hd : 0 < d) {x : FullPhase ι}
    (hx : x ∈ closedBall z (d/16)) : Separated (d/2) x.1 := by
  intro i j hij
  have he : ‖x.1-z.1‖ ≤ d/16 := (norm_prod_le_iff.mp (mem_closedBall_iff_norm.mp hx)).1
  have hh := norm_le_norm_sub_add (z.1 j-z.1 i) (x.1 j-x.1 i)
  rw [norm_sub_rev (z.1 j-z.1 i)] at hh
  linarith only [hd,h i j hij,he,hh,separation_change z.1 x.1 i j]

lemma vector_bound (hm : ∀ i, 0 < m i) (hd : 0 < d)
    (hs : Separated d z.1) (hv : ‖z.2‖ ≤ V) {x : FullPhase ι}
    (hx : x ∈ closedBall z (d/16)) :
    ‖vectorField m x‖ ≤ V + d/16 + (∑ i, m i)/(d/2)^2 := by
  have h₀ := (norm_nonneg _).trans hv
  have h₁ : 0 ≤ ∑ i, m i := Finset.sum_nonneg fun i _ => (hm i).le
  apply norm_prod_le_iff.mpr
  constructor
  · have he : ‖x.2-z.2‖ ≤ d/16 := (norm_prod_le_iff.mp (mem_closedBall_iff_norm.mp hx)).2
    exact (show ‖x.2‖ ≤ V+d/16 by linarith [norm_le_norm_sub_add x.2 z.2]).trans
      (le_add_of_nonneg_right (by positivity))
  · exact (force_bound hm (half_pos hd) (hs.ball hd hx)).trans
      (le_add_of_nonneg_left (by positivity))

lemma vector_variation (hm : ∀ i, 0 < m i) (hd : 0 < d)
    (hs : Separated d z.1) {x y : FullPhase ι}
    (hx : x ∈ closedBall z (d/16)) (hy : y ∈ closedBall z (d/16)) :
    dist (vectorField m x) (vectorField m y) ≤
      (1 + (∑ i, m i) * (44/(d/2)^3))*dist x y := by
  have h₁ : 0 ≤ ∑ i, m i := Finset.sum_nonneg fun i _ => (hm i).le
  have he := dist_triangle x z y
  rw [dist_comm z y] at he
  have hh : dist x y ≤ d/2/4 := by linarith [mem_closedBall.mp hx,mem_closedBall.mp hy]
  rw [dist_eq_norm] at hh
  rw [dist_eq_norm,dist_eq_norm x y]
  obtain ⟨hl,hr⟩ := norm_prod_le_iff.mp (le_refl ‖x-y‖)
  apply norm_prod_le_iff.mpr
  constructor
  · exact hr.trans (le_mul_of_one_le_left (norm_nonneg _) (le_add_of_nonneg_right (by positivity)))
  · have hu := force_variation hm (half_pos hd) (hs.ball hd hy)
      (w := x.1) (hl.trans hh)
    exact hu.trans (mul_le_mul (le_add_of_nonneg_left zero_le_one) hl
      (norm_nonneg _) (by positivity))

end

/-!
## A uniform time of existence for separated data of bounded speed
-/

section

open Metric ODE
open scoped NNReal

lemma local_solution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : E → E} {t h : ℝ} {a L K : ℝ≥0} {z : E} (hh : 0 < h)
    (hb : ∀ x ∈ closedBall z a, ‖f x‖ ≤ L)
    (hl : LipschitzOnWith K f (closedBall z a)) (hm : (L:ℝ)*(2*h) ≤ a) :
    ∃ α : ℝ → E, α t = z ∧ ∀ s ∈ Icc t (t+h), α s ∈ closedBall z a ∧
      HasDerivAt α (f (α s)) s := by
  let t₀ : Icc (t-2*h) (t+2*h) := ⟨t,by constructor <;> linarith⟩
  have hf : IsPicardLindelof (fun _ => f) t₀ z a 0 L K :=
    IsPicardLindelof.of_time_independent hb hl (by
      simp only [t₀,add_sub_cancel_left,sub_sub_cancel,max_self,NNReal.coe_zero,sub_zero]
      exact hm)
  have hz : z ∈ closedBall z ((0:ℝ≥0):ℝ) := mem_closedBall_self le_rfl
  obtain ⟨α,hα⟩ := FunSpace.exists_isFixedPt_next hf hz
  have he (r : ℝ) (hr : r ∈ Icc (t-2*h) (t+2*h)) :
      α.compProj r = picard (fun _ => f) t z α.compProj r := by
    rw [FunSpace.compProj_of_mem hr]
    exact (congrArg (fun y : FunSpace t₀ z 0 L => y ⟨r,hr⟩) hα.symm).trans
      (FunSpace.next_apply hf hz α)
  refine ⟨α.compProj,(he t t₀.property).trans picard_apply₀,?_⟩
  intro s hs
  have hn : Icc (t-2*h) (t+2*h) ∈ 𝓝 s :=
    Icc_mem_nhds (by linarith [hs.1]) (by linarith [hs.2])
  refine ⟨α.compProj_mem_closedBall hf.mul_max_le,?_⟩
  exact ((hasDerivWithinAt_picard_Icc t₀.property hf.continuousOn_uncurry
    α.continuous_compProj.continuousOn (fun _ _ => α.compProj_mem_closedBall hf.mul_max_le)
    z (mem_of_mem_nhds hn)).congr_of_mem he (mem_of_mem_nhds hn)).hasDerivAt hn

variable {ι : Type*} [Fintype ι] {m : ι → ℝ} {d V t T : ℝ} {z : FullPhase ι}

theorem uniform_time (hm : ∀ i, 0 < m i) (hd : 0 < d) (hv : 0 ≤ V) :
    ∃ h > (0:ℝ), ∀ (t : ℝ) (z : FullPhase ι), Separated d z.1 → ‖z.2‖ ≤ V →
      ∃ (q u : ℝ → Config ι), (q t,u t) = z ∧ Regular m q u (Icc t (t+h)) := by
  have hn : 0 ≤ ∑ i, m i := Finset.sum_nonneg fun i _ => (hm i).le
  let a : ℝ≥0 := ⟨d/16,by positivity⟩
  let L : ℝ≥0 := ⟨V + d/16 + (∑ i, m i)/(d/2)^2,by positivity⟩
  let K : ℝ≥0 := ⟨1 + (∑ i, m i)*(44/(d/2)^3),by positivity⟩
  have ha : 0 < (a:ℝ) := by change 0 < d/16; positivity
  have hL : 0 < (L:ℝ) := by change 0 < V + d/16 + (∑ i, m i)/(d/2)^2; positivity
  let h := (a:ℝ)/(2*L)
  have hh : 0 < h := by unfold h; positivity
  refine ⟨h,hh,fun t z hs hu => ?_⟩
  obtain ⟨α,hα,hr⟩ := local_solution (t := t) (f := vectorField m) (a := a) (L := L)
    (K := K) (z := z) hh (fun _ hx => vector_bound hm hd hs hu hx)
    (LipschitzOnWith.of_dist_le_mul fun x hx y hy => vector_variation hm hd hs hx hy)
    (by unfold h; field_simp; exact le_rfl)
  refine ⟨fun s => (α s).1,fun s => (α s).2,hα,?_,?_,?_⟩
  · intro s hs'
    exact (ContinuousLinearMap.fst ℝ (Config ι) (Config ι)).hasFDerivAt.comp_hasDerivAt s
      (hr s hs').2
  · intro s hs'
    exact (ContinuousLinearMap.snd ℝ (Config ι) (Config ι)).hasFDerivAt.comp_hasDerivAt s
      (hr s hs').2
  · intro s hs'
    exact (hs.ball hd (hr s hs').1).free (half_pos hd)

end

/-!
## Continuation through any bounded interval without close approaches
-/

section

variable {ι : Type*} [Fintype ι] {m : ι → ℝ} {d V t T : ℝ} {z : FullPhase ι}

def Reaches (m : ι → ℝ) (z : FullPhase ι) (T : ℝ) :=
  ∃ q u : ℝ → Config ι, (q 0,u 0) = z ∧ Regular m q u (Icc 0 T)

def UniformGap (m : ι → ℝ) (z : FullPhase ι) (T d : ℝ) :=
  ∀ (t : ℝ) (q u : ℝ → Config ι), t ∈ Icc 0 T → (q 0,u 0) = z →
    Regular m q u (Icc 0 t) → Separated d (q t)

lemma UniformGap.speed (h : UniformGap m z T d) (hm : ∀ i, 0 < m i) (hd : 0 < d)
    {q u : ℝ → Config ι} (ht : t ∈ Icc 0 T) (hz : (q 0,u 0) = z)
    (hr : Regular m q u (Icc 0 t)) :
    ‖u t‖ ≤ ‖z.2‖ + T*((∑ i, m i)/d^2) := by
  have he : ‖u t-u 0‖ ≤ (t-0)*((∑ i, m i)/d^2) := by
    apply change_le_const ht.1
    intro s hs
    exact ⟨_,hr.velocity s hs,force_bound hm hd
      (h s q u (Icc_subset_Icc_right ht.2 hs) hz (hr.mono (Icc_subset_Icc_right hs.2)))⟩
  have hn : 0 ≤ ∑ i, m i := Finset.sum_nonneg fun i _ => (hm i).le
  have hu := mul_le_mul_of_nonneg_right ht.2 (by positivity : 0 ≤ (∑ i, m i)/d^2)
  rw [← hz]
  exact (norm_le_norm_sub_add (u t) (u 0)).trans (by dsimp; linarith)

lemma initial_gap {q : Config ι} (h : Function.Injective q) : ∃ d > 0, Separated d q := by
  have he : ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ i j, i ≠ j → d ≤ ‖q j-q i‖ := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ h' => (h' hij).elim
    have hu := norm_pos_iff.mpr (sub_ne_zero.mpr (h.ne (Ne.symm hij)))
    filter_upwards [(eventually_lt_nhds hu).filter_mono nhdsWithin_le_nhds] with d hd
    exact fun _ => hd.le
  exact (eventually_mem_nhdsWithin.and he).exists

lemma reaches_zero (hm : ∀ i, 0 < m i) (hz : Function.Injective z.1) : Reaches m z 0 := by
  obtain ⟨r,hr,hs⟩ := initial_gap hz
  obtain ⟨h,hh,hu⟩ := uniform_time hm hr (norm_nonneg z.2)
  obtain ⟨q,u,he,hq⟩ := hu 0 z hs le_rfl
  exact ⟨q,u,he,hq.mono (Icc_subset_Icc_right (by linarith))⟩

theorem UniformGap.reaches (h : UniformGap m z T d) (hm : ∀ i, 0 < m i) (hd : 0 < d)
    (hz : Function.Injective z.1) (ht : 0 ≤ T) : Reaches m z T := by
  have hn : 0 ≤ ∑ i, m i := Finset.sum_nonneg fun i _ => (hm i).le
  let V := ‖z.2‖+T*((∑ i, m i)/d^2)
  obtain ⟨a,ha,hu⟩ := uniform_time hm hd (show 0 ≤ V by unfold V; positivity)
  have he (n : ℕ) : Reaches m z (min (n*a) T) := by
    induction n with
    | zero => simpa [min_eq_left ht] using reaches_zero hm hz
    | succ n ih =>
      let b := min (n*a) T
      have hb : b ∈ Icc 0 T := ⟨le_min (by positivity) ht,min_le_right _ _⟩
      obtain ⟨q,u,h₀,hr⟩ := ih
      obtain ⟨x,y,h₁,h₂⟩ := hu b (q b,u b) (h b q u hb h₀ hr) (h.speed hm hd hb h₀ hr)
      refine ⟨splice b q x,splice b u y,by simp [splice,hb.1,h₀],
        (hr.append h₂ h₁.symm).mono (Icc_subset_Icc_right ?_)⟩
      rw [Nat.cast_succ,add_mul,one_mul]
      unfold b
      rw [← min_add_add_right]
      exact min_le_min le_rfl (le_add_of_nonneg_right ha.le)
  obtain ⟨n,hn'⟩ := exists_nat_gt (T/a)
  simpa only [min_eq_right ((div_lt_iff₀ ha).mp hn').le] using he n

end

/-!
## Forward lifetime

Finite regular segments agree on their overlaps by convergence of the
Euler approximants. This gives one global classical solution whenever
arbitrarily long segments exist.
-/

section

variable {ι : Type*} [Fintype ι] {m : ι → ℝ} {d V t T : ℝ} {z : FullPhase ι}

def Forward (m : ι → ℝ) (z : FullPhase ι) :=
  ∃ q u : ℝ → Config ι, (q 0,u 0) = z ∧ Regular m q u (Ici 0)

def path (m : ι → ℝ) (z : FullPhase ι) (t : ℝ) : FullPhase ι :=
  limUnder atTop fun n => Splitting.approx (force m) n (z,t)

lemma Regular.on_path {q u : ℝ → Config ι} (h : Regular m q u (Icc 0 T))
    (hm : ∀ i, 0 < m i) (hz : (q 0,u 0) = z) (ht : t ∈ Icc 0 T) :
    path m z t = (q t,u t) := by
  obtain ⟨A,r,hs⟩ := h.segment hm (ht.1.trans ht.2)
  rw [← hz]
  exact (hs.converges ht).limUnder_eq

theorem forward_of_reaches (hm : ∀ i, 0 < m i) (h : ∀ T ≥ 0, Reaches m z T) :
    Forward m z := by
  obtain ⟨q,u,h₀,hr⟩ := h 1 zero_le_one
  let f := splice 0 (fun s => (q s,u s)) (path m z)
  have he (t : ℝ) (ht : t ∈ Ici (0:ℝ)) :
      ∃ (x y : ℝ → Config ι), f =ᶠ[𝓝 t] (fun s => (x s,y s)) ∧ Regular m x y {t} := by
    rcases (show 0 ≤ t from ht).eq_or_lt with h'|h'
    · subst t
      refine ⟨q,u,?_,hr.mono (singleton_subset_iff.mpr (left_mem_Icc.mpr zero_le_one))⟩
      filter_upwards [eventually_lt_nhds zero_lt_one] with s hs
      unfold f splice
      split
      · rfl
      · rename_i hn
        exact hr.on_path hm h₀ ⟨le_of_not_ge hn,hs.le⟩
    · obtain ⟨x,y,h₁,h₂⟩ := h (t+1) (by linarith)
      refine ⟨x,y,?_,h₂.mono (singleton_subset_iff.mpr ⟨h'.le,by linarith⟩)⟩
      filter_upwards [eventually_gt_nhds h',eventually_lt_nhds
        (show t < t+1 by linarith)] with s hs hs'
      rw [show f s = path m z s from ite_eq_right hs.not_ge]
      exact h₂.on_path hm h₁ ⟨hs.le,hs'.le⟩
  refine ⟨fun t => (f t).1,fun t => (f t).2,by simp [f,splice,h₀],?_,?_,?_⟩
  · intro t ht
    obtain ⟨x,y,hf,hxy⟩ := he t ht
    rw [hf.eq_of_nhds]
    exact (hxy.position t rfl).congr_of_eventuallyEq (hf.mono fun _ h' => congrArg Prod.fst h')
  · intro t ht
    obtain ⟨x,y,hf,hxy⟩ := he t ht
    rw [hf.eq_of_nhds]
    exact (hxy.velocity t rfl).congr_of_eventuallyEq (hf.mono fun _ h' => congrArg Prod.snd h')
  · intro t ht
    obtain ⟨x,y,hf,hxy⟩ := he t ht
    rw [hf.eq_of_nhds]
    exact hxy.free t rfl

def Approaches (m : ι → ℝ) (T : ℝ) (z : FullPhase ι) :=
  ∀ ε > (0:ℝ), ∃ (τ : ℝ) (q u : ℝ → Config ι), τ ∈ Icc 0 T ∧ (q 0,u 0) = z ∧
    Regular m q u (Icc 0 τ) ∧ ∃ i j, i ≠ j ∧ ‖q τ j-q τ i‖ ≤ ε

theorem approaches_of_failure (hm : ∀ i, 0 < m i) (hz : Function.Injective z.1)
    (h : ¬Forward m z) : ∃ n : ℕ, Approaches m n z := by
  have hh : ¬∀ T ≥ 0, Reaches m z T := mt (forward_of_reaches hm) h
  push Not at hh
  obtain ⟨T,ht,hn⟩ := hh
  refine ⟨⌈T⌉₊,fun ε hε => ?_⟩
  by_contra he
  apply hn
  apply UniformGap.reaches (d := ε) _ hm hε hz ht
  intro t q u htt h₀ hr i j hij
  exact le_of_not_gt (fun hu => he ⟨t,q,u,⟨htt.1,htt.2.trans (Nat.le_ceil _)⟩,h₀,hr,
    i,j,hij,hu.le⟩)

end

end TruthMines.FiveBody
