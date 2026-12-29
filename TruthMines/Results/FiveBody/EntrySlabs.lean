module

public import TruthMines.Results.FiveBody.SlabBounds

/-!
# Sample Envelopes and Entry Slab History

Effective speed and radius, samples, envelope caps, slab energy, entry direction/constants/speed/errors/exterior/target/history, and sample slabs.
-/

@[expose] public section

noncomputable section

namespace TruthMines.FiveBody

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology

/-!
## Effective speed of a triple and two exterior singles

The violent motion inside the closest binary is excluded. Multiplying
the kinetic estimate by the pair separation still controls this speed.
-/

section

namespace System

def effective (X : System) (m : Masses) (t : ℝ) :=
  max 1 (max (max ‖(X.binary m).u t‖ ‖X.third.u t‖) (max ‖X.left.u t‖ ‖X.right.u t‖))

variable {X : System} {m : Masses} {t V : ℝ}

lemma effective_one (X : System) (m : Masses) (t : ℝ) : 1 ≤ X.effective m t :=
  le_max_left _ _

lemma effective_speeds (X : System) (m : Masses) (t : ℝ) : X.Speeds m (X.effective m t) t := by
  unfold effective
  constructor <;> simp [le_max_iff]

lemma Speeds.effective_le (h : X.Speeds m V t) (hv : 1 ≤ V) : X.effective m t ≤ V :=
  max_le hv (max_le (max_le h.first h.third) (max_le h.left h.right))

lemma Speeds.mono (h : X.Speeds m V t) {W : ℝ} (hv : V ≤ W) : X.Speeds m W t :=
  ⟨h.first.trans hv,h.third.trans hv,h.left.trans hv,h.right.trans hv⟩

end System
variable {ι : Type*} [Fintype ι] {M : ι → ℝ} {hm : ∀ i, 0 < M i}
    {p : Fin 5 ≃ ι} {q u : ℝ → Config ι} {t T A B U E C F K v k : ℝ}

open PhaseChange Real

lemma kinetic_single (hm : ∀ i, 0 < M i) (z : Config ι) (i : ι) :
    M i / 2 * ‖z i‖^2 ≤ kinetic M z :=
  Finset.single_le_sum (f := fun j => M j/2 * ‖z j‖^2)
    (fun j _ => mul_nonneg (half_pos (hm j)).le (sq_nonneg _)) (Finset.mem_univ i)

lemma bounded_core {X : System} {m : Masses} {V : ℝ}
    (hv : 0 < V) (hf : 0 < F)
    (hx : ‖X.x.q t‖ * V^2 ≤ F) (hz : ‖X.x.q t‖ * ‖X.innerMomentum m t‖^2 ≤ F) :
    Core X m t (F/V^2) (F/V) := by
  have hr := (le_div_iff₀ (by positivity)).mpr hx
  refine ⟨hr,le_of_sq_le_sq ?_ (by positivity)⟩
  calc
    _ = ‖X.x.q t‖ * (‖X.x.q t‖ * ‖X.innerMomentum m t‖^2) := by ring
    _ ≤ F/V^2 * F := by gcongr
    _ = _ := by ring

def CoreCap (hm : ∀ i, 0 < M i) (p : Fin 5 ≃ ι) (E F : ℝ) :=
  let m := labelMasses M hm p
  m.extent ≤ F ∧ momentumLimit hm p E ≤ F ∧
  ∀ i, (E*m.extent + (∑ j, M j)^2/2)/(M i / 2) ≤ F

lemma core_cap_eventually (hm : ∀ i, 0 < M i) (p : Fin 5 ≃ ι) (E : ℝ) :
    ∀ᶠ F in atTop, CoreCap hm p E F :=
  (eventually_ge_atTop _).and ((eventually_ge_atTop _).and
    (eventually_all.mpr fun _ => eventually_ge_atTop _))

lemma effective_core (hb : CoreCap hm p E F)
    (hi : (labeled q u p).Isolated (labelMasses M hm p) k t)
    (hc : (labeled q u p).Closest (labelMasses M hm p) t)
    (hx : (labeled q u p).x.q t ≠ 0) (he : |totalEnergy M (q t) (u t)| ≤ E) :
    let m := labelMasses M hm p
    let X := labeled q u p
    let V := X.effective m t
    Core X m t (F/V^2) (F/V) := by
  let m := labelMasses M hm p
  let X := labeled q u p
  let R := ‖X.x.q t‖
  have hr : 0 < R := norm_pos_iff.mpr hx
  have hf := m.extent_pos.trans_le hb.1
  have hy : R ≤ m.extent := (System.extent_bound hi.size).1
  have hh := kinetic_separated hm (labeled_separation hm p hi hc) hr hy he
  refine bounded_core (zero_lt_one.trans_le (X.effective_one m t)) hf ?_
    ((labeled_momentum hm p hi hc hx he).2.trans hb.2.1)
  have hu (i : ι) : ‖u t i‖ ≤ √(F/R) := by
    apply Real.le_sqrt_of_sq_le
    rw [le_div_iff₀ hr]
    refine le_trans ?_ (hb.2.2 i)
    rw [le_div_iff₀' (half_pos (hm i)),← mul_assoc]
    exact (mul_le_mul_of_nonneg_right (kinetic_single hm _ i) hr.le).trans hh
  have hs : X.Speeds m (√(F/R)) t :=
    ⟨m.pair.center_norm (hu _) (hu _),hu _,hu _,hu _⟩
  have hw : 1 ≤ √(F/R) := Real.le_sqrt_of_sq_le (by simpa using (one_le_div hr).mpr (hy.trans hb.1))
  apply (le_div_iff₀' hr).mp
  exact (pow_le_pow_left₀ (zero_le_one.trans (X.effective_one m t))
    (hs.effective_le hw) 2).trans_eq (Real.sq_sqrt (by positivity))

end

/-!
## Virial radius bound at the effective speed

The mixed moment of the binary splits into its center term and one
bounded internal term, even if its two velocities are arbitrarily large.
-/

section

open PhaseChange

variable {ι : Type*} [Fintype ι] {M : ι → ℝ} {hm : ∀ i, 0 < M i}
    {p : Fin 5 ≃ ι} {q u : ℝ → Config ι} {t T A B U E C F K v k : ℝ}

lemma mixed_upper (hm : ∀ i, 0 < M i) (p : Fin 5 ≃ ι)
    (hs : (labeled q u p).Speeds (labelMasses M hm p) v t)
    (hz : ‖(labeled q u p).x.q t‖ * ‖(labeled q u p).innerMomentum (labelMasses M hm p) t‖ ≤ C) :
    mixed M (q t) (u t) ≤ (labelMasses M hm p).total * (‖q t‖*v) + C := by
  let m := labelMasses M hm p
  let X := labeled q u p
  let z := pack p (q t,u t)
  have he : mixed M (q t) (u t) = fiveTerms mixedTerm m z := (terms_eq hm p mixedTerm (q t,u t)).symm
  have hh (a : ℝ) (ha : 0 < a) (b : PairPhase) (hq : ‖b.1‖ ≤ ‖q t‖)
      (hu : ‖b.2‖ ≤ v) : mixedTerm a b ≤ a*(‖q t‖*v) :=
    mul_le_mul_of_nonneg_left ((real_inner_le_norm _ _).trans
      (mul_le_mul hq hu (norm_nonneg _) (norm_nonneg _))) ha.le
  have hb := hh _ m.pair.total_pos (m.pair.combine z.1.1 z.1.2)
    (m.pair.center_norm (norm_le_pi_norm _ (p 0)) (norm_le_pi_norm _ (p 1))) hs.first
  have hc := hh _ m.positive z.2.1 (norm_le_pi_norm _ (p 2)) hs.third
  have hd := hh _ m.outer.ha z.2.2.1 (norm_le_pi_norm _ (p 3)) hs.left
  have hf := hh _ m.outer.hb z.2.2.2 (norm_le_pi_norm _ (p 4)) hs.right
  have hg : relativeMixed m.pair (m.pair.relative z.1.1 z.1.2) ≤ C :=
    (real_inner_le_norm _ _).trans hz
  rw [he,fiveTerms,mixed_rule m.pair]
  change _ ≤ (m.pair.total + m.third + (m.outer.a+m.outer.b)) * _ + C
  linarith only [hb,hc,hd,hf,hg]

lemma inertia_max (hm : ∀ i, 0 < M i) (i : ι) (z : Config ι) :
    ∃ j, M j * ‖z‖^2 ≤ inertia M z := by
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ (fun j => ‖z j‖) ⟨i,Finset.mem_univ _⟩
  have he : ‖z‖ ≤ ‖z j‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun a =>
    hj a (Finset.mem_univ a)
  exact ⟨j,(mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) he 2) (hm j).le).trans
    (Finset.single_le_sum (f := fun a => M a * ‖z a‖^2)
      (fun a _ => mul_nonneg (hm a).le (sq_nonneg _)) (Finset.mem_univ j))⟩

def RadiusCap (hm : ∀ i, 0 < M i) (p : Fin 5 ≃ ι) (E C F : ℝ) :=
  2 ≤ F ∧ ∀ i,
    2*(E + 2*E*((labelMasses M hm p).total+C) + 2*E^2*E)/M i ≤ F

lemma radius_cap_eventually (hm : ∀ i, 0 < M i) (p : Fin 5 ≃ ι) (E C : ℝ) :
    ∀ᶠ F in atTop, RadiusCap hm p E C F :=
  (eventually_ge_atTop _).and (eventually_all.mpr fun _ => eventually_ge_atTop _)

lemma effective_radius (h : RadiusCap hm p E C F)
    (hz : Box M E (q 0,u 0)) (hr : Regular M q u (Icc 0 T)) (ht : t ∈ Icc 0 T) (he : T ≤ E)
    (hv : 1 ≤ v) (hs : (labeled q u p).Speeds (labelMasses M hm p) v t)
    (hx : ‖(labeled q u p).x.q t‖ * ‖(labeled q u p).innerMomentum (labelMasses M hm p) t‖ ≤ C) :
    2*‖q t‖ ≤ F*v := by
  let m := labelMasses M hm p
  let R := ‖q t‖
  have hf := h.1
  rcases le_total R 1 with hR|hR
  · exact mul_le_mul hf (hR.trans hv) (norm_nonneg _) (by linarith)
  have hc := (mul_nonneg (norm_nonneg _) (norm_nonneg _)).trans hx
  have h₀ := ht.1
  have hu := ht.2.trans he
  have hE := h₀.trans hu
  have hm' := m.total_pos
  have hv' : 0 < v := by linarith
  have hp := one_le_mul_of_one_le_of_one_le hR hv
  have hg : mixed M (q t) (u t) ≤ (m.total+C)*(R*v) := by
    rw [add_mul]
    exact (mixed_upper hm p hs hx).trans (add_le_add le_rfl (le_mul_of_one_le_right hc hp))
  obtain ⟨i,hi⟩ := inertia_max hm (p 0) (q t)
  have ha : M i*R^2 ≤ (E + 2*E*(m.total+C) + 2*E^2*E)*(R*v) := by
    apply (hi.trans (hr.virial hm ht)).trans
    rw [add_mul,add_mul, mul_assoc (2*E) (m.total+C)]
    exact add_le_add (add_le_add (hz.radius.trans (le_mul_of_one_le_right hE hp))
      (mul_le_mul_of_nonneg_left hg (by positivity) |>.trans
        (mul_le_mul_of_nonneg_right (by gcongr) (by positivity))))
      (le_trans (by gcongr; exact hz.energy) (le_mul_of_one_le_right (by positivity) hp))
  apply le_of_mul_le_mul_left _ (mul_pos (hm i) (zero_lt_one.trans_le hR))
  have hb := mul_le_mul_of_nonneg_right ((div_le_iff₀ (hm i)).mp (h.2 i))
    (zero_le_one.trans hp)
  change M i*R*(2*R) ≤ M i*R*(F*v)
  linarith only [ha,hb]

end

/-!
## Sampling a regular trajectory through its first stopping barrier
-/

section

open PhaseChange

variable {ι : Type*} [Fintype ι] {M : ι → ℝ} {hm : ∀ i, 0 < M i}
    {p : Fin 5 ≃ ι} {q u : ℝ → Config ι} {t T A B U E C F K v k : ℝ}

variable [DecidableEq ι] {N : ℝ}

structure Sample (hm : ∀ i, 0 < M i) (A B U E v : ℝ) (q u : ℝ → Config ι) (t : ℝ) : Prop where
  param : Parameters hm A B U
  initial : Box M E (q 0,u 0)
  segment : Stopped hm A B v t q u
  limit : t ≤ E
  unit : 1 ≤ v

lemma Stopped.sample (h : Stopped hm A B v T q u) (hp : Parameters hm A B U)
    (hz : Box M E (q 0,u 0)) (he : T ≤ E) (hv : 1 ≤ v) (ht : t ∈ Icc 0 T) :
    Sample hm A B U E v q u t :=
  ⟨hp,hz,⟨ht.1,h.regular.mono (Icc_subset_Icc_right ht.2),h.initial,
    fun _ hs => h.safe _ (Icc_subset_Icc_right ht.2 hs)⟩,ht.2.trans he,hv⟩

namespace Sample
variable (s : Sample hm A B U E v q u t)
include s

lemma positive : 0 < v := zero_lt_one.trans_le s.unit
lemma nonneg : 0 ≤ t := s.segment.length
lemma terminal : t ∈ Icc 0 t := ⟨s.nonneg,le_rfl⟩
lemma safe : Safe hm A v (q t) (u t) := s.segment.safe t s.terminal
lemma guard : Guard hm (1/v^2) (B*v^2) (q t) (u t) :=
  s.segment.guard s.param s.positive t s.terminal

lemma energy : |totalEnergy M (q t) (u t)| ≤ E := by
  rw [s.segment.regular.conserve_energy s.terminal]
  exact s.initial.energy

lemma binary_ne (p : Fin 5 ≃ ι) : (labeled q u p).x.q t ≠ 0 :=
  s.segment.regular.binary_ne p s.terminal

lemma invariant (h : CenterCap hm p E F) : Common hm p (q t,u t) F :=
  common h s.initial s.segment.regular s.terminal s.limit

lemma velocity : SpeedCap M (B*v^2) (U*v) := s.param.speed_cap s.positive

lemma positions : 2*‖q t‖ ≤ (2*(E+3*(1+E*U)))*v := by
  have he := s.nonneg.trans s.limit
  have hv := s.positive
  have hu := s.param.speed
  have hq : ‖q 0‖ ≤ E := (norm_prod_le_iff.mp s.initial.size).1
  have hh := s.segment.positions s.param hv s.terminal
  have hp := one_div_le_one_div_of_le zero_lt_one (one_le_pow₀ (n := 2) s.unit)
  rw [div_one] at hp
  linarith only [hh,hp,s.unit,mul_le_mul_of_nonneg_right s.limit (mul_pos hu hv).le,
    hq,le_mul_of_one_le_right he s.unit]

lemma minimum (hc : (labeled q u p).Closest (labelMasses M hm p) t) :
    1/v^2 ≤ ‖((labeled q u p).y (labelMasses M hm p)).q t‖ := by
  have hh := s.safe.closest_gap p hc
  have he : 3*(1/v^2) ≤ 2*A/v^2 := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith [s.param.size]) (sq_nonneg _)
  linarith

end Sample

lemma PhaseChange.Core.mono {X : System} {m : Masses} {R S : ℝ} (h : Core X m t R N)
    (hr : R ≤ S) (hn : N ≤ F) : Core X m t S F :=
  ⟨h.length.trans hr,h.product.trans hn⟩

end

/-!
## Fixed constants for the isolated-visit envelope
-/

section

open PhaseChange Real

variable {ι : Type*} [Fintype ι] {M : ι → ℝ} {hm : ∀ i, 0 < M i}
    {p : Fin 5 ≃ ι} {q u : ℝ → Config ι} {t T A B U E C F K v k : ℝ}

variable [DecidableEq ι] {N : ℝ}

def EnvelopeCap (hm : ∀ i, 0 < M i) (p : Fin 5 ≃ ι) (E U N F : ℝ) :=
  let m := labelMasses M hm p
  CoreCap hm p E N ∧ RadiusCap hm p E N F ∧ OuterScale m 1 F ∧ N ≤ F ∧
  U ≤ F ∧ 1+2*m.triple.μ ≤ F ∧ 2 ≤ F

omit [DecidableEq ι] in
lemma envelope_cap_eventually (hm : ∀ i, 0 < M i) (p : Fin 5 ≃ ι) (E U : ℝ) :
    ∀ᶠ F in atTop, ∃ N, EnvelopeCap hm p E U N F := by
  obtain ⟨N,hN⟩ := (core_cap_eventually hm p E).exists
  filter_upwards [radius_cap_eventually hm p E N,outer_scale_eventually (labelMasses M hm p) 1,
    eventually_ge_atTop N,eventually_ge_atTop U,eventually_ge_atTop (1+2*(labelMasses M hm p).triple.μ),
    eventually_ge_atTop (2:ℝ)] with F hr ho hn hu ht hf
  exact ⟨N,hN,hr,ho,hn,hu,ht,hf⟩

lemma System.rate_le {X : System} {m : Masses}
    (hs : 1 ≤ X.size m t) (hx : ‖X.x.q t‖ * ‖X.innerMomentum m t‖ ≤ F)
    (hy : ‖(X.y m).q t‖ ≤ F) :
    -X.rate m t ≤ F*messengerSpeed X m t := by
  have hh (x y : Space) : -⟪x,y⟫ ≤ ‖x‖*‖y‖ := (neg_le_abs _).trans (abs_real_inner_le_norm _ _)
  rw [rate,← neg_div,div_le_iff₀ (zero_lt_one.trans_le hs)]
  have he := (norm_nonneg _).trans hy
  refine le_trans ?_ (le_mul_of_one_le_right (by unfold messengerSpeed; positivity) hs)
  rw [contraction,neg_add,messengerSpeed,mul_add,mul_one]
  exact add_le_add ((hh _ _).trans hx) ((hh _ _).trans (mul_le_mul_of_nonneg_right hy (norm_nonneg _)))

lemma root_twenty {V : ℝ} (h : Large F k) (hv : 1 ≤ V) (hu : V ≤ k^2001)
    (hl : k^800 ≤ F*V) : ∃ r : ℝ, k^39 ≤ r ∧ r ≤ k^101 ∧ r^20 = V := by
  have hk := h.kpos
  have hv' := zero_lt_one.trans_le hv
  let r := V^((20:ℕ):ℝ)⁻¹
  have hr : 0 ≤ r := by unfold r; positivity
  have he : r^20 = V := Real.rpow_inv_natCast_pow hv'.le (by decide)
  refine ⟨r,?_,?_,he⟩
  · apply le_of_pow_le_pow_left₀ (by decide : (20:ℕ) ≠ 0) hr
    rw [he,← pow_mul]
    apply le_of_mul_le_mul_left _ hk
    rw [← pow_succ']
    exact (h.power (by decide)).trans (hl.trans (mul_le_mul_of_nonneg_right h.le hv'.le))
  · apply le_of_pow_le_pow_left₀ (by decide : (20:ℕ) ≠ 0) (by positivity)
    rw [he,← pow_mul]
    exact hu.trans (h.power (by decide))

end

/-!
## Realizing the slab geometry on a stopped trajectory
-/

section

open PhaseChange Real

variable {ι : Type*} [Fintype ι] {M : ι → ℝ} {hm : ∀ i, 0 < M i}
    {p : Fin 5 ≃ ι} {q u : ℝ → Config ι} {t T A B U E C F K v k : ℝ}

variable [DecidableEq ι] {N : ℝ}

lemma Sample.envelope (s : Sample hm A B U E (k^2000) q u t)
    (h : Large F k) (hb : EnvelopeCap hm p E U N F)
    (hi : (labeled q u p).Isolated (labelMasses M hm p) (k^800) t)
    (hc : (labeled q u p).Closest (labelMasses M hm p) t) :
    let m := labelMasses M hm p
    let X := labeled q u p
    let V := X.effective m t
    Envelope X m t F k V ∧ 2*‖q t‖ ≤ F*V ∧ k^800 ≤ F*V := by
  let X := labeled q u p
  let m := labelMasses M hm p
  let V := X.effective m t
  obtain ⟨hb,hr,ho,hN,hu,hμ,hF⟩ := hb
  have hn := m.extent_pos.trans_le hb.1
  have hv : 1 ≤ V := X.effective_one _ _
  have hv' : 0 < V := zero_lt_one.trans_le hv
  have hs : X.Speeds m V t := X.effective_speeds _ _
  have hx : Core X m t (N/V^2) (N/V) :=
    effective_core hb hi hc (s.binary_ne p) s.energy
  have hz := hx.product.trans (div_le_self hn.le hv)
  have he : 2*‖q t‖ ≤ F*V :=
    effective_radius hr s.initial s.segment.regular s.terminal s.limit hv hs hz
  have hd : 2*(1/(k^2000)^2) ≤ k^800 :=
    (mul_le_of_le_one_right (by norm_num) ((div_le_one
      (pow_pos s.positive 2)).mpr (one_le_pow₀ s.unit))).trans
      (hF.trans (h.at_least (by decide)))
  have ht := s.guard.visit_speeds p s.velocity hi hd hc
  have hu' : V ≤ k^2001 := by
    have hu'' := ht.mono (mul_le_mul_of_nonneg_right hu s.positive.le)
    exact (hu''.effective_le (one_le_mul_of_one_le_of_one_le h.one s.unit)).trans h.scaled
  have hu₀ (e : Arrangement) : OuterBound (outside X m e t) (F*V) (F*V) (F*V) := by
    refine wide_bound ho hv'.le (triple_position hm p le_rfl) ?_ he
    rw [one_mul]
    exact center_speed hs.outer
  have hd' := (System.extent_bound hi.size).2.trans (hb.1.trans hN)
  refine ⟨⟨h,hv,hu',s.minimum hc,hd',?_,?_,hu₀,hx.mono
    (by exact div_le_div_of_nonneg_right hN (sq_nonneg _))
    (div_le_div_of_nonneg_right hN hv'.le),fun hl => System.rate_le hl (hz.trans hN) hd'⟩,he,?_⟩
  · have hh := hs.messenger
    unfold messengerSpeed
    change 1 + ‖X.momentum m t‖ ≤ F*V
    linarith only [hh,hv,mul_le_mul_of_nonneg_right hμ hv'.le]
  · intro i
    exact (hs.outer.rate_bound (hi.positive.trans_le hi.gap) i).trans
      (mul_le_mul_of_nonneg_right hF hv'.le)
  · obtain ⟨e,he'⟩ := near_edge X m t
    exact hi.gap.trans (he'.symm.le.trans (hu₀ e).first)

end

/-!
## Negative binding of the binary at a fast unit-size entry
-/

section

open PhaseChange

def otherPotential (m : Masses) (d : ℝ) :=
  let v (a b : ℝ) := a*b/d
  let a := m.pair.a
  let b := m.pair.b
  let c := m.third
  let l := m.outer.a
  let r := m.outer.b
  v a c + v b c + v a l + v b l + v c l + v a r + v b r + v c r + v l r

lemma other_lower {a b d : ℝ} (ha : 0 < a) (hb : 0 < b) (hd : 0 < d)
    (x y : PairPhase) (h : d ≤ ‖y.1-x.1‖) : -(a*b/d) ≤ potentialTerm a b x y := by
  rw [potentialTerm,newton,mul_neg,← mul_div_assoc,mul_one,neg_le_neg_iff]
  exact div_le_div_of_nonneg_left (mul_pos ha hb).le hd h

variable {X : System} {m : Masses} {d Q : ℝ}

lemma unit_length {t : ℝ} (_hd : 0 < d) (he : (4*m.pair.μ+m.triple.μ)*(4*d)^2 ≤ 1)
    (hc : X.Closest m t) (hs : 1 ≤ X.size m t) : 4*d ≤ ‖(X.y m).q t‖ := by
  have ha := m.pair.μ_pos
  have hb := m.triple.μ_pos
  have hh := one_le_pow₀ (n := 2) hs
  rw [System.square_size,System.sizeSq] at hh
  have hu := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (closest_span hc) 2) ha.le
  apply le_of_sq_le_sq _ (norm_nonneg _)
  apply le_of_mul_le_mul_left _ (show 0 < 4*m.pair.μ+m.triple.μ by positivity)
  linarith only [hu,hh,he]

variable {ι : Type*} [Fintype ι] {M : ι → ℝ} {hm : ∀ i, 0 < M i}
    {p : Fin 5 ≃ ι} {q u : ℝ → Config ι} {t T A B U E C F K v k : ℝ}

lemma slab_potential (hd : 0 < d) (hq : d ≤ Q/2)
    (hi : (labeled q u p).Isolated (labelMasses M hm p) Q t)
    (hc : (labeled q u p).Closest (labelMasses M hm p) t)
    (hy : 4*d ≤ ‖((labeled q u p).y (labelMasses M hm p)).q t‖) :
    let m := labelMasses M hm p
    m.pair.a*m.pair.b*newton ((labeled q u p).x.q t) - otherPotential m d ≤
      potential M (q t) := by
  let m := labelMasses M hm p
  let z := pack p (q t,u t)
  let a := z.1.1
  let b := z.1.2
  let c := z.2.1
  let l := z.2.2.1
  let r := z.2.2.2
  have hh : d ≤ ‖(q t (p 4)) - (q t (p 3))‖ :=
    (hq.trans (half_le_self hi.positive.le)).trans (le_min_iff.mp hi.gap).1
  rw [← potential_eq hm p (q t,u t)]
  change potentialTerm m.pair.a m.pair.b a b - otherPotential m d ≤
    tenTerms m ((a,b),c,l,r)
  simp only [tenTerms,otherPotential]
  have hx : d ≤ ‖((labeled q u p).y (labelMasses M hm p)).q t‖/2 := by linarith
  linarith only [
    other_lower m.pair.ha m.positive hd a c (hx.trans hc.sides.1),
    other_lower m.pair.hb m.positive hd b c (hx.trans hc.sides.2),
    other_lower m.pair.ha m.outer.ha hd a l (hq.trans (hi.between 0 0)),
    other_lower m.pair.hb m.outer.ha hd b l (hq.trans (hi.between 1 0)),
    other_lower m.positive m.outer.ha hd c l (hq.trans (hi.between 2 0)),
    other_lower m.pair.ha m.outer.hb hd a r (hq.trans (hi.between 0 1)),
    other_lower m.pair.hb m.outer.hb hd b r (hq.trans (hi.between 1 1)),
    other_lower m.positive m.outer.hb hd c r (hq.trans (hi.between 2 1)),
    other_lower m.outer.ha m.outer.hb hd l r hh]

lemma entry_binding (hd : 0 < d) (hq : d ≤ Q/2)
    (hi : (labeled q u p).Isolated (labelMasses M hm p) Q t)
    (hc : (labeled q u p).Closest (labelMasses M hm p) t)
    (hy : 4*d ≤ ‖((labeled q u p).y (labelMasses M hm p)).q t‖)
    (he : |totalEnergy M (q t) (u t)| ≤ E)
    (hbig : let m := labelMasses M hm p
            2*m.triple.μ*(E+otherPotential m d+2*C) ≤ k^2)
    (hk : 0 ≤ k) (hw : k ≤ ‖(labeled q u p).momentum (labelMasses M hm p) t‖) :
    (labeled q u p).energy (labelMasses M hm p) t ≤ -(2*C) := by
  let X := labeled q u p
  let m := labelMasses M hm p
  have hh : E+otherPotential m d+2*C ≤ ‖X.momentum m t‖^2 / (2*m.triple.μ) :=
    (le_div_iff₀' (mul_pos (by norm_num) m.triple.μ_pos)).mpr
      (hbig.trans (pow_le_pow_left₀ hk hw 2))
  have hz : X.energy m t = ‖X.innerMomentum m t‖^2 / (2*m.pair.μ) +
      m.pair.a*m.pair.b*newton (X.x.q t) :=
    (m.pair.relative_energy (X.first.q t,X.first.u t) (X.second.q t,X.second.u t)).symm
  have hu := (abs_le.mp he).2
  unfold totalEnergy at hu
  change X.energy m t ≤ _
  rw [hz]
  linarith only [hh,hu,slab_potential hd hq hi hc hy,labeled_kinetic hm p q u t]

end

/-!
## An outward direction for the reversed messenger flight

Choose the negative unit momentum. Contraction of the triple determines
the sign of the longitudinal component once the spin is small enough.
-/

section

open NormedSpace PhaseChange

lemma entry_sign {x z y p : Space} {d : ℝ} (hd : 0 < d) (hp : 0 < ‖p‖)
    (hy : 4*d ≤ ‖y‖) (hx : ‖x‖*‖z‖ ≤ d*‖p‖)
    (hl : ‖spin x z+spin y p‖ ≤ d*‖p‖) (hc : ⟪x,z⟫ + ⟪y,p⟫ < 0) :
    d < ⟪-normalize p,y⟫ := by
  have hh : ‖spin y p‖ ≤ 2*(d*‖p‖) := by
    have hu := norm_sub_le (spin x z+spin y p) (spin x z)
    rw [add_sub_cancel_left] at hu
    linarith only [hu,hl,(norm_spin_le _ _).trans hx]
  have hs := pow_le_pow_left₀ (norm_nonneg _) hh 2
  rw [norm_spin_sq] at hs
  have hu := (abs_le.mp ((abs_real_inner_le_norm x z).trans hx)).1
  rw [inner_neg_left,NormedSpace.normalize,real_inner_smul_left,real_inner_comm y,inv_mul_eq_div,
    ← neg_div,lt_div_iff₀ hp]
  by_contra! hn
  have ha := sq_le_sq' (show -(d*‖p‖) ≤ ⟪y,p⟫ by linarith) (show ⟪y,p⟫ ≤ d*‖p‖ by linarith)
  have he := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hy 2) (sq_nonneg ‖p‖)
  linarith only [he,hs,ha,mul_pos (sq_pos_of_pos hd) (sq_pos_of_pos hp)]

namespace System

variable {X : System} {m : Masses} {t d : ℝ}

lemma reverse_y (X : System) (m : Masses) (t : ℝ) :
    ((X.reverse t).y m).q 0 = (X.y m).q t ∧ ((X.reverse t).y m).u 0 = -(X.y m).u t := by
  simp only [y,binary,Motion.bary,Motion.sub_q,Motion.sub_u,reverse,Motion.reverse,sub_zero,
    PairMass.center_neg,neg_sub_neg]
  simp

lemma reverse_direction (hd : 0 < d) (hp : 0 < ‖X.momentum m t‖)
    (hy : 4*d ≤ ‖(X.y m).q t‖) (hx : ‖X.x.q t‖*‖X.innerMomentum m t‖ ≤ d*‖X.momentum m t‖)
    (hl : ‖X.rotation m t‖ ≤ d*‖X.momentum m t‖) (hs : 1 ≤ X.size m t) (hc : X.rate m t < 0)
    (hu : m.triple.μ * (t * (8*m.total/d^2)) ≤ ‖X.momentum m t‖) :
    ∃ e : Space, ‖e‖ = 1 ∧ d < ⟪e,((X.reverse t).y m).q 0⟫ ∧
      t * (8*m.total/d^2) ≤ ⟪e,((X.reverse t).y m).u 0⟫ := by
  have hq : X.contraction m t < 0 :=
    by simpa using (div_lt_iff₀ (zero_lt_one.trans_le hs)).mp hc
  refine ⟨-normalize (X.momentum m t),by rw [norm_neg]; exact norm_normalize_eq_one_iff.mpr (norm_pos_iff.mp hp),?_,?_⟩
  · rw [(X.reverse_y m t).1]
    exact entry_sign hd hp hy hx hl hq
  · rw [(X.reverse_y m t).2,inner_neg_left,inner_neg_right,neg_neg]
    apply le_of_mul_le_mul_left _ m.triple.μ_pos
    rw [← real_inner_smul_right]
    change _ ≤ ⟪normalize (X.momentum m t),X.momentum m t⟫
    rw [NormedSpace.normalize,real_inner_smul_left,real_inner_self_eq_norm_sq,
      show ‖X.momentum m t‖⁻¹ * ‖X.momentum m t‖^2 = ‖X.momentum m t‖ by field_simp]
    exact hu

end System

end

/-!
## Choosing the fixed cutoffs for the backward trace

d is a lower separation and C a lower binding magnitude maintained
throughout the trace. R controls the initial exterior diameter in units
of the instantaneous speed.
-/

section

open PhaseChange Real TruthMines.FiveBody.System

variable {m : Masses} {X : System} {d r R : ℝ}
variable {ι : Type*} [Fintype ι] {M : ι → ℝ} {hm : ∀ i, 0 < M i}
    {p : Fin 5 ≃ ι} {q u : ℝ → Config ι} {t T A B U E C F K v k : ℝ}

structure EntryConstants (m : Masses) (E R d C F : ℝ) : Prop where
  positive : 0 < d
  short : d ≤ 1
  separation : (4*m.pair.μ+m.triple.μ)*(4*d)^2 ≤ 1
  binding : 0 < C
  bound : m.pair.a*m.pair.b/C ≤ d/2
  growth : E*energyRate m d < C
  radius : 0 ≤ R
  inverse : 1/d ≤ F
  kinetic : 2*m.triple.μ*(E+otherPotential m d+2*C) ≤ F
  velocity : m.triple.μ * (E * (8*m.total/d^2)) ≤ F
  spin : m.outer.μ * spinCoeff m E R 2 ((2*E)^2) ≤ F
  error : 2 * errorCoeff m E m.extent d ≤ F
  tube : ∀ b, 4 * errorCoeff m E m.extent d / |slope m b| ≤ F

lemma entry_length_exists (m : Masses) :
    ∃ d : ℝ, 0 < d ∧ d ≤ 1 ∧ (4*m.pair.μ+m.triple.μ)*(4*d)^2 ≤ 1 := by
  let a := 4*m.pair.μ+m.triple.μ
  have ha := m.pair.μ_pos
  have hb := m.triple.μ_pos
  have hp : 0 < a := by unfold a; positivity
  refine ⟨min 1 (√(1/a)/4),lt_min zero_lt_one (by positivity),min_le_left _ _,?_⟩
  have hu := min_le_right (1:ℝ) (√(1/a)/4)
  have he : 4*min 1 (√(1/a)/4) ≤ √(1/a) := by linarith
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) he 2) hp.le).trans
  rw [Real.sq_sqrt (by positivity),mul_one_div_cancel hp.ne']

lemma entry_constants_eventually (m : Masses) (E : ℝ) (hr : 0 ≤ R) :
    ∀ᶠ F in atTop, ∃ d C, EntryConstants m E R d C F := by
  obtain ⟨d,hd,hs,hsep⟩ := entry_length_exists m
  obtain ⟨C,hc,hb,hg⟩ := ((eventually_gt_atTop (0:ℝ)).and
    ((eventually_ge_atTop (m.pair.a*m.pair.b/(d/2))).and
      (eventually_gt_atTop (E*energyRate m d)))).exists
  have he : m.pair.a*m.pair.b/C ≤ d/2 := by
    rw [div_le_iff₀ hc,mul_comm (d/2)]
    exact (div_le_iff₀ (by positivity)).mp hb
  have ht : ∀ᶠ F : ℝ in atTop, ∀ b, 4 * errorCoeff m E m.extent d / |slope m b| ≤ F :=
    eventually_all.mpr fun _ => eventually_ge_atTop _
  filter_upwards [eventually_ge_atTop (1/d),
    eventually_ge_atTop (2*m.triple.μ*(E+otherPotential m d+2*C)),
    eventually_ge_atTop (m.triple.μ*(E*(8*m.total/d^2))),
    eventually_ge_atTop (m.outer.μ * spinCoeff m E R 2 ((2*E)^2)),
    eventually_ge_atTop (2 * errorCoeff m E m.extent d),ht] with F h₁ h₂ h₃ h₄ h₅ h₆
  exact ⟨d,C,hd,hs,hsep,hc,he,hg,hr,h₁,h₂,h₃,h₄,h₅,h₆⟩

end

/-!
## Verifying the longitudinal velocity and transverse spin inequalities
-/

section

open PhaseChange Real TruthMines.FiveBody.System

variable {m : Masses} {X : System} {d r R : ℝ}
variable {ι : Type*} [Fintype ι] {M : ι → ℝ} {hm : ∀ i, 0 < M i}
    {p : Fin 5 ≃ ι} {q u : ℝ → Config ι} {t T A B U E C F K v k : ℝ}

namespace EntryConstants
variable (h : EntryConstants m E R d C F) (hs : UnitSlab X m t F k r)
    (hw : k^2 < messengerSpeed X m t)

include hs hw in
lemma fast : k ≤ ‖X.momentum m t‖ := by
  have he := hs.dims.large.two
  unfold messengerSpeed at hw
  nlinarith only [he,hw]

include h hs hw in
lemma small_spin :
    ‖X.x.q t‖ * ‖X.innerMomentum m t‖ ≤ d*‖X.momentum m t‖ ∧
    ‖X.rotation m t‖ ≤ d*‖X.momentum m t‖ := by
  have ha := hs.dims
  have hk := ha.large
  have hp := hk.kpos
  have h₀ := h.positive
  have hu : 1 ≤ d*k := (div_le_iff₀' h₀).mp (h.inverse.trans hk.le)
  have he := hu.trans (mul_le_mul_of_nonneg_left (fast hs hw) h₀.le)
  have hl : F ≤ r^20 := (hk.at_least (by decide)).trans (ha.powered_low 20)
  refine ⟨hs.binary.product.trans (((div_le_one (pow_pos ha.pos _)).mpr hl).trans he),?_⟩
  rcases ha.narrow with hh|hh
  · have hb : 8*k^8 ≤ k^1500 := by
      have hh' : 8 ≤ k^3 := by
        exact (show (8:ℝ) ≤ 2^3 by norm_num).trans (pow_le_pow_left₀ (by norm_num) hk.two 3)
      exact (mul_le_mul_of_nonneg_right hh' (by positivity)).trans
        ((pow_add k 3 8).symm.le.trans (hk.power (by decide)))
    have hh' : k^8 ≤ ‖X.momentum m t‖ := by
      unfold messengerSpeed at hh
      linarith only [hb,hh,one_le_pow₀ (n := 8) hk.base]
    apply ha.wide.trans
    calc
      _ ≤ d*k * k^7 := le_mul_of_one_le_left (by positivity) hu
      _ = d*k^8 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hh' h₀.le
  · exact hh.trans (((div_le_one (pow_pos hp _)).mpr (hk.at_least (by decide))).trans he)

include h hs hw in
lemma directional (ht : t ≤ E) (hd : 4*d ≤ ‖(X.y m).q t‖)
    (hu : 1 ≤ X.size m t) (hc : X.rate m t < 0) :
    ∃ e : Space, ‖e‖ = 1 ∧ d < ⟪e,((X.reverse t).y m).q 0⟫ ∧
      t * (8*m.total/d^2) ≤ ⟪e,((X.reverse t).y m).u 0⟫ := by
  have hp := fast hs hw
  have hk := hs.dims.large
  obtain ⟨hx,hl⟩ := h.small_spin hs hw
  apply reverse_direction h.positive (hk.kpos.trans_le hp) hd hx hl hu hc
  apply le_trans _ (h.velocity.trans (hk.le.trans hp))
  have := m.total_pos
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ht (by positivity)) m.triple.μ_pos.le

end EntryConstants

end

/-!
## Comparing the backward error, opening radius and exterior spin
with the grid windows
-/

section

open PhaseChange Real TruthMines.FiveBody.System

variable {m : Masses} {X : System} {d r R : ℝ}
variable {ι : Type*} [Fintype ι] {M : ι → ℝ} {hm : ∀ i, 0 < M i}
    {p : Fin 5 ≃ ι} {q u : ℝ → Config ι} {t T A B U E C F K v k : ℝ}

namespace EntryConstants
variable (h : EntryConstants m E R d C F) (hs : UnitSlab X m t F k r)
    (ht : t ∈ Icc 0 E)
include h hs ht

omit h in
lemma error_bound : traceError m t m.extent d r (1/r) ≤ errorCoeff m E m.extent d * r^2 := by
  apply (error_scale m hs.dims.one m.extent_pos.le).trans
  have := m.total_pos
  have := ht.1
  unfold errorCoeff
  gcongr
  exact ht.2

lemma trace_short (hg : k^800 ≤ X.clearance₃ m t) :
    2*traceError m t m.extent d r (1/r) ≤ X.clearance₃ m t := by
  have ha := hs.dims
  have hk := ha.large
  have hp := hk.kpos
  apply le_trans (mul_le_mul_of_nonneg_left (error_bound (d := d) hs ht) (by norm_num))
  rw [← mul_assoc]
  exact (mul_le_mul (h.error.trans hk.le) (ha.powered_high 2) (sq_nonneg _) hp.le).trans
    ((pow_succ' k (101*2)).symm.le.trans ((hk.power (by decide)).trans hg))

lemma tube_radius {Q : ℝ} (hq : 0 < Q) (b : Bool) :
    2*traceError m t m.extent d r (1/r)*(2*r^20)/Q/|slope m b| ≤ F*r^22/Q := by
  have hr := hs.dims.pos
  calc
    _ ≤ 2*(errorCoeff m E m.extent d*r^2)*(2*r^20)/Q/|slope m b| := by
      have := error_bound (d := d) hs ht
      gcongr
    _ = (4*errorCoeff m E m.extent d/|slope m b|)*r^22/Q := by ring
    _ ≤ F*r^22/Q := by have := h.tube b; gcongr

lemma angular_limit (ha : ‖X.out.orbitSpin t‖ ≤
    spinLimit m t r (1/r) (R*r^20) (2*r^20) ((2*E)^2)) :
    Angular X m t F r := by
  have hh := spin_scale (T := t) (U := 2) m hs.dims.one ht.1
    (sq_nonneg (2*E)) (by norm_num) h.radius
  have he : spinCoeff m t R 2 ((2*E)^2) ≤ spinCoeff m E R 2 ((2*E)^2) := by
    have := m.total_pos
    have := h.radius
    have := ht.1
    have := ht.2
    have := ht.1.trans ht.2
    unfold spinCoeff speedCoeff
    gcongr
  have hu := mul_le_mul_of_nonneg_left he m.outer.μ_pos.le
  unfold Angular
  refine (mul_le_mul_of_nonneg_left (ha.trans hh) m.outer.μ_pos.le).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hu.trans h.spin) (pow_nonneg hs.dims.pos.le _)

end EntryConstants

end

/-!
## Exterior distances and speeds at the start of reversed time
-/

section

open PhaseChange Real TruthMines.FiveBody.System

variable {m : Masses} {X : System} {d r R : ℝ}
variable {ι : Type*} [Fintype ι] {M : ι → ℝ} {hm : ∀ i, 0 < M i}
    {p : Fin 5 ≃ ι} {q u : ℝ → Config ι} {t T A B U E C F K v k : ℝ}

namespace System

lemma reversed_data (X : System) (m : Masses) (Z : Motion) (t : ℝ) :
    (Z.reverse t).q 0 = Z.q t ∧ (Z.reverse t).u 0 = -Z.u t ∧
    ((X.reverse t).binary m).q 0 = (X.binary m).q t ∧
    ((X.reverse t).binary m).u 0 = -(X.binary m).u t ∧
    ((X.reverse t).cluster m).q 0 = (X.cluster m).q t := by
  simp only [cluster,binary,Motion.bary,reverse,Motion.reverse,sub_zero,
    PairMass.center_neg,and_self]

lemma reverse_out_data (X : System) (t : ℝ) :
    (X.reverse t).out.q 0 = X.out.q t ∧ ‖(X.reverse t).out.u 0‖ = ‖X.out.u t‖ := by
  simp only [out,Motion.sub_q,Motion.sub_u,reverse,Motion.reverse,sub_zero,neg_sub_neg]
  exact ⟨trivial,norm_sub_rev _ _⟩

lemma reversed_single {Z : Motion}
    (hz : Z ∈ ({(X.reverse t).left,(X.reverse t).right} : Set Motion)) :
    ∃ Y ∈ ({X.left,X.right} : Set Motion), Z = Y.reverse t := by
  rcases hz with h|h
  · exact ⟨_,Or.inl rfl,h⟩
  · exact ⟨_,Or.inr rfl,h⟩

lemma single_gap {Z : Motion} (hz : Z ∈ ({X.left,X.right} : Set Motion)) :
    X.clearance₃ m t ≤ ‖Z.q t-(X.cluster m).q t‖ := by
  rcases hz with h|h
  · change Z = X.left at h
    subst Z
    exact (min_le_right _ _).trans (min_le_left _ _)
  · change Z = X.right at h
    subst Z
    exact (min_le_right _ _).trans (min_le_right _ _)

lemma reversed_apart (hs : UnitSlab X m t F k r) (hi : X.Isolated m (k^800) t) :
    (X.reverse t).Apart m r (1/r) 0 := by
  have ha := hs.dims
  have hk := ha.large
  have he : r ≤ k^800/2 := by
    rw [le_div_iff₀' (by norm_num)]
    exact (mul_le_mul hk.two ha.upper ha.pos.le hk.kpos.le).trans
      ((pow_succ' k 101).symm.le.trans (hk.power (by decide)))
  have hb : 1/r ≤ k^800 :=
    ((div_le_one ha.pos).mpr ha.one).trans (one_le_pow₀ hk.base)
  refine ⟨by rw [(X.reverse_out_data t).1]; exact hb.trans (hi.gap.trans (min_le_left _ _)),?_⟩
  intro Z hz
  obtain ⟨Y,hy,rfl⟩ := reversed_single hz
  obtain ⟨h₁,_,_,_,h₃⟩ := X.reversed_data m Y t
  have hc : ‖(Y.reverse t-(X.reverse t).cluster m).q 0 - (Y.reverse t-(X.reverse t).binary m).q 0‖
      ≤ m.extent ∧
      ‖(Y.reverse t-(X.reverse t).cluster m).q 0 - (Y.reverse t-(X.reverse t).third).q 0‖
      ≤ m.extent :=
    (X.reverse t).exterior_center_gap m (Y.reverse t)
      (by rw [(X.reverse_y m t).1]; exact (extent_bound hi.size).2)
  have hf := hi.gap.trans (single_gap hy)
  have hg : k^800 ≤ ‖(Y.reverse t-(X.reverse t).cluster m).q 0‖ := by
    rw [Motion.sub_q,h₁,h₃]
    exact hf
  constructor
  · change r ≤ ‖(Y.reverse t-(X.reverse t).binary m).q 0‖
    linarith only [he,hi.large,m.extent_pos,hg,hc.1,norm_sub_norm_le ((Y.reverse t-(X.reverse t).cluster m).q 0)
      ((Y.reverse t-(X.reverse t).binary m).q 0)]
  · change r ≤ ‖(Y.reverse t-(X.reverse t).third).q 0‖
    linarith only [he,hi.large,m.extent_pos,hg,hc.2,norm_sub_norm_le ((Y.reverse t-(X.reverse t).cluster m).q 0)
      ((Y.reverse t-(X.reverse t).third).q 0)]

end System

end

/-!
## Translating the targeting alternative to a phase window
-/

section

open PhaseChange Real TruthMines.FiveBody.System

variable {m : Masses} {X : System} {d r R : ℝ}
variable {ι : Type*} [Fintype ι] {M : ι → ℝ} {hm : ∀ i, 0 < M i}
    {p : Fin 5 ≃ ι} {q u : ℝ → Config ι} {t T A B U E C F K v k : ℝ}

lemma entry_singles (hv : X.Speeds m (r^20) t) (Z : Motion)
    (hz : Z ∈ ({(X.reverse t).left,(X.reverse t).right} : Set Motion)) :
    X.clearance₃ m t ≤ ‖(Z-(X.reverse t).cluster m).q 0‖ ∧
    ‖(Z-(X.reverse t).binary m).u 0‖ ≤ 2*r^20 ∧
    ‖(Z-(X.reverse t).third).u 0‖ ≤ 2*r^20 := by
  obtain ⟨Y,hy,rfl⟩ := reversed_single hz
  obtain ⟨h₁,h₂,_,h₃,h₄⟩ := X.reversed_data m Y t
  have hh : ‖Y.u t‖ ≤ r^20 := by
    rcases hy with he|he
    · change Y = X.left at he
      exact he.symm ▸ hv.left
    · change Y = X.right at he
      exact he.symm ▸ hv.right
  have ht : (X.reverse t).third.u 0 = -X.third.u t := by simp [reverse,Motion.reverse]
  rw [Motion.sub_q,h₁,h₄,Motion.sub_u,h₂,h₃,Motion.sub_u,h₂,ht,neg_sub_neg,neg_sub_neg,two_mul]
  exact ⟨single_gap hy,norm_sub_le_of_le hv.first hh,norm_sub_le_of_le hv.third hh⟩

lemma make_target {Z : Motion} {b : Bool} (hz : Z ∈ ({X.left,X.right} : Set Motion))
    (hq : 0 < X.clearance₃ m t)
    (ha : aimed ((Z-X.cluster m).q t) ((Z-X.cluster m).u t) (X.momentum m t) (slope m b)
      (F*r^22/X.clearance₃ m t)) :
    Target X m t F r := by
  have hh : (Z-X.cluster m).q t ≠ 0 := norm_pos_iff.mp (hq.trans_le (single_gap hz))
  rcases hz with hz|hz
  · change Z = X.left at hz
    subst Z
    exact ⟨1,b,hh,ha⟩
  · change Z = X.right at hz
    subst Z
    exact ⟨2,b,hh,ha⟩

lemma EntryConstants.target (h : EntryConstants m E R d C F) (hs : UnitSlab X m t F k r)
    (ht : t ∈ Icc 0 E) (hq : 0 < X.clearance₃ m t)
    {Z : Motion} (hz : Z ∈ ({(X.reverse t).left,(X.reverse t).right} : Set Motion))
    (ha : (X.reverse t).targeted m Z
      (2*traceError m t m.extent d r (1/r)*(2*r^20)/X.clearance₃ m t)) :
    Target X m t F r := by
  obtain ⟨Y,hy,rfl⟩ := reversed_single hz
  obtain ⟨lam,hb,hl⟩ := (X.reverse_targeted m _ _ _).mp ha
  have hh : ∃ b, lam = slope m b := by
    rcases hb with he|he
    · exact ⟨true,he⟩
    · exact ⟨false,he⟩
  obtain ⟨b,rfl⟩ := hh
  exact make_target (r := r) (b := b) hy hq (le_trans hl (h.tube_radius hs ht hq b))

end

/-!
## Backward alternatives on the charged unit slab
-/

section

open PhaseChange Real TruthMines.FiveBody.System

variable {m : Masses} {X : System} {d r R : ℝ}
variable {ι : Type*} [Fintype ι] {M : ι → ℝ} {hm : ∀ i, 0 < M i}
    {p : Fin 5 ≃ ι} {q u : ℝ → Config ι} {t T A B U E C F K v k : ℝ}

theorem EntryConstants.history (h : EntryConstants m E R d C F) (hs : UnitSlab X m t F k r)
    (ht : t ∈ Icc 0 E) (hv : X.Speeds m (r^20) t)
    (hi : X.Isolated m (k^800) t) (hx : ∀ a ∈ Icc 0 t, X.x.q a ≠ 0)
    (hn : ∀ a ∈ Icc 0 t, X.Newton m a)
    (hy : 4*d ≤ ‖(X.y m).q t‖) (hu : 1 ≤ X.size m t) (hc : X.rate m t < 0)
    (hw : k^2 < messengerSpeed X m t) (hb : X.energy m t ≤ -(2*C))
    (hr : ‖X.out.q t‖ ≤ R*r^20) (hend : ‖X.out.orbitSpin 0‖ ≤ (2*E)^2) :
    Angular X m t F r ∨ Target X m t F r := by
  obtain ⟨e,he,h₁,h₂⟩ := h.directional hs hw ht.2 hy hu hc
  have hp := hs.dims.pos
  have hh : ∀ a ∈ Icc 0 t, (X.reverse t).x.q a ≠ 0 := by
    intro a ha
    exact hx (t-a) ⟨sub_nonneg.mpr ha.2,sub_le_self _ ha.1⟩
  have hh' : (X.reverse t).energy m 0 ≤ -(2*C) := by
    rwa [reverse_energy,sub_zero]
  have hq := hi.positive.trans_le hi.gap
  have hlim : t*energyRate m d < C :=
    (mul_le_mul_of_nonneg_right ht.2 (energyRate_nonneg m h.positive)).trans_lt h.growth
  have hR : ‖(X.reverse t).out.q 0‖ ≤ R*r^20 := by rwa [(X.reverse_out_data t).1]
  have hU : ‖(X.reverse t).out.u 0‖ ≤ 2*r^20 := by
    rw [(X.reverse_out_data t).2,two_mul]
    exact norm_sub_le_of_le hv.right hv.left
  have hY : ‖((X.reverse t).y m).q 0‖ ≤ m.extent := by
    rw [(X.reverse_y m t).1]
    exact (extent_bound hi.size).2
  have hH : ‖(X.reverse t).out.orbitSpin t‖ ≤ (2*E)^2 := by rwa [reverse_outer,sub_self]
  have hu' := incoming_history ht.1 (reverse_newton hn) hh (reversed_apart hs hi)
    h.positive (h.short.trans hs.dims.one) (by positivity) h.binding h.bound
    (h.bound.trans (by linarith [h.short])) hlim he h₁ h₂ hh' hR hU (by positivity) hY hq
    (h.trace_short hs ht hi.gap) (entry_singles hv) hH
  rcases hu' with ha|⟨Z,hz,ha⟩
  · rw [reverse_outer,sub_zero] at ha
    exact Or.inl (h.angular_limit hs ht ha)
  · exact Or.inr (h.target hs ht hq hz ha)

lemma initial_outer (p : Fin 5 ≃ ι) (hz : Box M E (q 0,u 0)) :
    ‖(labeled q u p).out.orbitSpin 0‖ ≤ (2*E)^2 := by
  obtain ⟨hq,hu⟩ := norm_prod_le_iff.mp hz.size
  rw [sq]
  have hh := positions_separation hq (p 3) (p 4)
  exact (norm_spin_le _ _).trans (mul_le_mul hh (positions_separation hu (p 3) (p 4))
    (norm_nonneg _) ((norm_nonneg _).trans hh))

end

/-!
## Coverage of both incoming slabs for every stopped trajectory

All the auxiliary constants can be fixed before the grid depth is
chosen. There is no assumption on particle positions at intermediate
times of the backward trace.
-/

section

open PhaseChange Real TruthMines.FiveBody.System

variable {m : Masses} {X : System} {d r R : ℝ}
variable {ι : Type*} [Fintype ι] {M : ι → ℝ} {hm : ∀ i, 0 < M i}
    {p : Fin 5 ≃ ι} {q u : ℝ → Config ι} {t T A B U E C F K v k : ℝ}

def SlabCap (hm : ∀ i, 0 < M i) (p : Fin 5 ≃ ι) (E U K F : ℝ) :=
  CenterCap hm p E F ∧ 2*K ≤ F ∧
  (∃ N, EnvelopeCap hm p E U N F) ∧
  ∃ N R d C, CoreCap hm p E N ∧ RadiusCap hm p E N R ∧
    EntryConstants (labelMasses M hm p) E R d C F

lemma slab_cap_eventually (hm : ∀ i, 0 < M i) (p : Fin 5 ≃ ι) (E U K : ℝ) :
    ∀ᶠ F in atTop, SlabCap hm p E U K F := by
  obtain ⟨N,hN⟩ := (core_cap_eventually hm p E).exists
  obtain ⟨R,hR⟩ := (radius_cap_eventually hm p E N).exists
  have hr : 0 ≤ R := by linarith [hR.1]
  filter_upwards [center_cap_eventually hm p E,eventually_ge_atTop (2*K),
    envelope_cap_eventually hm p E U,entry_constants_eventually (labelMasses M hm p) E hr]
    with F hc hk he ⟨d,C,hd⟩
  exact ⟨hc,hk,he,N,R,d,C,hN,hR,hd⟩

variable [DecidableEq ι] {n : ℕ}

theorem Sample.slabs (s : Sample hm A B U E ((scale n)^2000) q u t)
    (h : Large F (scale n)) (hb : SlabCap hm p E U K F) :
    Slabs (labeled q u p) (labelMasses M hm p) ((scale n)^800) K
      ((scale n)^1500) ((scale n)^7) t (cost hm F ((scale n)^2000) n (q t,u t)) := by
  intro hi hc
  let X := labeled q u p
  let m := labelMasses M hm p
  let k := scale n
  let V := X.effective m t
  obtain ⟨hz,hK,⟨N',henv⟩,N,R,d,C,hN,hR,hent⟩ := hb
  obtain ⟨hv,_,hl⟩ := s.envelope h henv hi hc
  obtain ⟨r,hr,hu,he⟩ := root_twenty h hv.one hv.upper hl
  have hh : Envelope X m t F k (r^20) := he.symm ▸ hv
  have he' : X.Speeds m (r^20) t := by rw [he]; exact X.effective_speeds _ _
  refine hh.pays hr hu (chart_cost h (s.invariant hz)) hK ?_ hi hc
  intro hsize hs hd hw
  have hy := unit_length hent.positive hent.separation hc hsize
  have h₀ : d ≤ k^800/2 := by
    have := h.at_least (by decide : 1 ≤ 800)
    linarith only [this,h.fixed,hent.short]
  have hw' := EntryConstants.fast hs hw
  have hkin := hent.kinetic.trans (h.le.trans (by simpa using h.power (by decide : 1 ≤ 2)))
  have hb' := entry_binding hent.positive h₀ hi hc hy s.energy hkin h.kpos.le hw'
  have ha := effective_core hN hi hc (s.binary_ne p) s.energy
  have hz' := ha.product.trans (div_le_self (m.extent_pos.trans_le hN.1).le hv.one)
  have hq := effective_radius hR s.initial s.segment.regular s.terminal s.limit hv.one
    (X.effective_speeds m t) hz'
  have hsep : ‖X.out.q t‖ ≤ R*r^20 := by
    rw [he]
    exact (positions_separation (le_refl ‖q t‖) (p 3) (p 4)).trans hq
  exact hent.history hs ⟨s.nonneg,s.limit⟩ he' hi (fun _ ha => s.segment.regular.binary_ne p ha)
    (fun _ ha => s.segment.regular.newton hm p ha) hy hsize hd hw hb' hsep (initial_outer p s.initial)

end

end TruthMines.FiveBody
