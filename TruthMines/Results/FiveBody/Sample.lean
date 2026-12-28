module

public import TruthMines.Results.FiveBody.EffectiveRadius

/-!
# Sampling a regular trajectory through its first stopping barrier
-/

@[expose] public section

noncomputable section

namespace TruthMines.FiveBody

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology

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

end TruthMines.FiveBody
