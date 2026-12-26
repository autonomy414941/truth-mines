module

public import TruthMines.Results.TwistDivisors.Selberg.Normalization
public import TruthMines.Results.TwistDivisors.Selberg.Products

/-! # Membership and an obstruction independent of the choice of gamma factors -/

@[expose] public section
noncomputable section

namespace TruthMines.Results.TwistDivisors.Selberg

open TruthMines.Results.HybridDensity
open Complex Filter Set Topology
open scoped ComplexConjugate

/-- Entire continuations agreeing on the right agree everywhere. -/
lemma identity {u v : ℂ → ℂ} (hu : Differentiable ℂ u) (hv : Differentiable ℂ v)
    (h : ∀ z : ℂ, 1 < z.re → u z = v z) : u = v := by
  have e : EqOn u v univ := by
    apply (hu.differentiableOn.analyticOnNhd isOpen_univ).eqOn_of_preconnected_of_eventuallyEq (hv.differentiableOn.analyticOnNhd isOpen_univ)
      isPreconnected_univ (z₀ := 2) (mem_univ _)
    filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds
      (show (2 : ℂ) ∈ {z : ℂ | 1 < z.re} by norm_num)] with z hz
    exact h z hz
  exact funext (fun z => e (mem_univ z))

variable {M Λ : ℂ → ℂ} {f : Coeff}

lemma membership (X : Normalization M) (hf : Series f)
    (hd : Differentiable ℂ Λ) (ho : FiniteOrder Λ)
    (hs : ∀ s : ℂ, 1 < s.re → Λ s = M s * LSeries f s)
    {ε : ℂ} (hε : ‖ε‖ = 1) (he : ∀ s, Λ s = ε * conj (Λ (1-conj s))) :
    Member f := by
  have hk : (X.k : ℂ) ≠ 0 := ofReal_ne_zero.mpr X.nonzero.ne'
  refine ⟨hf.ramanujan,hf.euler,⟨⟨fun s => Λ s * inverse X.Q X.P s * (X.k:ℂ)⁻¹,
    0,X.Q,X.P,ε,X.positive,hε,(hd.mul (inverse_entire X.positive _)).mul_const _,
    (ho.mul (inverse_order X.positive _)).mul (FiniteOrder.constant _),?_,?_⟩⟩⟩
  · intro s hz
    refine ⟨hf.converges s hz,?_⟩
    rw [pow_zero,one_mul,hs _ hz,mul_right_comm (M s),X.cancels _ (zero_lt_one.trans hz)]
    field_simp
  · intro s
    rw [he s,map_mul,map_mul,map_inv₀,conj_ofReal,pow_zero,pow_zero]
    ring

lemma Continuation.identify (D : Continuation f) (X : Normalization M)
    (hd : Differentiable ℂ Λ) (hs : ∀ s : ℂ, 1 < s.re → Λ s = M s * LSeries f s)
    (s : ℂ) :
    (X.k : ℂ) * D.u s = (s-1)^D.m * Λ s * inverse X.Q X.P s := by
  have h₁ : Differentiable ℂ (fun z => (z-1)^D.m * Λ z * inverse X.Q X.P z) :=
    (((differentiable_id.sub_const _).pow _).mul hd).mul (inverse_entire X.positive _)
  refine congrFun (identity (D.entire.const_mul (X.k:ℂ)) h₁ ?_) s
  intro z hz
  rw [(D.series z hz).2,hs z hz]
  linear_combination -((z-1)^D.m * LSeries f z) * X.cancels z (zero_lt_one.trans hz)

lemma Continuation.zero_iff (D : Continuation f) (X : Normalization M)
    (hd : Differentiable ℂ Λ) (hs : ∀ s : ℂ, 1 < s.re → Λ s = M s * LSeries f s)
    {z : ℂ} (hz : 0 < z.re) (hz' : z.re < 1) :
    D.u z = 0 ↔ Λ z = 0 := by
  have hn : z ≠ 1 := by intro h; simp [h] at hz'
  have hk : (X.k : ℂ) ≠ 0 := ofReal_ne_zero.mpr X.nonzero.ne'
  rw [← mul_eq_zero_iff_left hk,D.identify X hd hs z,mul_eq_zero,
    or_iff_left (inverse_ne X.positive _ hz),mul_eq_zero,
    or_iff_right (pow_ne_zero _ (sub_ne_zero.mpr hn))]

lemma must_reflect (hf : Member f) (X : Normalization M)
    (hd : Differentiable ℂ Λ) (hs : ∀ s : ℂ, 1 < s.re → Λ s = M s * LSeries f s)
    {z : ℂ} (hz : 0 < z.re) (hz' : z.re < 1) (h : Λ z = 0) :
    Λ (1-conj z) = 0 := by
  obtain ⟨D⟩ := hf.2.2
  have h₀ := (D.zero_iff X hd hs hz hz').mpr h
  have he := D.equation z
  have hn : z ≠ 1 := by intro h; simp [h] at hz'
  have hε : D.ε ≠ 0 := norm_pos_iff.mp (by rw [D.unit];exact one_pos)
  rw [h₀,mul_zero,zero_mul,eq_comm,mul_eq_zero,or_iff_left (inverse_ne D.positive _ hz),
    mul_eq_zero,or_iff_right (mul_ne_zero hε (pow_ne_zero _ (sub_ne_zero.mpr hn))),
    map_eq_zero] at he
  exact (D.zero_iff X hd hs (by simp;linarith : 0 < (1-conj z).re) (by simp;linarith)).mp he

end TruthMines.Results.TwistDivisors.Selberg
