module

public import TruthMines.PadicDynamics.Affine
public import TruthMines.Core.NumberTheory.Arith.Place.Product

/-!
# Escape of algebraic conjugates

A second embedding fixing the affine maps multiplies discrepancies
between states by the inverse contraction at every step. Thus an
algebraic initial value outside the coefficient field supplies an
exponentially large conjugate, even if the original orbit is bounded.
-/

@[expose] public section
noncomputable section

namespace TruthMines.PadicDynamics

open Core.NumberTheory Arith MahlerPeriods Cobham Filter Real
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {v w : Place K}
  {r t : ℤ → K} {d : ℕ → ℤ} {y : ℕ → K}

theorem Orbit.height_growth (H : Orbit v r t d y) :
    ∃ C : ℝ, 0 < C ∧ ∀ i m, height (y (i+m)) ≤ height (y i) + C*m := by
  obtain ⟨B,hB,hb⟩ := BetaExpansions.letter_bound H.finite
    (fun j => height (t j) + height (r j))
  have hl : 0 < log 2 := log_pos (by norm_num)
  refine ⟨log 2 + B, by positivity, fun i m => ?_⟩
  induction m with
  | zero => simp
  | succ m ih =>
    have he : y (i+m+1) = (y (i+m) - t (d (i+m))) / r (d (i+m)) := by
      rw [eq_div_iff (H.nonzero _),mul_comm]
      exact eq_sub_iff_add_eq'.mpr (H.step _).symm
    rw [← Nat.add_assoc,he,Nat.cast_succ]
    apply (height_div_le ..).trans
    linarith only [ih,hb (i+m),height_sub_le (y (i+m)) (t (d (i+m)))]

theorem Orbit.moderate [Sampling] (H : Orbit v r t d y) {i : ℕ → ℕ} {L : ℕ}
    (hi : ∀ᶠ n in along, i n ≤ L*n) : Moderate (y ∘ i) := by
  obtain ⟨C,hC,hb⟩ := H.height_growth
  refine ⟨C*L + 1,by positivity,?_⟩
  filter_upwards [hi,scale_tendsto.eventually (eventually_ge_atTop (height (y 0)))]
    with n hn hn'
  have hh : C * i n ≤ C * (L * (n : ℝ)) :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast hn) hC.le
  rw [Function.comp_apply,← Nat.zero_add (i n)]
  exact (hb 0 (i n)).trans (by linarith only [hn',hh])

def Escaping (w : Place K) (y : ℕ → K) : Prop :=
  ∃ a : ℝ, 0 < a ∧ ∀ᶠ n : ℕ in atTop, exp (a * n) ≤ w.abv (y n)

variable {b : Option Nat.Primes}

private theorem discrepancy (H : Orbit v r t d y) (σ ρ : K →+* closureAt b)
    (hv : ∀ x, ‖σ x‖ = v.abv x) (hw : ∀ x, ‖ρ x‖ = w.abv x)
    (hr : ∀ i, σ (r (d i)) = ρ (r (d i))) (ht : ∀ i, σ (t (d i)) = ρ (t (d i)))
    (hne : σ (y 0) ≠ ρ (y 0)) : Escaping w y := by
  obtain ⟨c,hc,h⟩ := H.contracts
  let D := ‖σ (y 0) - ρ (y 0)‖
  have hD : 0 < D := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have he (n : ℕ) : exp (c*n) * D ≤ ‖σ (y n) - ρ (y n)‖ := by
    induction n with
    | zero => simp [D]
    | succ n ih =>
      have hstep : σ (y n) - ρ (y n) =
          σ (r (d n)) * (σ (y (n+1)) - ρ (y (n+1))) := by
        rw [H.step n, map_add,map_add,map_mul,map_mul,← hr,← ht]
        ring
      rw [hstep, norm_mul,hv] at ih
      have hh := ih.trans (mul_le_mul_of_nonneg_right (h n) (norm_nonneg _))
      rw [exp_neg, inv_mul_eq_div, le_div_iff₀ (exp_pos _)] at hh
      rw [Nat.cast_succ,mul_add,mul_one,exp_add,mul_right_comm]
      exact hh
  refine ⟨c/2, half_pos hc,?_⟩
  filter_upwards [eventually_le_scale (half_pos hc) (2/D)] with n hn
  have hl := (div_le_iff₀ hD).mp hn
  have hu := mul_le_mul_of_nonneg_left hl (scale_pos (c/2) n).le
  rw [← mul_assoc,← scale_add,add_halves] at hu
  have hh := (hu.trans (he n)).trans (norm_sub_le _ _)
  rw [hv,hw] at hh
  have h₁ : 1 ≤ scale (c/2) n := one_le_exp_iff.mpr (by positivity)
  change scale (c/2) n ≤ _
  linarith only [hh,h₁,H.unit n]

open IntermediateField

variable {E : Type} [Field E] [NumberField E] [Algebra E (closureAt b)]

private theorem other_embedding {z : closureAt b} (ha : IsAlgebraic E z)
    (hz : z ∉ Set.range (algebraMap E (closureAt b))) :
    ∃ σ : E⟮z⟯ →ₐ[E] closureAt b, z ≠ σ (AdjoinSimple.gen E z) := by
  let : FiniteDimensional E E⟮z⟯ := adjoin.finiteDimensional ha.isIntegral
  by_contra! h
  have hsub : Subsingleton (E⟮z⟯ →ₐ[E] closureAt b) := by
    constructor
    intro σ ρ
    apply adjoin_algHom_ext E
    rintro x (rfl : x = z)
    exact (h σ).symm.trans (h ρ)
  have hc := Fintype.card_le_one_iff_subsingleton.mpr hsub
  rw [AlgHom.card] at hc
  exact hz (mem_bot.mp (finrank_adjoin_simple_eq_one_iff.mp
    (le_antisymm hc Module.finrank_pos)))

/-- A uniformly contracting affine coding in a local algebraic closure.
Only the visited branches are constrained. -/
structure Coding (b : Option Nat.Primes) {E : Type} [Field E] [Algebra E (closureAt b)]
    (r t : ℤ → E) (d : ℕ → ℤ) (z : ℕ → closureAt b) : Prop where
  finite : (Set.range d).Finite
  step : ∀ i, z i = algebraMap E _ (t (d i)) + algebraMap E _ (r (d i)) * z (i+1)
  unit : ∀ i, ‖z i‖ ≤ 1
  nonzero : ∀ i, r (d i) ≠ 0
  contracts : ∃ c : ℝ, 0 < c ∧ ∀ i, ‖algebraMap E (closureAt b) (r (d i))‖ ≤ exp (-c)

variable {u f : ℤ → E} {z : ℕ → closureAt b}

theorem Coding.lift (h : Coding b u f d z)
    (ha : IsAlgebraic E (z 0)) (hz : z 0 ∉ Set.range (algebraMap E (closureAt b))) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (v w : Place K) (r t : ℤ → K) (y : ℕ → K),
      Orbit v r t d y ∧ Escaping w y := by
  let L := E⟮z 0⟯
  let : FiniteDimensional E L := adjoin.finiteDimensional ha.isIntegral
  let : NumberField L := NumberField.of_module_finite E L
  obtain ⟨ρ,hρ⟩ := other_embedding ha hz
  have hm (i : ℕ) : z i ∈ L := by
    induction i with
    | zero => exact mem_adjoin_simple_self E (z 0)
    | succ i ih =>
      have he : z (i+1) = (z i - algebraMap E _ (f (d i))) / algebraMap E _ (u (d i)) := by
        rw [eq_div_iff ((map_ne_zero_iff _ (algebraMap E _).injective).mpr (h.nonzero i)),
          mul_comm]
        exact eq_sub_iff_add_eq'.mpr (h.step i).symm
      rw [he]
      exact L.div_mem (L.sub_mem ih (L.algebraMap_mem _)) (L.algebraMap_mem _)
  let y (i) : L := ⟨z i,hm i⟩
  let r := algebraMap E L ∘ u
  let t := algebraMap E L ∘ f
  let σ : L →+* closureAt b := L.val.toRingHom
  let v := (Emb.mk b σ).place
  let w := (Emb.mk b ρ.toRingHom).place
  have hv : ∀ a, ‖σ a‖ = v.abv a := by intro a; rw [show v.abv = _ from Emb.place_abv _]; rfl
  have hw : ∀ a, ‖ρ.toRingHom a‖ = w.abv a := by
    intro a; rw [show w.abv = _ from Emb.place_abv _]; rfl
  have H : Orbit v r t d y := by
    refine ⟨h.finite,fun i => ?_,fun i => ?_,fun i => ?_,?_⟩
    · apply σ.injective
      rw [map_add,map_mul]
      exact h.step i
    · rw [← hv]; exact h.unit i
    · exact (map_ne_zero_iff _ (algebraMap E L).injective).mpr (h.nonzero i)
    · obtain ⟨c,hc,hu⟩ := h.contracts
      refine ⟨c,hc,fun i => ?_⟩
      rw [← hv]; exact hu i
  exact ⟨L, inferInstance, inferInstance, v, w, r, t, y, H,
    discrepancy H σ ρ.toRingHom hv hw (fun i => (ρ.commutes (u (d i))).symm)
      (fun i => (ρ.commutes (f (d i))).symm) hρ⟩

end TruthMines.PadicDynamics
