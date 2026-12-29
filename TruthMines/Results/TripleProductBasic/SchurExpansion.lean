/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Analysis.FiniteProductSum
public import TruthMines.Results.TripleProductBasic.WeylSum
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Schur expansion at arbitrary Satake parameters
-/

noncomputable section

namespace TruthMines.Results.TripleProductBasic

open TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical
open TruthMines.Core.NumberTheory.Automorphic.Intertwining.Smooth (descentExponents)
open scoped Classical

/-!
## Absolute expansion of all Euler factors

Use a common radius strictly inside the domain of convergence. This
will also control all Schur polynomials after alternation.
-/

section

open TruthMines.Core.Analysis Finset

public theorem table_sum {F : Type} [NormedField F] [CompleteSpace F] (u : Letter → F)
    (h : ∀ a, ‖u a‖ < 1) :
    HasSum (fun t : Table => ∏ a, u a ^ t a) (∏ a, (1 - u a)⁻¹) := by
  have hg a := hasSum_geometric_of_norm_lt_one (h a)
  have hs : ∀ a, Summable fun n : ℕ => ‖u a ^ n‖ := by
    intro a
    simpa only [norm_pow] using summable_geometric_of_lt_one (norm_nonneg _) (h a)
  obtain ⟨hu,he⟩ := summable_norm_prod_and_tsum (fun a (n : ℕ) => u a ^ n) hs
  simp_rw [(hg _).tsum_eq] at he
  exact he ▸ hu.of_norm.hasSum

public lemma hasSum_times {I J : Type} {f : I → ℂ} {g : J → ℂ} {a b : ℂ}
    (h : HasSum f a) (k : HasSum g b) :
    HasSum (fun p : I × J => f p.1 * g p.2) (a*b) := by
  have hf := h.summable.norm
  have hg := k.summable.norm
  rw [← h.tsum_eq,← k.tsum_eq,tsum_mul_tsum_of_summable_norm hf hg]
  exact (hf.mul_norm hg).of_norm.hasSum

namespace Parameters

variable {P : Parameters} {S : ℂ} (A : Weights) {R : ℝ}

public structure Envelope (P : Parameters) (S : ℂ) (R : ℝ) : Prop where
  pos : 0 < R
  tensor : ‖P.X‖ * R ^ 3 < 1
  simple : ∀ i, ‖P.Y i‖ * R < 1
  pair : ∀ i, ‖P.Z S i‖ * R ^ 2 < 1

private lemma max_bound (h : ∀ i a, ‖P.D i a‖ ≤ R) (i : B) (s : Finset B) :
    ‖∏ a ∈ s, P.D i a‖ ≤ R ^ s.card := by
  rw [norm_prod,← prod_const]
  exact prod_le_prod₀ (fun _ _ => norm_nonneg _) fun a _ => h i a

public lemma small_letter (hc : P.Envelope S R) (hD : ∀ i a, ‖P.D i a‖ ≤ R)
    (a : Letter) : ‖P.letter S A a‖ < 1 := by
  rw [letter,norm_mul]
  rcases a with c | ⟨i,a⟩ | ⟨i,a⟩
  · apply lt_of_le_of_lt _ hc.tensor
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    change ‖∏ i, P.D i (c i)‖ ≤ _
    rw [norm_prod]
    have he := prod_le_prod₀ (s := univ) (f := fun i => ‖P.D i (c i)‖)
      (g := fun _ => R) (fun _ _ => norm_nonneg _) (fun i _ => hD i _)
    simpa [B] using he
  · change ‖P.Y i * A.standard i‖ * ‖P.D i a‖ < 1
    rw [norm_mul]
    exact (mul_le_mul (mul_le_of_le_one_right (norm_nonneg _) (A.small i))
      (hD i a) (norm_nonneg _) (norm_nonneg _)).trans_lt (hc.simple i)
  · change ‖P.Z S i * A.rankin i‖ * ‖P.exterior i a‖ < 1
    rw [norm_mul]
    have he : ‖P.exterior i a‖ ≤ R ^ 2 := by
      simpa [exterior,card_erase_of_mem (mem_univ a),B] using max_bound hD i (univ.erase a)
    exact (mul_le_mul (mul_le_of_le_one_right (norm_nonneg _) (A.bounded i))
      he (norm_nonneg _) (norm_nonneg _)).trans_lt (hc.pair i)

public theorem euler_sum (hc : P.Envelope S R) (hD : ∀ i a, ‖P.D i a‖ ≤ R) :
    HasSum (fun t => P.scalar S A t * powers P.D t.count) (P.euler S A) := by
  rw [← prod_letter]
  exact (table_sum _ (small_letter A hc hD)).congr_fun fun t => (table_term P S A t).symm

end Parameters

end

/-!
## From the Euler product to Schur characters

Start with distinct roots so the Vandermonde factors can be cancelled.
No assumption of distinctness will remain in the expansion.
-/

namespace Parameters

variable (P : Parameters) (S : ℂ) (A : Weights)

@[expose] public def coefficient (r : Raw) := P.scalar S A r.1 * parity r.2

@[expose] public def summand (r : Raw) : ℂ :=
  if h : r.ordered then P.coefficient S A r * r.schurs P.D h else 0

private lemma coeff_permute (τ : Weyl) (r : Raw) :
    P.coefficient S A (Raw.permute τ r) = P.coefficient S A r * parity τ := by
  change P.scalar S A (Table.reindex τ r.1) * parity (r.2 * τ) = _
  simp only [coefficient,scalar,frequency,Table.reindex_n,Table.reindex_k,Table.reindex_l,
    parity_mul,mul_assoc]

private lemma add_shift (r : Raw) :
    powers P.D r.wt =
      powers P.D r.1.count * powers P.D (shuffle (fun _ => descentExponents) r.2) := by
  simp only [powers,shuffle,Raw.wt,pow_add,Finset.prod_mul_distrib]

variable {P S} {R : ℝ}

private theorem signed_sum (hc : P.Envelope S R) (hD : ∀ i a, ‖P.D i a‖ ≤ R) :
    HasSum (fun r : Raw => P.coefficient S A r * powers P.D r.wt)
      (P.euler S A * vand P.D) := by
  rw [vand,alt_sum]
  apply (hasSum_times (euler_sum A hc hD) (hasSum_fintype _)).congr_fun
  intro r
  rw [coefficient,add_shift,mul_mul_mul_comm]

public theorem sum_distinct (hc : P.Envelope S R) (hD : ∀ i a, ‖P.D i a‖ ≤ R)
    (hi : ∀ i, Function.Injective (P.D i)) :
    HasSum (P.summand S A) (P.euler S A) := by
  have h := chamber_sum P.D _ (P.coeff_permute S A) (signed_sum A hc hD)
  have hn := vand_ne_zero hi
  have he := h.div_const (vand P.D)
  rw [mul_div_cancel_right₀ _ hn] at he
  refine he.congr_fun fun r => ?_
  by_cases hr : r.ordered
  · simp only [summand,dite_eq_left hr,ite_eq_left hr,Raw.alt_schurs _ hr]
    rw [mul_left_comm _ (vand P.D) _,mul_div_cancel_left₀ _ hn]
  · simp [summand,hr]

end Parameters

/-!
## A single geometric majorant for the Schur expansion

The exponent of the bounding radius is the sum of the three partition
sizes. The estimate is uniform on a closed polydisc, including the
diagonals where Satake roots coincide.
-/

section

open TruthMines.Core.NumberTheory.Automorphic.RankinSelberg Finset

namespace Parameters

variable (P : Parameters) (S : ℂ) (A : Weights) (R : ℝ)

private def boundX := ‖P.X‖ * R^3
private def boundY (i : B) := ‖P.Y i * A.standard i‖ * R
private def boundZ (i : B) := ‖P.Z S i * A.rankin i‖ * R^2

private def bound (t : Table) : ℝ :=
  frequency (P.boundX R) (P.boundY A R) (P.boundZ S A R) t

private lemma bound_eq (t : Table) :
    P.bound S A R t =
      ‖P.scalar S A t‖ * ∏ i, R ^ (t.n + t.k i + 2 * t.l i) := by
  simp only [bound,boundX,boundY,boundZ,frequency,scalar,Pi.mul_apply,norm_mul,norm_pow,
    norm_prod,mul_pow,pow_add,pow_mul,prod_mul_distrib,prod_const,card_univ]
  rw [show Fintype.card B = 3 from rfl,← pow_mul,← pow_mul, Nat.mul_comm t.n]
  ring

variable {P S R}

private lemma bound_summable (hc : P.Envelope S R) :
    Summable (fun r : Raw => P.bound S A R r.1) := by
  let u := rates (P.boundX R) (P.boundY A R) (P.boundZ S A R)
  have hu : ∀ a : Letter, ‖u a‖ < 1 := by
    have h := hc.pos
    rintro (c|⟨i,a⟩|⟨i,a⟩)
    · rw [Real.norm_of_nonneg (show 0 ≤ u (.inl c) from mul_nonneg (norm_nonneg _) (by positivity))]
      exact hc.tensor
    · change ‖‖P.Y i * A.standard i‖ * R‖ < 1
      rw [Real.norm_of_nonneg (by positivity),norm_mul]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_right (norm_nonneg _) (A.small i)) h.le) (hc.simple i)
    · change ‖‖P.Z S i * A.rankin i‖ * R^2‖ < 1
      rw [Real.norm_of_nonneg (by positivity),norm_mul]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_right (norm_nonneg _) (A.bounded i)) (sq_nonneg _)) (hc.pair i)
  have ht : Summable (P.bound S A R) :=
    (table_sum u hu).summable.congr (fun t => prod_rates _ _ _ t)
  have hs : Summable (fun _ : Weyl => (1 : ℝ)) := (hasSum_fintype _).summable
  simpa using (ht.norm.mul_norm hs.norm).of_norm

public theorem majorant (hc : P.Envelope S R) {ρ : ℝ} (hρ : 0 ≤ ρ) (hl : ρ < R) :
    ∃ b : Raw → ℝ, Summable b ∧ ∀ D : Roots, (∀ i a, ‖D i a‖ ≤ ρ) →
      ∀ r, ‖({P with D := D} : Parameters).summand S A r‖ ≤ b r := by
  obtain ⟨C,hC,h⟩ := schur_uniform_bound (n := 3) hρ hl
  refine ⟨_,(bound_summable A hc).mul_left (C^3),?_⟩
  intro D hD r
  rw [bound_eq]
  have hR := hc.pos
  rw [summand]
  split
  next hr =>
    have hb : ‖r.schurs D hr‖ ≤
        C^3 * ∏ i, R ^ (r.1.n + r.1.k i + 2 * r.1.l i) := by
      rw [Raw.schurs,norm_prod]
      have hpow : (∏ _ : B, C) = C^3 := by simp [B]
      rw [← hpow,← prod_mul_distrib]
      apply prod_le_prod₀ (fun _ _ => norm_nonneg _)
      intro i _
      simpa only [r.partition_size hr] using h (r.partition hr i) (D i) (hD i)
    rw [norm_mul,coefficient,norm_mul,norm_parity,mul_one]
    rw [mul_left_comm (C^3)]
    exact mul_le_mul_of_nonneg_left hb (norm_nonneg _)
  next =>
    rw [norm_zero]
    positivity

end Parameters

end

/-!
## The full absolutely summable Schur expansion

Move all three root systems off their diagonals inside a fixed smaller
polydisc. The finite product and the alternating expansion have the
same limit, without a genericity condition on the Satake roots.
-/

section

open TruthMines.Core.NumberTheory.Automorphic.RankinSelberg Filter Topology

namespace Parameters

variable {P : Parameters} {S : ℂ} (A : Weights) {R : ℝ}

private lemma summand_limit {d : ℕ → Roots}
    (h : ∀ i, Tendsto (fun m => d m i) atTop (𝓝 (P.D i))) (r : Raw) :
    Tendsto (fun m => ({P with D := d m} : Parameters).summand S A r)
      atTop (𝓝 (P.summand S A r)) := by
  by_cases hr : r.ordered
  · simp only [summand,dite_eq_left hr,Raw.schurs]
    apply Tendsto.mul (tendsto_const_nhds (x := P.coefficient S A r))
    apply tendsto_finsetProd
    intro i _
    exact ((MvPolynomial.continuous_eval _).tendsto _).comp (h i)
  · simp only [summand,dite_eq_right hr]
    exact tendsto_const_nhds

private lemma letter_limit {d : ℕ → Roots}
    (h : ∀ i, Tendsto (fun m => d m i) atTop (𝓝 (P.D i))) (a : Letter) :
    Tendsto (fun m => ({P with D := d m} : Parameters).letter S A a)
      atTop (𝓝 (P.letter S A a)) := by
  apply Tendsto.mul (tendsto_const_nhds (x := P.arguments S A a))
  rcases a with c|⟨i,b⟩|⟨i,b⟩
  · exact tendsto_finsetProd _ fun i _ => tendsto_pi_nhds.mp (h i) (c i)
  · exact tendsto_pi_nhds.mp (h i) b
  · exact tendsto_finsetProd (Finset.univ.erase b) fun j _ => tendsto_pi_nhds.mp (h i) j

private lemma product_limit (hc : P.Envelope S R) (hd : ∀ i a, ‖P.D i a‖ ≤ R)
    {d : ℕ → Roots} (h : ∀ i, Tendsto (fun m => d m i) atTop (𝓝 (P.D i))) :
    Tendsto (fun m => ({P with D := d m} : Parameters).euler S A)
      atTop (𝓝 (P.euler S A)) := by
  simp_rw [← prod_letter]
  apply tendsto_finsetProd
  intro a _
  apply (tendsto_const_nhds.sub (letter_limit A h a)).inv₀
  intro he
  have hs := small_letter A hc hd a
  rw [← sub_eq_zero.mp he,norm_one] at hs
  exact lt_irrefl _ hs

public theorem expansion (hc : P.cone S) :
    HasSum (P.summand S A) (P.euler S A) := by
  obtain ⟨_,_,r,R,hr,hrR,hD,ht,hy,hz⟩ := hc
  have he : P.Envelope S R := ⟨hr.trans_lt hrR,ht,hy,hz⟩
  obtain ⟨ρ,hl,hu⟩ := exists_between hrR
  obtain ⟨b,hb,hbd⟩ := majorant A he (hr.trans hl.le) hu
  choose d hi hd hlm using fun i => exists_injective_approx (P.D i) (hD i) hl
  let D : ℕ → Roots := fun m i => d i m
  have hh : ∀ i, Tendsto (fun m => D m i) atTop (𝓝 (P.D i)) := hlm
  have hf := hbd P.D (fun i j => (hD i j).trans hl.le)
  rw [(hb.of_norm_bounded hf).hasSum_iff]
  have hs : Tendsto (fun m => ∑' r, ({P with D := D m} : Parameters).summand S A r)
      atTop (𝓝 (∑' r, P.summand S A r)) :=
    tendsto_tsum_of_dominated_convergence hb (summand_limit A hh)
      (.of_forall fun m => hbd (D m) (fun i => hd i m))
  apply tendsto_nhds_unique hs
  refine (product_limit A he (fun i j => (hD i j).trans hrR.le) hh).congr ?_
  intro m
  exact (sum_distinct (P := {P with D := D m}) (S := S) (R := R) A
    ⟨he.pos,ht,hy,hz⟩ (fun i j => (hd i m j).trans hu.le) (fun i => hi i m)).tsum_eq.symm

end Parameters

end

end TruthMines.Results.TripleProductBasic
