module

public import TruthMines.Results.SparseSeries.Action
public import TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.RadixActions.ActionAlgebra

/-!
# Expansions with a fixed table and algebraic shifts

One ordinary table and one initial segment suffice at every requested
precision. The shifts can depend on the precision. The initial segment
and table may be chosen after the lower cutoff is given.
-/

@[expose] public section
noncomputable section

open TruthMines.Core.NumberTheory.Transcendence.ExponentialApproximation

namespace TruthMines.SparseSeries

open TruthMines.Core.NumberTheory.Arith TruthMines.Core.NumberTheory.Transcendence
open TruthMines.MahlerPeriods Filter Real Finset Module
open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.RadixActions
open TruthMines.Core.Combinatorics.Words (Sampling)
open scoped Classical Topology

variable {K I T J ι : Type} [Field K] [NumberField K] [Fintype I] [Sampling]
    {σ : K →ₐ[ℚ] ℂ} {α : I → K} {z : ℂ} {g : ℕ → ℂ} {v : T → ℕ → ℂ}
    {F : IntermediateField ℚ ℂ} {x : ι → ℕ → ℚ}

def Expansion (σ : K →ₐ[ℚ] ℂ) (α : I → K) (z : ℂ) (A : ℕ) (g : ℕ → ℂ)
    (v : T → ℕ → ℂ) : Prop :=
  ∀ w : ℝ, ∃ (J : Type) (_ : Fintype J) (c : ℕ → J → K) (u : ℕ → J → I → ℕ) (f : J → T),
    Light c ∧ Band A u ∧
      (fun _ => z) - (g + ∑ j, v (f j) * term σ α c u j) ∈ growth (-w)

def Expands (σ : K →ₐ[ℚ] ℂ) (α : I → K) (z : ℂ) : Prop :=
  ∀ A : ℕ, 0 < A → ∃ (T : Type) (_ : Fintype T) (g : ℕ → ℂ) (v : T → ℕ → ℂ),
    Generated g ∧ (∀ t, Generated (v t)) ∧ Expansion σ α z A g v

private theorem table_sum {C H w : ℝ} {R : ResidueFamily C}
    {t : J → ℕ → ℂ} {u : J → ℕ → ℂ}
    (hx : generators F x ≤ (growth H).restrictScalars F)
    (ht : ∀ j, t j ∈ generators F x) (hu : ∀ j, Acts F x R (w+H) 0 1 (u j)) (b : Finset J) :
    Acts F x R w 1 1 (∑ j ∈ b, t j * u j) := by
  induction b using Finset.induction_on with
  | empty => rw [sum_empty]; exact Acts.level (Submodule.zero_mem _)
  | @insert j b hb ih =>
    rw [sum_insert hb]
    apply Acts.add _ ih
    apply Acts.of_basis
    intro m i
    rw [← mul_assoc, mul_comm _ (t j)]
    apply (hu j).extend (k := 1) hx (by simp)
    exact Submodule.mul_mem_mul (pow_le_level (by rw [pow_one]; exact ht j)) (R.mem _ _ i)

variable {L p : ℕ} {s : Scaling K (charge α L)}

theorem Expansion.joint [IsGalois ℚ K] [Fintype ι]
    (he : Expansion σ α z (cutoff I L p) g v)
    (hF : σ.fieldRange ≤ F) (hL : 0 < L) (hp : 0 < p) (h : Clocks σ α s L p F x)
    (hx : ∀ i, LinearHeight (x i)) (hg : g ∈ generators F x) (hv : ∀ i, v i ∈ generators F x) :
    JointAction F {z} := by
  refine ⟨ι, inferInstance, x, hx, charge α L + log s.B, 1,
    add_nonneg (charge_nonneg ..) (log_natCast_nonneg _), fun w => ?_⟩
  obtain ⟨J,ft,c,u,f,hc,hu,he⟩ := he w
  obtain ⟨H,_,hH⟩ := height_monomials hx
  obtain ⟨R,hR⟩ := h.act hF hL hp hc hu (w+H)
  refine ⟨R, ?_⟩
  rintro _ rfl
  have ha := table_sum (generators_growth (F := F) hH) (t := v ∘ f)
    (fun j => hv (f j)) hR univ
  exact ((Acts.level (pow_le_level (k := 1) (by rw [pow_one]; exact hg))).add ha).approx he

theorem Expands.galois [IsGalois ℚ K] (he : Expands σ α z) (hα : ∀ i, ‖σ (α i)‖ < 1) :
    HasAction z := by
  obtain ⟨L,hL,hα'⟩ := uniform_power σ α hα (exp_pos (-1))
  obtain ⟨s⟩ := scaling_exists K (charge α L)
  obtain ⟨p,hp,hs⟩ := scaled_power σ α s hα'
  obtain ⟨T,ft,g,v,hg,hv,he⟩ := he _ (cutoff_pos I hL hp)
  let a : Option T ⊕ I ⊕ I → ℕ → ℂ := Sum.elim (fun t => t.elim g v)
    (Sum.elim (fun i => tick σ (α i ^ L)) (fun i => tick σ ((s.B : K) * (α i ^ L)^p)))
  have ha : ∀ j, Generated (a j) := by
    rintro ((_ | t) | (i | i))
    · exact hg
    · exact hv t
    · exact tick_generated _ _
    · exact tick_generated _ _
  obtain ⟨ι,ft',x,G,hx,hG,h⟩ := Generated.together_finite ha
  have : Module.Finite ℚ σ.fieldRange := σ.toLinearMap.finiteDimensional_range
  refine ⟨σ.fieldRange ⊔ G, inferInstance, fun F hF => ?_⟩
  have hm (j) := generators_mono_field (le_sup_right.trans hF) (h j)
  have hc : Clocks σ α s L p F x :=
    ⟨fun i => ⟨hm (.inr (.inl i)), tick_small σ (hα' i)⟩,
     fun i => ⟨hm (.inr (.inr i)), tick_small σ (hs i)⟩⟩
  exact he.joint (le_sup_left.trans hF) hL hp hc hx (hm (.inl none)) (fun t => hm (.inl (some t)))

end TruthMines.SparseSeries
