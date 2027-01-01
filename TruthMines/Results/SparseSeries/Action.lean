module

public import TruthMines.Results.SparseSeries.Quotients

/-!
# A simultaneous action of algebraic monomials

Each precision admits one residue family for all its shifts. The
height cost is independent of the precision and no degree in the
ordinary generating space is consumed.
-/

@[expose] public section
noncomputable section

open TruthMines.Core.NumberTheory.Transcendence.ExponentialApproximation

namespace TruthMines.SparseSeries

open TruthMines.Core.NumberTheory.Arith TruthMines.Core.NumberTheory.Transcendence
open TruthMines.MahlerPeriods Filter Real Finset Module
open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.RadixActions
open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables (Powers)
open TruthMines.Core.Combinatorics.Words (Sampling along)
open scoped Classical Topology

variable {K I J ι : Type} [Field K] [NumberField K] [Fintype I] [Fintype J] [Sampling]
    {σ : K →ₐ[ℚ] ℂ} {α : I → K} {L p : ℕ} {c : ℕ → J → K} {u : ℕ → J → I → ℕ}
    {F : IntermediateField ℚ ℂ} {x : ι → ℕ → ℚ}

def term (σ : K →ₐ[ℚ] ℂ) (α : I → K) (c : ℕ → J → K) (u : ℕ → J → I → ℕ) (j : J) (n : ℕ) :=
  σ (c n j * mon α (u n j))

private theorem step {m : ℕ} (hL : 0 < L) (hp : 0 < p) (hu : Band (cutoff I L p) u)
    (a : Powers (Sym K × J) m) (j : J) (τ : Sym K) :
    ∃ (q : I → ℕ) (b : Powers (Sym K × J) (m+1)), (∃ i, p ≤ q i) ∧ ∀ᶠ n in along,
      τ (residues α L c u (counts a) n) * (c n j * mon α (u n j)) =
        τ (residues α L c u (counts b) n) * removed α (L*n) q := by
  obtain ⟨q,hq,he⟩ := hu.select hL hp (fun k => counts a (τ⁻¹,k)) j
  obtain ⟨b,hb⟩ := inc_box a (τ⁻¹,j)
  refine ⟨q,b,hq, ?_⟩
  filter_upwards [he] with n hn
  rw [hb, ← hn]
  exact bundle_mul ..

theorem negligible {v z : ℕ → ℂ} (h : v =ᶠ[along] z) (r : ℝ) : v - z ∈ growth r := by
  apply mem_growth
  filter_upwards [h] with n hn
  rw [Pi.sub_apply, hn, sub_self, norm_zero]
  exact (scale_pos _ _).le

private theorem eventual_sup {M : Submodule F (ℕ → ℂ)} {v z : ℕ → ℂ} {r : ℝ}
    (hv : v ∈ M) (he : z =ᶠ[along] v) :
    z ∈ M ⊔ (growth r).restrictScalars F :=
  Submodule.mem_sup.mpr ⟨_, hv, _, negligible he r, add_sub_cancel ..⟩

theorem Clocks.act [IsGalois ℚ K] {s : Scaling K (charge α L)}
    (h : Clocks σ α s L p F x) (hF : σ.fieldRange ≤ F) (hL : 0 < L) (hp : 0 < p)
    (hc : Light c) (hu : Band (cutoff I L p) u) (w : ℝ) :
    ∃ R : ResidueFamily (charge α L + log s.B),
      ∀ j, Acts F x R w 0 1 (term σ α c u j) := by
  have ha := covered α L hL hc u
  have hn := charge_nonneg α L
  refine ⟨family s hn ha, fun j => ?_⟩
  apply acts_of_components σ s hF hn ha
  · intro m
    obtain ⟨q,b,⟨i,hi⟩,he⟩ := step (α := α) (c := c) hL hp hu
      (0 : Powers (Sym K × J) m) j 1
    refine eventual_sup (Submodule.mul_mem_mul (h.funded q i hi)
      (component_mem σ s hF hn ha 1 b)) ?_
    filter_upwards [he] with n hstep
    have hz : residues α L c u (counts (0 : Powers (Sym K × J) m)) n = 1 :=
      bundle_zero α (c n) (u n) _
    rw [hz, map_one, one_mul] at hstep
    rw [term, hstep, map_mul, Pi.mul_apply, component, mul_right_comm,
      mul_div_cancel₀ _ (pow_ne_zero n (Nat.cast_ne_zero.mpr s.pos.ne' : (s.B : ℂ) ≠ 0))]
  · intro m a τ
    obtain ⟨q,b,_,he⟩ := step (α := α) (c := c) hL hp hu a j τ
    refine eventual_sup (Submodule.mul_mem_mul (h.product q) (component_mem σ s hF hn ha τ b)) ?_
    filter_upwards [he] with n hstep
    rw [Pi.mul_apply, Pi.mul_apply, component, component, term, div_mul_eq_mul_div,
      ← map_mul, hstep, map_mul, mul_comm, mul_div_assoc]

end TruthMines.SparseSeries
