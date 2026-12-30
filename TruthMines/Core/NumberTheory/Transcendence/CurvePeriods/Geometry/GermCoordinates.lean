module

public import TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.Geometry.Escape
public import Mathlib.Order.Filter.Ultrafilter.Basic
public import Mathlib.Order.Filter.Germ.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Choosing escaping coordinates

Choose a basis among the germs of the coordinates of a vector sequence.
The ultrafilter turns independence of the germs into simultaneous avoidance
of any finite list of proper linear subspaces.
-/

@[expose] public section
noncomputable section

namespace TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.GermCoordinates

open TruthMines.Core.NumberTheory
open Arith Transcendence.CurvePeriods
open Filter Real
open scoped Classical Topology

variable {K : Type} [Field K] {d : Type} [Fintype d]

theorem escape_germs {l : Ultrafilter ℕ} (x : ℕ → d → K)
    (hx : LinearIndependent K (fun j => (Germ.coeRingHom l.toFilter) (fun n => x n j))) :
    Escapes K x l.toFilter := by
  intro W hW
  apply Ultrafilter.eventually_not.mpr
  intro hw
  obtain ⟨f, hf, hker⟩ := W.exists_le_ker_of_lt_top (lt_top_iff_ne_top.mpr hW)
  let a := fun j => f (Pi.basisFun K d j)
  have he (v : d → K) : ∑ j, a j * v j = f v := by
    conv_rhs => rw [← (Pi.basisFun K d).sum_repr v, map_sum]
    simp only [map_smul, Pi.basisFun_repr, smul_eq_mul, a, mul_comm]
  have hz : Germ.coeRingHom l.toFilter (∑ j, a j • (fun n => x n j)) = 0 := by
    apply (Germ.coe_eq (g := fun _ => (0 : K))).mpr
    filter_upwards [hw] with n hn
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact (he _).trans (LinearMap.mem_ker.mp (hker hn))
  rw [map_sum] at hz
  have ha := Fintype.linearIndependent_iff.mp hx a hz
  exact hf (LinearMap.ext fun v => by rw [← he]; simp [ha])

/-- No linear combination with coefficients outside `K` is used in
this change of coordinates. The number of surviving coordinates can be zero. -/
theorem coordinates (l : Ultrafilter ℕ) (x : ℕ → d → K) :
    ∃ (e : Type) (_ : Fintype e) (j : e → d) (a : d → e → K),
      Function.Injective j ∧ Escapes K (fun n k => x n (j k)) l.toFilter ∧
      ∀ᶠ n in l.toFilter, ∀ i, ∑ k, a i k * x n (j k) = x n i := by
  let g := Germ.coeRingHom (R := K) l.toFilter
  let v : d → Germ l.toFilter K := fun i => g fun n => x n i
  obtain ⟨e, j, hj, hs, hli⟩ := exists_linearIndependent' K v
  let : Fintype e := Fintype.ofInjective j hj
  have ha (i : d) : ∃ c : e → K, ∑ k, c k • v (j k) = v i := by
    apply (Submodule.mem_span_range_iff_exists_fun K (v := v ∘ j)).mp
    rw [hs]
    exact Submodule.subset_span (Set.mem_range_self _)
  choose a ha using ha
  refine ⟨e, inferInstance, j, a, hj, escape_germs _ hli, eventually_all.mpr fun i => ?_⟩
  have he : g (∑ k, a i k • (fun n => x n (j k))) = g (fun n => x n i) := by
    rw [map_sum]
    exact ha i
  filter_upwards [Germ.coe_eq.mp he] with n hn
  simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hn

end TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.GermCoordinates
