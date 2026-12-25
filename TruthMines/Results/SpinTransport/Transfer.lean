module

public import TruthMines.Results.SpinTransport.Fluctuation
public import TruthMines.Results.SpinTransport.Rotation
public import TruthMines.Results.SpinTransport.Bulk
public import TruthMines.Results.SpinTransport.Profile

/-!
# Passing the fluctuation bound to the bulk

Time and profile indices may vary with volume. At fixed scale there are only
finitely many possibilities relative to the window. Thus the limit satisfies
the same lower bound, with a weak inequality.
-/

open Filter Topology Matrix Finset
@[expose] public noncomputable section
namespace TruthMines.Results.SpinTransport
open Axis

/-- Spin variance of the change of a box profile in the infinite chain. -/
def variance (t : ℝ) (k l : ℕ) := 2 * (weight k l 0 - evaluate k l (bulk t))

variable {t : ℝ} {n p k l : ℕ}

private lemma finite_variance (a : Axis) (h : p+k+l < n) (t : ℝ) :
    size (step (generator n) t (box n a p k l))^2 =
      2 * (weight k l 0 - evaluate k l (fun i j => corr n z t (p+i) (p+j))) := by
  let X := box n a p k l
  have he : pair (flow (generator n) t X) X =
      evaluate k l (fun i j => corr n z t (p+i) (p+j)) := by
    simp only [X, box, block, flow_sum, pair_sum_l]
    simp only [pair_sum_r, evaluate]
    refine sum_congr rfl fun i _ => sum_congr rfl fun u _ =>
      sum_congr rfl fun j _ => sum_congr rfl fun v _ => ?_
    simpa only [corr, Nat.add_assoc] using corr_z n a t (p+i+u+1) (p+j+v+1)
  have he' : pair X X = weight k l 0 := static_pair a h 0
  change size (flow (generator n) t X - X)^2 = _
  rw [size_sq, pair_sub_l, pair_sub_r, pair_sub_r, pair_flow (generator_adj n),
    pair_swap X (flow _ _ _), he, he']
  ring

theorem variance_limit (ht : 0 ≤ t) (p k l : ℕ) (a : Axis) :
    Tendsto (fun N : ℕ => size (step (generator (3*N)) t (box (3*N) a (N+p) k l))^2)
      atTop (𝓝 (variance t k l)) := by
  have he : Tendsto (fun N : ℕ =>
      evaluate k l (fun i j => corr (3*N) z t (N+p+i) (N+p+j))) atTop
      (𝓝 (evaluate k l (bulk t))) := by
    unfold evaluate
    refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun u _ =>
      tendsto_finsetSum _ fun j _ => tendsto_finsetSum _ fun v _ => ?_
    simp only [Nat.add_assoc _ p]
    rw [← bulk_translate ht p (i+u+1) (j+v+1)]
    exact bulk_limit ht _ _
  apply ((he.const_sub _).const_mul 2).congr'
  filter_upwards [eventually_ge_atTop (p+k+l+1)] with N hN
  exact (finite_variance a (by omega : N+p+k+l < 3*N) t).symm

theorem variance_block (ht : 0 < t) (k : ℕ) :
    0 ≤ variance t k 1 ∧ variance t k 1 ≤ 16*t^2 := by
  have he := variance_limit ht.le 0 k 1 z
  refine ⟨ge_of_tendsto he (.of_forall fun _ => sq_nonneg _), le_of_tendsto he ?_⟩
  filter_upwards [eventually_ge_atTop (k+2)] with N hN
  refine (pow_le_pow_left₀ (size_nn _) (box_step_size z
    (by omega : N+0+k+1 < 3*N) ht) 2).trans_eq ?_
  rw [Nat.cast_one, Real.sqrt_one]
  ring

private lemma all_axes {P : Axis → ℕ → Prop} (h : ∀ a, ∀ᶠ N in atTop, P a N) :
    ∀ᶠ N in atTop, ∀ a, P a N := by
  filter_upwards [h x,h y,h z] with N hx hy hz
  rintro (_|_|_) <;> assumption

theorem bulk_fast {r : ℕ} (hr : 100 ≤ r) :
    ∃ j k l : ℕ, j ≤ 10*r ∧ (gain r)^2 < 16*2^j ∧ 0 < l ∧
      (gain r)^2 * 2^j * l ≤ variance (2^j) k l := by
  by_contra! h
  let W := 6*((2^r)^12)
  have hev : ∀ᶠ N : ℕ in atTop, ∀ j ∈ range (10*r+1), ∀ p ∈ range (W+1),
      ∀ k ∈ range (W+1), ∀ l ∈ range (W+1), ∀ a : Axis,
      (gain r)^2 < 16*2^j → 0 < l →
      size (step (generator (3*N)) (2^j) (box (3*N) a (N+p) k l))^2 <
        (gain r)^2 * 2^j * l := by
    refine (eventually_all_finset _).mpr fun j hj => (eventually_all_finset _).mpr fun p _ =>
      (eventually_all_finset _).mpr fun k _ => (eventually_all_finset _).mpr fun l _ =>
        all_axes fun a => ?_
    by_cases h' : (gain r)^2 < 16*2^j ∧ 0 < l
    · have he := h j k l (Nat.le_of_lt_succ (mem_range.mp hj)) h'.1 h'.2
      filter_upwards [(variance_limit (by positivity) p k l a).eventually_lt_const he]
        with N hN
      exact fun _ _ => hN
    · exact .of_forall fun N h₁ h₂ => False.elim (h' ⟨h₁,h₂⟩)
  obtain ⟨N,hN,hu⟩ := (hev.and (eventually_ge_atTop (W+1))).exists
  obtain ⟨j,a,q,k,l,hj,hj',hq,hk,hl,hf⟩ := fast_box hr
    (by change N+W < 3*N; omega : N+6*((2^r)^12) < 3*N)
  change q+k+l ≤ N+W at hk
  specialize hN j (mem_range.mpr (by omega)) (q-N) (mem_range.mpr (by omega))
    k (mem_range.mpr (by omega)) l (mem_range.mpr (by omega)) a hj' hl
  rw [Nat.add_sub_of_le hq] at hN
  exact (not_lt_of_ge hN.le) hf

end TruthMines.Results.SpinTransport
