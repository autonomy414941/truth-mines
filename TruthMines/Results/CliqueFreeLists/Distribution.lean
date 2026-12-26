module

public import TruthMines.Results.CliqueFreeLists.Spread

/-!
# A uniform pair estimate from sublinear fractional coloring
-/

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace TruthMines.Results.CliqueFreeLists

universe u v

variable {V : Type u}

open CliqueFreeFractional

variable {G : SimpleGraph V} {S T U : Finset V} {x y z : V} {d r m : ℕ} {a b s : ℝ} {f : V → ℕ}

private theorem subset_law {p : ℝ} (h : Achieves G U (fun _ => p)) (u : U ⊆ T) (t : T ⊆ S) :
    ∃ K : Law (Independent G S), (∀ y, p * hit y U ≤ K.E (hit y)) ∧
      ∀ A, K.E (allIn A) ≤ allIn A T := by
  obtain ⟨L,ok⟩ := h
  refine ⟨L.map id (fun _ hi => ⟨(hi.1.trans u).trans t,hi.2⟩),?_,?_⟩
  · intro y
    by_cases hy : y ∈ U
    · rw [hit,ite_eq_left hy,mul_one]
      exact ok y hy
    rw [hit,ite_eq_right hy,mul_zero]
    exact L.nn fun _ _ => hit_nn _ _
  intro A
  refine le_trans (L.mono ?_) (L.const (allIn A T)).le
  intro I hi
  change allIn A I ≤ allIn A T
  unfold allIn
  split
  next sub => rw [ite_eq_left ((sub.trans hi.1).trans u)]
  split <;> norm_num

/-- Thin to expected predecessor count m, enforce the bound 2m, then
sample from a fractional coloring on that smaller graph. -/
theorem spread_of_scale (hm : 0 < m) (md : m ≤ d) (hb : 0 < b)
    (bound : Bound G f S d)
    (solve : ∀ U ⊆ S, Bound G f U (2*m) → Achieves G U (fun _ => 8*b/m)) :
    ∃ L : Law (Independent G S), Spread S d m b L := by
  have hd := hm.trans_le md
  obtain ⟨M,thin⟩ := simple_sample (⊤ : SimpleGraph V) S (p := (m:ℝ)/d) (by positivity)
    ((div_le_one (by positivity)).mpr (by exact_mod_cast md))
  have step (T : Finset V) : ∃ K : Law (Independent G S), T ⊆ S →
      (∀ y, 8*b/m * hit y (keep G f m T) ≤ K.E (hit y)) ∧
      ∀ A, K.E (allIn A) ≤ allIn A T := by
    by_cases sub : T ⊆ S
    · have h : keep G f m T ⊆ T := filter_subset _ _
      obtain ⟨K,lo,hi⟩ := subset_law (solve _ (h.trans sub) (keep_bound G f m T)) h sub
      exact ⟨K,fun _ => ⟨lo,hi⟩⟩
    exact ⟨Law.point ∅ (Independent.empty G S),fun h => (sub h).elim⟩
  choose K ok using step
  have upper (A : Finset V) : (M.bind K).E (allIn A) ≤ M.E (allIn A) :=
    M.mono fun T h => (ok T h).2 A
  refine ⟨M.bind K,?_,?_,?_⟩
  · intro x hx
    refine le_trans ?_ (M.mono (fun T h => (ok T h).1 x))
    rw [M.mul]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (keep_avg thin bound hm hd hx) (by positivity))
    apply le_of_eq
    field_simp
    ring
  · intro x hx
    simpa only [allIn_one,thin.single x hx] using upper {x}
  exact fun _ hx _ hy ne => (upper _).trans (top_pair thin hx hy ne)

/-- All constants are uniform over graphs and orders. -/
theorem spread (hr : 3 ≤ r) (hb : 0 < b) :
    ∃ m : ℕ, 0 < m ∧ ∀ d ≥ m, ∀ {V : Type u} {G : SimpleGraph V} {f : V → ℕ}
      {S : Finset V}, Strict G f S → Avoids G S r → Bound G f S d →
      ∃ L : Law (Independent G S), Spread S d m b L := by
  obtain ⟨n,h⟩ := sublinear.{u} r hr (16*b) (by positivity)
  let m := n+1
  have hm : 0 < m := Nat.succ_pos _
  refine ⟨m,hm,?_⟩
  intro d hd V G f S strict free bound
  apply spread_of_scale hm hd hb bound
  intro U sub small
  have he : 8*b/(m:ℝ) = 16*b/↑(2*m) := by push_cast; field_simp; ring
  rw [he]
  exact h _ (by unfold m; omega) (strict.restrict sub) (free.restrict sub) small

end TruthMines.Results.CliqueFreeLists
