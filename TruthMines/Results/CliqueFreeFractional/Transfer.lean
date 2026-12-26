module

public import TruthMines.Results.CliqueFreeFractional.SmallerClique
public import TruthMines.Results.CliqueFreeFractional.Potential

/-!
# Transferring fractional colorings between degree scales
-/

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace TruthMines.Results.CliqueFreeFractional

universe u

variable {V : Type u}

variable {G : SimpleGraph V} {S T U : Finset V} {x y z : V} {d r : ℕ} {p : ℝ}
variable {f : V → ℕ} {a c : ℝ} {m : ℕ}

variable {q : ℝ} {L : Law (Inside S)}

/-- First sample T, then draw an independent set in T at scale m. -/
theorem Trial.color (t : Trial G f S ((m:ℝ)/d) q L)
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hd : 0 < d) (hm : 0 < m)
    (solve : ∀ T ⊆ S, Achieves G T (target G f T a m c)) :
    Achieves G S (target G f S a d (c-q*d)) := by
  have step (T : Finset V) : ∃ K : Law (Independent G S),
      T ⊆ S → ∀ y, hit y T * target G f T a m c y ≤ K.E (hit y) := by
    by_cases sub : T ⊆ S
    · obtain ⟨M,ok⟩ := solve T sub
      refine ⟨M.map id (fun _ hi => ⟨hi.1.trans sub,hi.2⟩), fun _ y => ?_⟩
      by_cases hy : y ∈ T
      · rw [hit,ite_eq_left hy,one_mul]
        exact ok y hy
      rw [hit,ite_eq_right hy,zero_mul]
      exact M.nn fun _ _ => hit_nn _ _
    exact ⟨Law.point ∅ (Independent.empty G S), fun h => (sub h).elim⟩
  choose K ok using step
  exact ⟨L.bind K, fun y hy => (t.transfer ha hc hd hm hy).trans
    (L.mono fun T hT => ok T hT y)⟩

/-- Uniform guarantee at one scale, without any restriction on the
size of the predecessor sets. -/
def AtScale (r : ℕ) (a : ℝ) (d : ℕ) (c : ℝ) : Prop :=
  ∀ {V : Type u} {G : SimpleGraph V} {f : V → ℕ} {S : Finset V},
    Strict G f S → Avoids G S r → Achieves G S (target G f S a d c)

theorem AtScale.enlarge (h : AtScale.{u} r a m c) (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hm : 0 < m) (le : m ≤ d) : AtScale.{u} r a d c := by
  intro V G f S strict free
  have hd := hm.trans_le le
  obtain ⟨L,t⟩ := ordinary_trial G f S (p := (m:ℝ)/d) (by positivity)
    ((div_le_one (by positivity)).mpr (by exact_mod_cast le))
  have sol := t.color ha hc hd hm (fun _ s => h (strict.restrict s) (free.restrict s))
  simpa only [zero_mul,sub_zero] using sol

/-- A fixed improvement, no matter how large the previous scale m
has grown. -/
theorem AtScale.improve (h : AtScale.{u} (r+1) a m (c+1/6))
    (hr : 2 ≤ r) (ih : Sublinear.{u} r) (ha : 0 ≤ a) (hc : 0 ≤ c) (hm : 0 < m) :
    ∃ d : ℕ, 0 < d ∧ AtScale.{u} (r+1) a d c := by
  obtain ⟨n,trial⟩ := improved_trial hr ih hm
  let d := n+1
  have hd : 0 < d := Nat.succ_pos _
  refine ⟨d,hd,?_⟩
  intro V G f S strict free
  apply truncate ha hc hd
  intro T sub size
  have st := strict.restrict sub
  have fr := free.restrict sub
  obtain ⟨L,t⟩ := trial d (Nat.le_succ _) st fr size
  have sol := t.color ha (show 0 ≤ c+1/6 by positivity) hd hm
    (fun _ s => h (st.restrict s) (fr.restrict s))
  have eq : c+1/6 - 1/(6*(d:ℝ)) * d = c := by field_simp; ring
  rwa [eq] at sol

end TruthMines.Results.CliqueFreeFractional
