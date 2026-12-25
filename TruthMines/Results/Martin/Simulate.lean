module

public import TruthMines.Results.Martin.RelativeRecursion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
/-! # Finite simulations of partial oracle computations -/

@[expose] public noncomputable section

open scoped Classical ENNReal NNReal
open Set Filter Topology MeasureTheory Computability
namespace TruthMines.Results.Martin


/-- A finite oracle computation can abstain on a short input. It never gives
an erroneous answer, and any defined value is eventually returned. -/
structure Simulates (a : ℕ → Option ℕ) (u : Part ℕ) : Prop where
  sound : ∀ n k, a n = some k → k ∈ u
  complete : ∀ k ∈ u, ∀ᶠ n in atTop, a n = some k

theorem Simulates.pure (k : ℕ) : Simulates (fun _ => some k) (Part.some k) :=
  ⟨fun _ _ h => Part.mem_some_iff.mpr (Option.some.inj h.symm),
    fun _ h => Eventually.of_forall fun _ => congrArg some (Part.mem_some_iff.mp h).symm⟩

theorem Simulates.bind {a : ℕ → Option ℕ} {u : Part ℕ} (h : Simulates a u)
    {b : ℕ → ℕ → Option ℕ} {v : ℕ → Part ℕ} (hb : ∀ j, Simulates (fun n => b n j) (v j)) :
    Simulates (fun n => (a n).bind (b n)) (u.bind v) := by
  constructor
  · intro n k hk
    obtain ⟨j,hj,hk⟩ := Option.bind_eq_some_iff.mp hk
    exact Part.mem_bind_iff.mpr ⟨j,h.sound n j hj,(hb j).sound n k hk⟩
  · intro k hk
    obtain ⟨j,hj,hk⟩ := Part.mem_bind_iff.mp hk
    filter_upwards [h.complete j hj,(hb j).complete k hk] with n hn hm
    simp [hn,hm]

def Sim (x : X) (f : ℕ →. ℕ) :=
  ∃ p : Tape → ℕ → Option ℕ, Primrec₂ p ∧
    ∀ i, Simulates (fun n => p (read x n) i) (f i)

variable {x : X} {f g : ℕ →. ℕ}

theorem Sim.pr {u : ℕ → ℕ} (hu : Primrec u) : Sim x (fun i => Part.some (u i)) :=
  ⟨fun _ i => some (u i),(Primrec.option_some.comp (hu.comp Primrec.snd)).to₂,
    fun _ => Simulates.pure _⟩

theorem Sim.oracle (x : X) : Sim x (Martin.oracle x) := by
  let p (w : Tape) (i : ℕ) := w[i]?.map pack
  have hp : Primrec₂ p := (Primrec.option_map
    (Primrec.list_getElem?.comp Primrec.fst Primrec.snd) (pack_pr.comp₂ Primrec₂.right)).to₂
  refine ⟨p,hp,?_⟩
  intro i
  constructor
  · intro n k hk
    by_cases hn : i < n
    · simp [p,read,hn] at hk
      exact Part.mem_some_iff.mpr hk.symm
    · simp [p,read,hn] at hk
  · intro k hk
    have he : k = digits x i := Part.mem_some_iff.mp hk
    filter_upwards [eventually_gt_atTop i] with n hn
    simp [he,p,read,hn,digits]

theorem Sim.comp (hf : Sim x f) (hg : Sim x g) : Sim x (fun n => g n >>= f) := by
  obtain ⟨p,hp,ha⟩ := hf
  obtain ⟨q,hq,hb⟩ := hg
  refine ⟨fun w n => (q w n).bind (p w),?_,?_⟩
  · exact (Primrec.option_bind (hq.comp Primrec.fst Primrec.snd)
      (hp.comp₂ (Primrec.fst.comp₂ Primrec₂.left) Primrec₂.right)).to₂
  · exact fun i => (hb i).bind (b:=fun n => p (read x n)) ha

theorem Sim.pair (hf : Sim x f) (hg : Sim x g) :
    Sim x (fun n => Nat.pair <$> f n <*> g n) := by
  obtain ⟨p,hp,ha⟩ := hf
  obtain ⟨q,hq,hb⟩ := hg
  let r (w : Tape) (i : ℕ) := (p w i).bind fun j => (q w i).bind fun l => some (Nat.pair j l)
  have hr : Primrec₂ r := by
    apply Primrec₂.uncurry.mp
    refine Primrec.option_bind (hp.comp Primrec.fst Primrec.snd) ?_
    apply Primrec₂.uncurry.mp
    refine Primrec.option_bind (hq.comp (Primrec.fst.comp Primrec.fst)
      (Primrec.snd.comp Primrec.fst)) ?_
    exact Primrec.option_some.comp₂ (Primrec₂.natPair.comp₂
      (Primrec.snd.comp₂ Primrec₂.left) Primrec₂.right)
  refine ⟨r,hr,?_⟩
  intro i
  have he : Nat.pair <$> f i <*> g i =
      (f i).bind fun j => (g i).bind fun l => Part.some (Nat.pair j l) := by
    simp only [seq_eq_bind_map,Part.bind_eq_bind,Part.map_eq_map,Part.bind_some_eq_map]
    ext n
    simp [Part.mem_bind_iff,Part.mem_map_iff]
  change Simulates _ (Nat.pair <$> f i <*> g i)
  rw [he]
  refine (ha i).bind (b:=fun n j => (q (read x n) i).bind fun l => some (Nat.pair j l)) ?_
  intro j
  exact (hb i).bind (b:=fun _ l => some (Nat.pair j l)) (fun l => Simulates.pure _)

end TruthMines.Results.Martin
