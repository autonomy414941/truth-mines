module

public import TruthMines.Results.Martin.Simulate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
/-! # Minimization on a finite oracle with unresolved calls -/

@[expose] public noncomputable section

open scoped Classical ENNReal NNReal
open Set Filter Topology MeasureTheory
namespace TruthMines.Results.Martin


def seek (l : List (Option ℕ)) : Option ℕ :=
  l.foldr (fun a b => a.bind fun i => if i = 0 then some 0 else b.map Nat.succ) none

theorem seek_pr : Primrec seek := by
  let f (z : Option ℕ × Option ℕ) :=
    z.1.bind fun i => if i = 0 then some 0 else z.2.map Nat.succ
  have hf : Primrec f := by
    refine Primrec.option_bind Primrec.fst ?_
    apply Primrec₂.uncurry.mp
    exact Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.const 0)) (Primrec.const (some 0))
      (Primrec.option_map (Primrec.snd.comp Primrec.fst) (Primrec.succ.comp₂ Primrec₂.right))
  exact Primrec.list_foldr Primrec.id (Primrec.const none) (h:=fun _ => f) (hf.comp₂ Primrec₂.right)

theorem seek_spec (l : List (Option ℕ)) (k : ℕ) :
    seek l = some k ↔ l[k]? = some (some 0) ∧
      ∀ j < k, ∃ a : ℕ, a ≠ 0 ∧ l[j]? = some (some a) := by
  induction l generalizing k with
  | nil => simp [seek]
  | cons a l ih =>
    have he : seek (a :: l) =
        a.bind fun i => if i = 0 then some 0 else (seek l).map Nat.succ := rfl
    rw [he]
    cases k with
    | zero =>
      rcases a with _|(_|_) <;> simp
    | succ k =>
      rw [List.getElem?_cons_succ]
      simp only [Option.bind_eq_some_iff]
      constructor
      · rintro ⟨i,rfl,hi⟩
        split at hi
        next => simp at hi
        next hn =>
          have hv : seek l = some k := by simpa using hi
          obtain ⟨hk,hl⟩ := (ih k).mp hv
          refine ⟨hk,?_⟩
          rintro (_|j) hj
          · exact ⟨i,hn,rfl⟩
          · exact hl j (Nat.lt_of_succ_lt_succ hj)
      · rintro ⟨hk,hl⟩
        obtain ⟨i,hn,h₀⟩ := hl 0 (Nat.zero_lt_succ _)
        have hv : seek l = some k := (ih k).mpr
          ⟨hk,fun j hj => hl (j+1) (Nat.succ_lt_succ hj)⟩
        exact ⟨i,Option.some.inj h₀,by simp [hn,hv]⟩

def trials (p : Tape → ℕ → Option ℕ) (w : Tape) (i : ℕ) :=
  (List.range w.length).map fun j => p w (Nat.pair i j)

theorem trials_pr {p : Tape → ℕ → Option ℕ} (hp : Primrec₂ p) :
    Primrec₂ (trials p) :=
  (Primrec.list_map (Primrec.list_range.comp (Primrec.list_length.comp Primrec.fst))
    (hp.comp₂ (Primrec.fst.comp₂ Primrec₂.left)
      (Primrec₂.natPair.comp₂ (Primrec.snd.comp₂ Primrec₂.left) Primrec₂.right))).to₂

theorem trial_eq {p : Tape → ℕ → Option ℕ} {w : Tape} {i j a : ℕ} :
    (trials p w i)[j]? = some (some a) ↔ j < w.length ∧ p w (Nat.pair i j) = some a := by
  by_cases h : j < w.length <;> simp [trials,h]

theorem Sim.rfind {x : X} {f : ℕ →. ℕ} (hf : Sim x f) :
    Sim x (fun i => Nat.rfind fun n => (fun m => decide (m = 0)) <$> f (Nat.pair i n)) := by
  obtain ⟨p,hp,ha⟩ := hf
  refine ⟨fun w i => seek (trials p w i),seek_pr.comp₂ (trials_pr hp),?_⟩
  intro i
  constructor
  · intro n k hk
    obtain ⟨hk,hl⟩ := (seek_spec _ _).mp hk
    apply Nat.mem_rfind.mpr
    constructor
    · exact (Part.mem_map_iff _).mpr ⟨0,(ha _).sound n _ (trial_eq.mp hk).2,rfl⟩
    · intro j hj
      obtain ⟨a,hn,hj⟩ := hl j hj
      exact (Part.mem_map_iff _).mpr ⟨a,(ha _).sound n _ (trial_eq.mp hj).2,by simp [hn]⟩
  · intro k hk
    obtain ⟨hk,hl⟩ := Nat.mem_rfind.mp hk
    obtain ⟨a,ha',he⟩ := (Part.mem_map_iff _).mp hk
    have hz : a = 0 := by simpa using he
    subst a
    have hh : ∀ᶠ n in atTop, ∀ j : Fin k, ∃ a, a ≠ 0 ∧
        p (read x n) (Nat.pair i j) = some a := by
      apply eventually_all.mpr
      intro j
      obtain ⟨a,hj,he⟩ := (Part.mem_map_iff _).mp (hl j.isLt)
      filter_upwards [(ha _).complete _ hj] with n hn
      exact ⟨a,by simpa using he,hn⟩
    filter_upwards [hh,(ha _).complete _ ha',eventually_gt_atTop k] with n hn hv hnk
    refine (seek_spec _ k).mpr ⟨trial_eq.mpr ⟨by simpa,hv⟩,?_⟩
    intro j hj
    obtain ⟨a,hs,hj'⟩ := hn ⟨j,hj⟩
    exact ⟨a,hs,trial_eq.mpr ⟨by simpa using hj.trans hnk,hj'⟩⟩

end TruthMines.Results.Martin
