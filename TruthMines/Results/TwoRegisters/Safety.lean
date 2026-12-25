module

public import TruthMines.Results.TwoRegisters.Silence
public import Mathlib.Data.Finset.Max

/-!
# Safety at every finite prefix
-/

@[expose] public section

namespace TruthMines.Results.TwoRegisters

namespace Exec

variable {D : Type} [Inhabited D] {E : Exec D} {t u : ℕ} {i : Name}

theorem stop_back (h : E.op i (t+1) = .stopped) (e : E.rd i (t+1) = E.rd i t) :
    E.op i t = .stopped := by
  by_cases hs : E.schedule t = some i
  · have g := visit hs
    unfold op at h ⊢
    unfold rd at e
    generalize E.loc i (t+1) = y at g h e
    cases g <;> simp_all [Local.atStage,finish,Local.advance]
  unfold op at h
  rw [still hs] at h
  exact h

theorem stop_round (h : E.op i u = .stopped) (le : t ≤ u) (e : E.rd i u = E.rd i t) :
    E.op i t = .stopped := by
  induction u, le using Nat.le_induction with
  | base => exact h
  | succ u hu ih =>
    have g := E.mono i hu
    have g' := E.mono i (show u ≤ u+1 from Nat.le_succ u)
    exact ih (stop_back h (by omega)) (by omega)

theorem stop_gt (h : E.op i t = .stopped) : 1 < E.rd i t := by
  by_contra! e
  have g : E.rd i t = E.rd i 0 := by
    rw [rd_zero]
    have := E.pos i t
    omega
  have := stop_round h t.zero_le g
  rw [op_zero] at this
  contradiction

theorem agreement (all : ∀ i, E.op i t = .stopped)
    (diff : Function.Injective (fun i => E.val i t)) : False := by
  obtain ⟨i,_,hi⟩ := Finset.exists_min_image Finset.univ (fun j => E.rd j t)
    ⟨.red,Finset.mem_univ _⟩
  let r := E.rd i t - 1
  have gt := stop_gt (all i)
  have hr : 0 < r := by omega
  have rounds (s : ℕ) (ps : 0 < s) (le : s ≤ r) : Nonempty (E.Round s) := by
    apply has_round all diff ps
    intro j
    have hj : E.rd i t ≤ E.rd j t := hi j (Finset.mem_univ j)
    omega
  obtain ⟨F⟩ := rounds r hr le_rfl
  have st := stable_to (fun s ps ls => rounds s ps ls.le) hr
  have eq := F.number i
  have time : F.time i < t := by
    by_contra! h
    have := E.mono i h
    omega
  have he := (F.normal i).inc
  exact F.no_decision st i (stop_round (all i) (show F.time i + 1 ≤ t from time) (by omega))

theorem size (E : Exec D) (t : ℕ) : ∃ out : Finset D, out.card ≤ 2 ∧
    ∀ i, E.op i t = .stopped → E.val i t ∈ out := by
  classical
  let T := Finset.univ.filter (fun i => E.op i t = .stopped)
  let f := fun i => E.val i t
  refine ⟨T.image f,?_,fun i hi => Finset.mem_image.mpr
    ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩,rfl⟩⟩
  by_contra! h
  have hv := Finset.card_image_le (s := T) (f := f)
  have hc : T.card ≤ 3 := (Finset.card_le_univ T).trans_eq Name.card
  have he : T.card = (Finset.univ : Finset Name).card := by
    rw [Finset.card_univ,Name.card]
    omega
  have hu := Finset.eq_of_subset_of_card_le (Finset.subset_univ T) he.ge
  have full (i : Name) : i ∈ T := hu.symm ▸ Finset.mem_univ i
  have inj := (Finset.card_image_iff (s := T) (f := f)).mp (by omega)
  exact agreement (E := E) (t := t) (fun i => (Finset.mem_filter.mp (full i)).2)
    (fun i j e => inj (full i) (full j) e)

end Exec

theorem safe (D : Type) [Inhabited D] : (algorithm D).Safe 2 := by
  intro input σ t
  let E : Exec D := ⟨input,σ⟩
  obtain ⟨out,hc,h⟩ := E.size t
  refine ⟨out,hc,?_⟩
  intro i d hd
  obtain ⟨he,hv⟩ := command_done.mp hd
  subst d
  exact ⟨h i he,Exec.valid (E := E) (t := t) (i := i) he⟩

end TruthMines.Results.TwoRegisters
