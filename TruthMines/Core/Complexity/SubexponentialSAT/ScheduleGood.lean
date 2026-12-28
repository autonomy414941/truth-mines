module

public import TruthMines.Core.Complexity.SubexponentialSAT.LabelCompute

/-! The exact integer acceptability tests for schedule words. The
probabilistic existence theorem guarantees an accepted word; every
accepted word, not only the existentially chosen witness, satisfies
the uniform counting-rate bounds. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT

open Finset Sparsification GroupLabel
open scoped Classical

def copyBudget (Q g m : ℕ) : ℕ := (2*m)/(g*g)^Q+1

def scheduleGood {d k Q g : ℕ} (hd : 0<d) (hg : 0<g) (G : ClauseFamily (Fin d×Bool))
    (vs : Fin d→Fin Q→Fin g) (es : Fin ((clauseBase (2*d))^k)→Fin Q→Fin g) (b : ℕ) : Prop :=
  (∀ a,bucketPrefix (rectActive (k:=k) G) (rectLabel hd hg vs es) ((clauseBase (2*d))^k*(2*d)) a≤b) ∧
  ∀ a,bucketPrefix (fun _ : Fin (Q*d) => true) (groupCode hd vs) (Q*d) a*g≤2*d

theorem addressedGroup_surjective {Q g : ℕ} (a : Fin (Q*g)) :
    ∃ t : Fin Q,∃ b : Fin g,addressedGroup t b=a := by
  let u := finProdFinEquiv.symm a
  refine ⟨u.1,u.2,?_⟩
  rw [← finProdFinEquiv.apply_symm_apply a]
  apply Fin.ext
  change u.1.val*g+u.2.val=u.2.val+g*u.1.val
  ring

theorem copyBudget_bound {Q g m : ℕ} (_hg : 0<g) (hm : (g*g)^Q≤m) :
    copyBudget Q g m*(g*g)^Q≤3*m := by
  have h := Nat.div_mul_le_self (2*m) ((g*g)^Q)
  unfold copyBudget
  rw [Nat.add_mul,one_mul]
  omega

theorem copyBudget_upper {Q g m c : ℕ} (hg : 0<g) (hc : c*(g*g)^Q≤2*m) :
    c≤copyBudget Q g m := by
  have hp : 0<(g*g)^Q := by positivity
  exact ((Nat.le_div_iff_mul_le hp).mpr hc).trans (Nat.le_succ _)

theorem exists_good_seed_word {d k Q s dv de kv ke : ℕ} (hd : 0<d) (hQ : 0<Q)
    (G : ClauseFamily (Fin d×Bool)) (hw : ∀ c∈G,c.card≤k)
    (hDv : d≤2^dv) (hDe : (clauseBase (2*d))^k≤2^de)
    (hv : ∀ v,(univ.filter fun i : LiteralIndex G => (familyIncidences G).variableOf i=v).card≤kv)
    (he : ∀ e,(univ.filter fun i : LiteralIndex G => (familyIncidences G).clauseOf i=e).card≤ke)
    (hM : (kv+ke+1)*((2^s*2^s)^Q)^2≤Fintype.card (LiteralIndex G))
    (hN : (kv+ke+1)*Q*(2^s)^2≤d) :
    ∃ xs∈validRadixWords 2 (seedPairLength Q s dv de) (seedPairLength Q s dv de),
      let z := readSeedPair Q s dv de xs
      let vs := fun i => explicitColorSchedule z.1 (nativeCode d dv hDv i)
      let es := fun i => explicitColorSchedule z.2 (nativeCode ((clauseBase (2*d))^k) de hDe i)
      scheduleGood hd (show 0<2^s by positivity) G vs es (copyBudget Q (2^s) (Fintype.card (LiteralIndex G))) := by
  let g := 2^s
  let m := Fintype.card (LiteralIndex G)
  let D := (g*g)^Q
  have hg : 0<g := by dsimp [g]; positivity
  have hD : 0<D := by dsimp [D]; positivity
  have hMpos : 0<m := by
    have hPos : 0<(kv+ke+1)*D^2 := by positivity
    exact hPos.trans_le hM
  obtain ⟨z,hz,hGroup⟩ := exists_balanced_explicit_schedules hQ hMpos (by simpa using hd)
    (nativeCode d dv hDv) ((factorCode G hw).trans (nativeCode ((clauseBase (2*d))^k) de hDe))
    (familyIncidences G).variableOf (familyIncidences G).clauseOf hv he (by simpa using hM) (by simpa using hN)
  refine ⟨seedPairWord z,seedPairWord_mem z,?_⟩
  dsimp only
  rw [readSeedPair_word]
  let vs := fun i => explicitColorSchedule z.1 (nativeCode d dv hDv i)
  let es := fun i => explicitColorSchedule z.2 (nativeCode ((clauseBase (2*d))^k) de hDe i)
  change scheduleGood hd hg G vs es (copyBudget Q g m)
  refine ⟨?_,?_⟩
  · intro a
    exact copyBudget_upper hg (rectBucket_balanced hd hg G hw vs es hz a)
  · intro a
    obtain ⟨t,b,rfl⟩ := addressedGroup_surjective a
    rw [←groupCard_eq hd hg vs t b,Fintype.card_subtype]
    have hh := hGroup t b
    rw [bucketSize_eq_card] at hh
    have hReal : (0:ℝ)<(2:ℝ)^s := by positivity
    have h' := (le_div_iff₀ hReal).mp hh
    simp only [Fintype.card_fin] at h'
    exact_mod_cast h'

end TruthMines.Core.Complexity.SubexponentialSAT
