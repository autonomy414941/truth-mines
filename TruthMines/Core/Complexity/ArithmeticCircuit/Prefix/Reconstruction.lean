module

public import TruthMines.Core.Complexity.ArithmeticCircuit.Prefix.Construction

/-!
# Reinstating the skipped ports after an adjacent-pair scan

The last port is passed through, so its sharp deadline is not lost when
the other missing odd positions spend a gate. We use the actual list
lengths instead of padding a non-power-of-two input.
-/

@[expose] public section
set_option autoImplicit false
namespace TruthMines.Core.Complexity.DivisionFree.Prefix
open Brent

variable {K V : Type*} [CommRing K] {m : ℕ} {D : CircuitDag K V m}

/-- The two sets of real bridge multiplications in the relaxed mode have
exactly this size, for both parities and including width two. -/
theorem pair_sum (n : ℕ) (hn : 2≤n) :
    n/2+(n/2-1)=pairWork n := by
  unfold pairWork
  split <;> omega

theorem relaxedJoin {X : List (LiveWire D)} {w U T : ℕ}
    (hN : 2≤X.length) (hX : By (tick D) X U) (hUT : U+1≤T)
    (P : Layer D (pairRequests X) (U+1)) (r : Run P.ext.dag P.out w T T) :
    Nonempty (Run D X (w+pairWork X.length) (T+1) T) := by
  let Z := (X.map P.ext.keep).map r.ext.keep
  have zlen : Z.length=X.length := by simp [Z]
  have zpos : Z≠[] := by intro e; rw [e] at zlen; simp at zlen; omega
  have ztime : By (tick r.ext.dag) Z T :=
    (By.keep r.ext (By.keep P.ext hX)).mono (by omega)
  have plen : P.out.length=(X.length+1)/2 := by
    simpa only [List.length_map,pair_length] using congrArg List.length P.words
  have rlen : r.out.length=(Z.length+1)/2 := by rw [r.length,plen,zlen]
  let qs := fillRequests none Z r.out
  have btime : By (Request.read (tick r.ext.dag) clockStep) qs (T+1) :=
    fill_clock _ _ _ _ _ ztime r.ready (by simp)
  obtain ⟨B⟩ := makeLayer qs (T+1) btime
  have costB : (qs.map Request.cost).sum=X.length/2-1 := by
    simpa only [Option.isSome_none,Bool.false_eq_true,ite_false,zlen] using
      fill_cost Z r.out none rlen
  have work : (((pairRequests X).map Request.cost).sum+w)+(qs.map Request.cost).sum =
      w+pairWork X.length := by
    have first := pair_cost X
    have total := pair_sum X.length hN
    omega
  let E := ((P.ext.follow r.ext).follow B.ext).relax work.le (u:=T+1) (by omega)
  have ordered : r.out.map (wval r.ext.dag) =
      scanFrom (initialWord (wval r.ext.dag) none)
        ((pairRequests Z).map (Request.read (wval r.ext.dag) (·++·))) := by
    dsimp only [Z]
    rw [pair_keep_words,pair_keep_words,← P.words]
    exact r.values
  have vals := fill_words (wval r.ext.dag) Z r.out none ordered
  refine ⟨⟨E,B.out,?_,B.ready,?_⟩⟩
  · change B.out.map (wval B.ext.dag) = _
    rw [B.words]
    change (fillRequests none Z r.out).map _ = _
    rw [vals]
    dsimp only [Z]
    rw [map_keep_word,map_keep_word]
    rfl
  · intro z hz
    have hcl := congrArg List.getLast? B.clocks
    change B.out.getLast? = some z at hz
    rw [List.getLast?_map,List.getLast?_map,hz] at hcl
    have lastQ := fill_last Z r.out none rlen zpos
    change qs.getLast? = _ at lastQ
    rw [lastQ] at hcl
    cases hv : r.out.getLast? with
    | none => rw [hv] at hcl; contradiction
    | some v =>
      rw [hv] at hcl
      have he : tick B.ext.dag z=tick r.ext.dag v := Option.some.inj hcl
      exact he ▸ r.lastReady v hv

end TruthMines.Core.Complexity.DivisionFree.Prefix
