module

public import TruthMines.Core.Complexity.ArithmeticCircuit.Prefix.Layer

/-!
# Forward prefix networks with a sharp last port

Every intermediate word is carried by a real wire of the one shared gate
array. The two mutually recursive shapes are composable even when external
input wires have already incurred different amounts of delay.
-/

@[expose] public section
set_option autoImplicit false
namespace TruthMines.Core.Complexity.DivisionFree.Prefix
open Brent

variable {K V : Type*} [CommRing K] {m : ℕ} {D : CircuitDag K V m}

/-- A scan available by one general deadline and a potentially sharper
deadline on its final word. All bounds are absolute wire clocks. -/
structure Run (D : CircuitDag K V m) (X : List (LiveWire D)) (w t last : ℕ) where
  ext : Ext D w t
  out : List (LiveWire ext.dag)
  values : out.map (wval ext.dag) = scanFrom [] (X.map (wval D))
  ready : By (tick ext.dag) out t
  lastReady : ∀ z, out.getLast? = some z → tick ext.dag z ≤ last

variable {X : List (LiveWire D)} {w t last : ℕ}

theorem Run.length (r : Run D X w t last) : r.out.length = X.length := by
  simpa using congrArg List.length r.values

theorem Run.finalPort (r : Run D X w t last) (hX : X≠[]) :
    ∃ z : LiveWire r.ext.dag,
      wval r.ext.dag z = (X.map (wval D)).flatten ∧ tick r.ext.dag z ≤ last := by
  have hn : r.out≠[] := by intro h; have e := r.length; simp [h] at e; exact hX (List.length_eq_zero_iff.mp e.symm)
  cases h : r.out.getLast? with
  | none => exact (hn (List.getLast?_eq_none_iff.mp h)).elim
  | some z =>
    refine ⟨z,?_,r.lastReady z h⟩
    have e := congrArg List.getLast? r.values
    have hx : X.map (wval D)≠[] := by simpa using hX
    simpa [List.getLast?_map,h,scanFrom_last _ _ hx] using e

noncomputable def Run.relax {w' t' last'} (r : Run D X w t last) (hw : w≤w') (ht : t≤t')
    (hl : last≤last') : Run D X w' t' last' where
  ext := r.ext.relax hw ht
  out := r.out
  values := r.values
  ready := r.ready.mono ht
  lastReady z hz := (r.lastReady z hz).trans hl

theorem single (x : LiveWire D) (U : ℕ) (hx : tick D x≤U) : Nonempty (Run D [x] 0 U U) := by
  let E := (Ext.ident D).relax le_rfl (Nat.zero_le U)
  refine ⟨⟨E,[x],?_,?_,?_⟩⟩
  · change [wval D x] = [([] : List V) ++ wval D x]; rfl
  · intro v hv
    have he : v=x := List.mem_singleton.mp hv
    cases he; exact hx
  · intro v hv
    have he : x=v := Option.some.inj hv
    cases he; exact hx

/-- Join two independent scans by adding the complete left prefix to each
right output. The later declaration of the right scan does not postpone
its inputs: the lift preserves each earliest real wire clock. -/
theorem tightJoin {L R : List (LiveWire D)} {wl wr U T : ℕ}
    (left : Run D L wl (U+1) U) (nonempty : L≠[])
    (right : Run left.ext.dag (R.map left.ext.keep) wr T T) :
    T≤U → Nonempty (Run D (L++R) (wl+wr+R.length) (U+1) (U+1)) := by
  intro ht
  obtain ⟨a,ha,hta⟩ := left.finalPort nonempty
  let a' := right.ext.keep a
  let qs := right.out.map (Request.prod a')
  have hc : By (Request.read (tick right.ext.dag) clockStep) qs (U+1) := by
    intro q hq
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp (show q∈right.out.map (Request.prod a') from hq)
    change max (tick right.ext.dag (right.ext.keep a)) (tick right.ext.dag v)+1≤_
    rw [keep_tick]
    exact Nat.succ_le_succ (max_le hta ((right.ready v hv).trans ht))
  obtain ⟨B⟩ := makeLayer qs (U+1) hc
  have costEq : (qs.map Request.cost).sum = R.length := by
    simpa [qs,List.map_map,Function.comp_def,Request.cost] using
      (show right.out.length=R.length by simpa using right.length)
  let E := ((left.ext.follow right.ext).follow B.ext).relax
    (s:=wl+wr+R.length) (by rw [costEq]) (u:=U+1) (by omega)
  let keepL := left.out.map right.ext.keep |>.map B.ext.keep
  have lv : keepL.map (wval B.ext.dag)=scanFrom [] (L.map (wval D)) := by
    dsimp only [keepL]
    rw [map_keep_word,map_keep_word,left.values]
  have rv : B.out.map (wval B.ext.dag) =
      scanFrom ((L.map (wval D)).flatten) (R.map (wval D)) := by
    rw [B.words]
    change (right.out.map (Request.prod a')).map _ = _
    have hright := right.values
    rw [map_keep_word] at hright
    rw [← List.append_nil ((L.map (wval D)).flatten),scanFrom_left]
    rw [← hright]
    simp [List.map_map,Function.comp_def,Request.read,a',ha]
  have hready : By (tick B.ext.dag) (keepL++B.out) (U+1) :=
    By.append (By.keep B.ext (By.keep right.ext left.ready)) B.ready
  refine ⟨⟨E,keepL++B.out,?_,hready,?_⟩⟩
  · change (keepL++B.out).map (wval B.ext.dag) = _
    rw [List.map_append,lv,rv,List.map_append,scanFrom_append]
    simp
  · intro z hz
    exact hready z (List.mem_of_getLast? hz)

end TruthMines.Core.Complexity.DivisionFree.Prefix
