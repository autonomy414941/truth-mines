module

public import TruthMines.Results.WilsonSlabOverlap.Travel
public import TruthMines.Results.WilsonSlabOverlap.LocalOrder

@[expose] public section

noncomputable section

namespace TruthMines.Results.WilsonSlabOverlap

open MeasureTheory TruthMines.Core.MeasureTheory.GaugeTheory

def plane12 : Plane :=
  ⟨1,2,3,by decide,by decide,by decide,by decide,by decide⟩

def plane13 : Plane :=
  ⟨1,3,2,by decide,by decide,by decide,by decide,by decide⟩

variable {n : ℕ} [NeZero n] {b δ p : ℝ}

def signs (u : Pair n) (z : Site n) := color z u

def alignAxis (z y : Site n) (a : Fin 4) := reach z a (y a - z a).val

theorem combine_axes (x y : Site n) (he : x 0 = y 0) :
    alignAxis (alignAxis (alignAxis x y 1) y 2) y 3 = y := by
  have h (u v : Site n) (a : Fin 4) : alignAxis u v a a = v a := by
    rw [alignAxis,reach_at,ZMod.natCast_zmod_val,add_sub_cancel]
  have h' (u v : Site n) {a c : Fin 4} (hac : a ≠ c) :
      alignAxis u v a c = u c := reach_other _ hac _
  funext i
  fin_cases i
  · rw [h' _ _ (by decide),h' _ _ (by decide),h' _ _ (by decide)]
    exact he
  · rw [h' _ _ (by decide),h' _ _ (by decide)]
    exact h _ _ 1
  · rw [h' _ _ (by decide)]
    exact h _ _ 2
  · exact h _ _ 3

omit [NeZero n] in
theorem origin_mismatch (o : Plane) (x : Site n) :
    errs o signs 0 x ⊆ unreliable o δ x := by
  rintro u ⟨s,hs⟩ hu
  apply hs
  have hx : reach x (o.dir s) (stride 0) = shiftSite x (o.dir s) := by
    simpa [stride] using reach_succ x (o.dir s) 0
  rw [hx]
  exact hu.2 s

theorem sign_order (hp : 0 ≤ p) (hc : cost*p ≤ 1/2) (hn : 8 ≤ n)
    (h : ∀ o : Plane, Joint (replicaLaw n b) (separate o) (unreliable o δ) p)
    (x y : Site n) (he : x 0 = y 0) :
    discrepancy (replicaLaw n b) (color x) (color y) ≤ 1536*p := by
  have ht (o : Plane) (s : Bool) (z : Site n) :
      discrepancy (replicaLaw n b) (color z) (color (alignAxis z y (o.dir s))) ≤ 512*p :=
    travel_axis hp hc ((h o).sub (origin_mismatch o)) hn s z _ (ZMod.val_lt _).le
  let u := alignAxis x y 1
  let v := alignAxis u y 2
  have hy : alignAxis v y (plane13.dir false) = y := combine_axes x y he
  have hv := ht plane13 false v
  rw [hy] at hv
  refine (discrepancy_tri _ (color u) _).trans
    ((add_le_add (ht plane12 true x) ((discrepancy_tri _ (color v) _).trans
      (add_le_add (ht plane12 false u) hv))).trans_eq ?_)
  ring

omit [NeZero n] in
theorem reliable_product {x y : Site n} {u : Pair n}
    (hx : reliable plane12 δ x u) (hy : reliable plane12 δ y u) (he : color x u = color y u) :
    1-δ ≤ spinPair x u * spinPair y u := by
  have h := decide_eq_decide.mp he
  have h₁ := hx.1
  have h₂ := hy.1
  rcases le_total (spinPair x u) (spinPair y u) with hxy|hxy
  · by_cases hn : 0 ≤ spinPair x u
    · nlinarith
    · have := lt_of_not_ge (mt h.mpr hn)
      nlinarith
  · by_cases hn : 0 ≤ spinPair y u
    · nlinarith
    · have := lt_of_not_ge (mt h.mp hn)
      nlinarith

end TruthMines.Results.WilsonSlabOverlap
