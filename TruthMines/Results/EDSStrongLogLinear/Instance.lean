module

public import TruthMines.Results.EDSStrongLogLinear.Charts
public import TruthMines.Results.EDSStrongLogLinear.Direct

/-! Instantiate the finite routing model on the actual EDS code quotient,
so the bounded word has no additional letters or unproved routing inputs. -/

@[expose] public section

namespace TruthMines.Results.EDSStrongLogLinear.Instance

open TruthMines.Core.Automata
open TruthMines.EDS
open TruthMines.Results.EDSFixedAlphabet
open TruthMines.Results.EDSFixedAlphabet.DFAConclusion
open TruthMines.Results.EDSFixedAlphabet.MortalityTransfer
open TruthMines.Results.EDSStrongLogLinear.Quotients
open TruthMines.Results.EDSStrongLogLinear.Charts
open TruthMines.Results.EDSStrongLogLinear.Differences
open TruthMines.Results.EDSStrongLogLinear.Coordinates

variable {Q A V : Type*} [Fintype Q] [DecidableEq Q]
variable [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V] [Nontrivial V]
variable (M : Automaton Q A) {E : Setoid Q} (hE : Stable (R := E) M)
variable (π : differenceSpace E.r →ₗ[ℚ] V)
variable {Δ : transitionMonoid M →* Module.End ℚ V} (D : IrreducibleBlockData Δ)

noncomputable section

abbrev transform := (transitionMonoid M).subtype

omit [Fintype Q] [DecidableEq Q] in
include hE in
theorem stable_transform (s : transitionMonoid M) (x y : Q) (hr : E.r x y) :
    E.r (transform M s x) (transform M s y) := value_stable M hE s hr

abbrev Compatible : Prop :=
  ∀ s v, π (differenceAction E (transform M) (stable_transform M hE) s v) = Δ s (π v)

variable (hπ : Compatible (Δ := Δ) M hE π)

omit [FiniteDimensional ℚ V] [Nontrivial V] in
omit [Fintype Q] [DecidableEq Q] in
include hπ in
theorem stable_code : Stable (R := codeEq E π) M := by
  intro a x y h
  exact codeEq_action E π (transform M) (stable_transform M hE) hπ (namedLetter M a) x y h

omit [FiniteDimensional ℚ V] [Fintype Q] [DecidableEq Q] in
include hπ in
theorem stable_cloud : Stable (R := cloudEq E π D) M := by
  intro a x y h
  exact cloud_action E π (transform M) (stable_transform M hE) D hπ (namedLetter M a) h

def readCode (p : Quotient (codeEq E π)) (i : D.I) : V :=
  Quotient.lift (fun x => coord D i (chart E π x))
    (fun x y h => congrArg (coord D i) ((codeEq_iff E π x y).1 h).2) p

include hπ in
def chartModel :
    Routing.Model (Quotient (codeEq E π)) (Quotient (cloudEq E π D)) D.I V A where
  part := project (R:=codeEq E π) (S:=cloudEq E π D) (by intro x y h; exact code_finer_cloud E π D h)
  read := readCode M π D
  step a p := (quotient M (stable_code M hE π hπ)).step p a
  cstep a c := (quotient M (stable_cloud M hE π D hπ)).step c a
  back a j := back D (namedLetter M a) j
  coherent a p := Quotient.inductionOn p (fun _ => rfl)
  depends a p q j := by
    refine Quotient.inductionOn₂ p q ?_
    intro x y hc hv
    have hrel : E.r x y := cloud_finer E π D (Quotient.exact hc)
    change coord D j (chart E π (M.step x a)) = coord D j (chart E π (M.step y a))
    apply sub_eq_zero.mp
    rw [← map_sub]
    change coord D j (chart E π (transform M (namedLetter M a) x) -
      chart E π (transform M (namedLetter M a) y)) = 0
    rw [chart_action E π (transform M) (stable_transform M hE) hπ (namedLetter M a) hrel,
      transported_coord]
    cases hb : back D (namedLetter M a) j with
    | none => rfl
    | some i =>
      rw [hb] at hv
      have hv' : coord D i (chart E π x) = coord D i (chart E π y) := by
        simpa [readCode] using hv
      change Δ (namedLetter M a) (coord D i (chart E π x - chart E π y)) = 0
      rw [map_sub,hv',sub_self,map_zero]
  decode p q := by
    refine Quotient.inductionOn₂ p q ?_
    intro x y he hl
    apply Quotient.sound
    exact (codeEq_iff E π x y).2
      ⟨cloud_finer E π D (Quotient.exact he), code_equal D hl⟩
  covers := project_surjective (R:=codeEq E π) (S:=cloudEq E π D) (by intro x y h; exact code_finer_cloud E π D h)

omit [FiniteDimensional ℚ V] [Fintype Q] [DecidableEq Q] in
@[simp] theorem run_model (w : List A) (x : Q) :
    Routing.run (chartModel M hE π D hπ) w (Quotient.mk (codeEq E π) x) =
      Quotient.mk (codeEq E π) (M.eval x w) := by
  induction w generalizing x with
  | nil => rfl
  | cons a w ih => exact ih (M.step x a)

omit [FiniteDimensional ℚ V] [Fintype Q] [DecidableEq Q] in
theorem trace_model (w : List A) (j : D.I) :
    Routing.trace (chartModel M hE π D hπ) w j = back D (wordValue (namedLetter M) w) j := by
  induction w with
  | nil => exact (back_one D j).symm
  | cons a w ih =>
    change (Routing.trace (chartModel M hE π D hπ) w j).bind (back D (namedLetter M a)) =
      back D (wordValue (namedLetter M) w * namedLetter M a) j
    rw [ih,back_mul]

omit [FiniteDimensional ℚ V] [Fintype Q] [DecidableEq Q] in
theorem reset_model (honto : Function.Surjective π) (hs : M.IsStronglyConnected)
    (hr : M.IsSynchronizing) (p : Quotient (codeEq E π)) :
    ∃ y w, Routing.run (chartModel M hE π D hπ) w y = p ∧
      ∀ j, Routing.trace (chartModel M hE π D hπ) w j = none := by
  refine Quotient.inductionOn p ?_
  intro x
  obtain ⟨u,z,hz⟩ := hr
  obtain ⟨v,hv⟩ := hs z x
  let w := u ++ v
  have hw (q : Q) : M.eval q w = x := by simp [w,hz,hv]
  refine ⟨Quotient.mk (codeEq E π) x,w,by rw [run_model,hw],?_⟩
  let s := wordValue (namedLetter M) w
  have hz' := differenceSpace_killed (transform M) E.r s (fun p q _ => by
    change s.val p = s.val q
    dsimp only [s]
    simp [hw])
  have hD : Δ s = 0 := by
    ext y
    obtain ⟨z,rfl⟩ := honto y
    rw [← hπ]
    have h0 : differenceAction E (transform M) (stable_transform M hE) s z = 0 :=
      Subtype.ext (LinearMap.mem_ker.mp (hz' z.property))
    simp [h0]
  intro j
  rw [trace_model]
  exact back_zero D hD j

omit [FiniteDimensional ℚ V] [Fintype Q] [DecidableEq Q] in
theorem model_connected
    [Fintype (Quotient (codeEq E π))] [DecidableEq (Quotient (cloudEq E π D))]
    (c : Quotient (cloudEq E π D)) (p : Quotient (codeEq E π))
    (hp : p ∈ Routing.cloud (chartModel M hE π D hπ) c)
    (q : Quotient (codeEq E π)) (hq : q ∈ Routing.cloud (chartModel M hE π D hπ) c) :
    Relation.ReflTransGen (ValueBudget.Edge (chartModel M hE π D hπ).read
      (Routing.cloud (chartModel M hE π D hπ) c)) p q := by
  obtain ⟨x,rfl⟩ := Quotient.exists_rep p
  obtain ⟨y,rfl⟩ := Quotient.exists_rep q
  have hx : Quotient.mk (cloudEq E π D) x = c := (Finset.mem_filter.mp hp).2
  have hy : Quotient.mk (cloudEq E π D) y = c := (Finset.mem_filter.mp hq).2
  have he : (cloudEq E π D).r x y := Quotient.exact (hx.trans hy.symm)
  have liftPath {z : Q} (h : Relation.ReflTransGen (edge E π D) x z) :
      Relation.ReflTransGen (ValueBudget.Edge (chartModel M hE π D hπ).read
        (Routing.cloud (chartModel M hE π D hπ) c))
        (Quotient.mk (codeEq E π) x) (Quotient.mk (codeEq E π) z) := by
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | @tail u v hu hv ih =>
      have hb : Quotient.mk (cloudEq E π D) u = c :=
        (Quotient.sound (s := cloudEq E π D) hu).symm.trans hx
      have ht : Quotient.mk (cloudEq E π D) v = c :=
        (Quotient.sound (s := cloudEq E π D) (Relation.ReflTransGen.single hv)).symm.trans hb
      apply ih.tail
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,hb⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,ht⟩,?_⟩
      exact hv.2
  exact liftPath he

omit [FiniteDimensional ℚ V] [DecidableEq Q] in
include hπ in
theorem direct_words [Fintype (Quotient (codeEq E π))] [Fintype (Quotient (cloudEq E π D))]
    (honto : Function.Surjective π) (hs : M.IsStronglyConnected) (hr : M.IsSynchronizing)
    (L : ℕ) (hn : Fintype.card Q ≤ 2^L) (x : Q) :
    ∃ w, w.length ≤ 2*(Fintype.card (Quotient (codeEq E π)) -
      Fintype.card (Quotient (cloudEq E π D)))*L ∧
      CollapsesTo M (cloudEq E π D) (codeEq E π) x w := by
  classical
  let : Fintype D.I := D.fin
  have hcard : Fintype.card (Quotient (codeEq E π)) ≤ Fintype.card Q := by
    apply Fintype.card_le_of_surjective (Quotient.mk (codeEq E π))
    intro q
    exact Quotient.exists_rep q
  have hSC : (Routing.partAutomaton (chartModel M hE π D hπ)).IsStronglyConnected :=
    strong_quotient M (stable_cloud M hE π D hπ) hs
  obtain ⟨w,hw,himg⟩ := Routing.direct_collapse (chartModel M hE π D hπ) L (hcard.trans hn)
    (model_connected M hE π D hπ) hSC (reset_model M hE π D hπ honto hs hr)
    (Quotient.mk (cloudEq E π D) x)
  refine ⟨w,hw,?_⟩
  intro y hxy
  let Z := Routing.img (chartModel M hE π D hπ) (Quotient.mk (cloudEq E π D) x) w
  have hx : Quotient.mk (codeEq E π) (M.eval x w) ∈ Z := by
    apply Finset.mem_image.mpr
    exact ⟨Quotient.mk (codeEq E π) x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩,
      run_model M hE π D hπ w x⟩
  have hy : Quotient.mk (codeEq E π) (M.eval y w) ∈ Z := by
    apply Finset.mem_image.mpr
    exact ⟨Quotient.mk (codeEq E π) y,Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,(Quotient.sound hxy).symm⟩,run_model M hE π D hπ w y⟩
  obtain ⟨p,hp⟩ := Finset.card_eq_one.mp himg
  have he : Z = {p} := hp
  rw [he] at hx hy
  exact Quotient.exact ((Finset.mem_singleton.mp hx).trans (Finset.mem_singleton.mp hy).symm)

end

end TruthMines.Results.EDSStrongLogLinear.Instance
