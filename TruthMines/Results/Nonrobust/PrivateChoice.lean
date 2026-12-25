module

public import TruthMines.Results.Nonrobust.Guesses

/-!
# A sole observer can extract only one matching on its square
-/

@[expose] public noncomputable section

namespace TruthMines.Results.Nonrobust

open scoped Classical
open Finset Function Core.Distributed.SharedMemory Core.Distributed.WaitFreeSystems
open Core.Distributed.SharedMemory.Config

variable {I R V : Type} {x y : Run .Y I R V} {i : I} {p q : Actor}
  {n : ℕ} {a b : Actor} {m s : Marks} {c : Book} {k : Keys} {t : Label → Bool}

namespace Oracle

def Knows (x : Run .Y I R V) (p : Actor) (b : Bool) :=
  ∀ (j : ℕ) d, (x.run (List.replicate j p)).pc p = .done d → d = b

theorem Knows.step {d : Bool} (h : Knows x p d) : Knows (x.move p) p d := by
  intro j u hu
  exact h (j+1) u (by rwa [List.replicate_succ,run_cons])

theorem Knows.copy {d : Bool} (h : Knows x p d) (hm : x.mem = y.mem) (he : x.pc p = y.pc p) :
    Knows y p d := by
  intro j
  induction j generalizing x y with
  | zero => intro u hu; exact h 0 u (he.trans hu)
  | succ j ih =>
    rw [List.replicate_succ,run_cons]
    refine ih h.step ?_ ?_ <;> cases ex : x.pc p with
    | done b => rwa [frozen ex,frozen (he.symm.trans ex)]
    | ask g f => rw [moved ex,moved (he.symm.trans ex)]; simp only [hm,update_self]

def Focus (x : Run .Y I R V) (i : I) (p : Actor) (t : Label → Bool)
    (r : Label) (U : Set Label) (c : Book) (s : Marks) (k : Keys) :=
  ∀ l ∈ U, ∀ h, Agrees s k h → h r = k r →
    Knows (put x i (.live (secret l h) Set.univ c s)) p (t l)

variable {r : Label} {U : Set Label}

theorem one_choice (H : Focus x i p t r U c s k) (hc : ∀ j, Reserved c j)
    (hx : (x.pc p).Short n) :
    ∃ d : Bool, ∀ l ∈ U, ∀ v ∈ U,
      (special r ∉ s → face (special r) d l = face (special r) d v) → t l = t v := by
  induction n using Nat.strong_induction_on generalizing x U s k with
  | h n ih =>
    cases ex : x.pc p with
    | done b =>
      exact ⟨false,fun l hl v hv _ =>
        ((H l hl k (same _ _) rfl) 0 b ex).symm.trans ((H v hv k (same _ _) rfl) 0 b ex)⟩
    | ask g f =>
      rw [ex] at hx
      obtain ⟨m,hm,hf⟩ := hx
      by_cases hg : g.Here i
      · obtain ⟨o,rfl⟩ := hg
        have killed (he : ∀ a, applyOp .Y o (.live a Set.univ c s) = fail) :
            ∀ l ∈ U, ∀ v ∈ U, t l = t v := by
          have hd (l : Label) (hl : l ∈ U) :
              Knows (put {x with pc := update x.pc p (f (false,0))} i .broken) p (t l) := by
            have := (H l hl k (same _ _) rfl).step
            rw [put_moved ex,he] at this; exact this
          intro l hl v hv
          obtain ⟨a,ha⟩ := solo (put {x with pc := update x.pc p (f (false,0))} i .broken)
            p (n := m) (by simp only [put_pc,update_self]; exact hf _)
          exact ((hd l hl) m a ha).symm.trans ((hd v hv) m a ha)
        change Op at o
        cases o with
        | mark b => exact ⟨false,fun l h v hv _ => killed (by simp [applyOp]) _ h _ hv⟩
        | reserve j u => exact ⟨false,fun l h v hv _ => killed (by simp [applyOp,hc]) _ h _ hv⟩
        | redeem j u d g =>
          by_cases hj : j ∈ s
          · exact ⟨false,fun l h v hv _ => killed (by simp [applyOp,hj]) _ h _ hv⟩
          by_cases ej : j = special r
          · subst j
            refine ⟨d,fun l hl v hv eq => ?_⟩
            let A : Set Label := {z | z ∈ U ∧ face (special r) d z = face (special r) d l}
            let res := answer .Y (secret l k) Set.univ c (special r) u d g
            let y := {x with pc := update x.pc p (f res)}
            have hy : Focus y i p t r A c (insert (special r) s) k := by
              rintro z ⟨hz,he⟩ h ag hh
              have ha := (H z hz h (fun u hu => ag u (.inr hu)) hh).step
              rw [put_moved ex] at ha
              have ans : answer .Y (secret z h) Set.univ c (special r) u d g = res := by
                simp only [res,answer,square_special,secret,name,he,hh]
                rfl
              simp only [applyOp,ite_eq_right hj,ans] at ha
              exact ha
            obtain ⟨_,out⟩ := ih m hm hy (by simp only [y,update_self]; exact hf _)
            exact out l ⟨hl,rfl⟩ v ⟨hv,(eq hj).symm⟩ (fun no => (no (.inl rfl)).elim)
          · obtain ⟨k',eq,hw⟩ := wrong s k j hj g
            let y := {x with pc := update x.pc p (f (false,0))}
            have hy : Focus y i p t r U c (insert j s) k' := by
              intro l hl h ag hh
              have ha := (H l hl h (hw h ag).1 (hh.trans (eq r ej))).step
              rw [put_moved ex] at ha
              simp only [applyOp,ite_eq_right hj,secret,(hw h ag).2] at ha
              exact ha
            obtain ⟨b,out⟩ := ih m hm hy (by simp only [y,update_self]; exact hf _)
            exact ⟨b,fun l hl v hv e => out l hl v hv fun h => e (fun h' => h (.inr h'))⟩
      · have hy : Focus (x.move p) i p t r U c s k := by
          intro l hl h ha hh
          have hs := (H l hl h ha hh).step
          rwa [put_other ex hg] at hs
        exact ih m hm hy (by rw [moved ex]; simp only [update_self]; exact hf _)

end Oracle

end TruthMines.Results.Nonrobust
