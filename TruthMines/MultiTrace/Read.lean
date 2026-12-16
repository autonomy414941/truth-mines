module

public import TruthMines.MultiTrace.Masks

/-!
# The multiple deletion traces and their alignment
-/

@[expose] public section

namespace TruthMines.MultiTrace

noncomputable section

open Finset Real LargeAlphabetDeletion RepeatChannel

variable {α β : Type} {t q n : ℕ}

def front (b : Bool) (x : α) (y : List α) := if b then x::y else y

def put (a : Mark t) (x : α) (y : Views t α) : Views t α := fun i => front (a i) x (y i)

def read : Frames t → List α → Views t α
  | [], _ => fun _ => []
  | _::_, [] => fun _ => []
  | a::w, b::x => put a b (read w x)

def join (y z : Views t α) : Views t α := fun i => y i ++ z i

def rename (f : α → β) (y : Views t α) : Views t β := fun i => (y i).map f

@[simp] lemma put_blank (x : α) (y : Views t α) : put (blank t) x y = y := rfl

lemma put_inj {a : Mark t} (ha : a ≠ blank t)
    {b c : α} {y z : Views t α} (e : put a b y = put a c z) : b = c ∧ y = z := by
  constructor
  · obtain ⟨i,hi⟩ : ∃ i, a i = true := by
      by_contra! h
      exact ha (funext fun i => Bool.eq_false_iff.mpr (h i))
    have ht := congrFun e i
    simp [put, front,hi] at ht
    exact ht.1
  funext i
  have ht := congrFun e i
  cases h : a i <;> simp [put,front,h] at ht
  · exact ht
  exact ht.2

lemma read_length (w : Frames t) (x : List α) (i : Fin t) : (read w x i).length ≤ x.length := by
  induction w generalizing x with
  | nil => simp [read]
  | cons a w ih =>
    cases x with
    | nil => simp [read]
    | cons b x =>
      cases h : a i <;> simp [read,put,front,h] <;> have := ih x <;> omega

lemma read_join (w v : Frames t) (x z : List α) (h : w.length = x.length) :
    read (w++v) (x++z) = join (read w x) (read v z) := by
  induction w generalizing x with
  | nil =>
    have : x = [] := by simpa using h.symm
    subst x
    rfl
  | cons a w ih =>
    cases x with
    | nil => simp at h
    | cons b x =>
      simp only [List.length_cons,Nat.succ.injEq] at h
      funext i
      cases hi : a i <;> simp [read,put,front,hi,ih x h,join]

lemma read_rename (w : Frames t) (x : List α) (f : α → β) :
    read w (x.map f) = rename f (read w x) := by
  induction w generalizing x with
  | nil => rfl
  | cons a w ih =>
    cases x with
    | nil => rfl
    | cons b x =>
      funext i
      cases hi : a i <;> simp [read,put,front,hi,ih,rename]

abbrev Skeleton (t : ℕ) := Set (Views t ℕ)

/-- All markings of output slots by common-origin labels. This records
exactly which slots have to carry the same letter. -/
def shape (w : Frames t) : Skeleton t :=
  {y | ∃ x : List ℕ, x.length = w.length ∧ read w x = y}

def infer (y : Views t (Fin q)) : Skeleton t := Set.range (fun f => rename f y)

lemma interpolate {x : List α} {z : List ℕ} (h : x.Nodup) (he : x.length = z.length) :
    ∃ f : α → ℕ, x.map f = z := by
  classical
  induction x generalizing z with
  | nil =>
    obtain rfl : z = [] := by simpa using he.symm
    exact ⟨fun _ => 0,rfl⟩
  | cons a x ih =>
    cases z with
    | nil => simp at he
    | cons b z =>
      obtain ⟨ha,hx⟩ := List.nodup_cons.mp h
      obtain ⟨f,hf⟩ := ih hx (by simpa using he)
      refine ⟨fun c => if a = c then b else f c,?_⟩
      rw [List.map_cons,ite_eq_left rfl,←hf]
      congr 1
      apply List.map_congr_left
      intro c hc
      exact ite_eq_right (show a ≠ c from fun e => ha (e.symm ▸ hc))

lemma infer_correct (w : Frames t) (x : Word q) (h : x.Nodup) (he : w.length = x.length) :
    infer (read w x) = shape w := by
  ext y
  constructor
  · rintro ⟨f,rfl⟩
    exact ⟨x.map f,by simp [he],read_rename ..⟩
  rintro ⟨z,hz,rfl⟩
  obtain ⟨f,hf⟩ := interpolate h (he.symm.trans hz.symm)
  exact ⟨f,by change rename f (read w x) = _; rw [← read_rename,hf]⟩

lemma transfer_shape (hq : 0 < q) {w v : Frames t} (h : shape w = shape v)
    {x : Word q} (hx : x.length = w.length) :
    ∃ z : Word q, z.length = v.length ∧ read v z = read w x := by
  have ha : read w (x.map Fin.val) ∈ shape v := by
    rw [← h]
    exact ⟨_, by simp [hx], rfl⟩
  obtain ⟨z,hz,he⟩ := ha
  let f (i : ℕ) : Fin q := ⟨i % q,Nat.mod_lt _ hq⟩
  have hf (a : Fin q) : f a.val = a := Fin.ext (Nat.mod_eq_of_lt a.isLt)
  refine ⟨z.map f,by simp [hz],?_⟩
  rw [read_rename,he,←read_rename,List.map_map]
  simp [Function.comp_def,hf]

end

end TruthMines.MultiTrace
