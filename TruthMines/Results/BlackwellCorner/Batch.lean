module

public import TruthMines.Core.InformationTheory.BinaryMultiplyingChannel.Rates
public import TruthMines.Results.BinaryMultiplyingChannel.Branches

/-!
# Extra independent data in a protocol

A batch solves a communication task and exchanges two extra labels,
one supplied by each side. This lets a step that transmits a disclosure
in one direction fill the other direction with actual message data.
-/

@[expose] public section

noncomputable section

namespace TruthMines.BMC.Corner

open TruthMines.Core.InformationTheory.BinaryMultiplyingChannel TruthMines.Core.InformationTheory.BinaryMultiplyingChannel.Corner Finset Filter Real
open scoped Classical
open TruthMines.Core.InformationTheory.UniformAverage

variable {W A B C D X Y H : Type} [Fintype W]

abbrev Source (W : Type) (L R : Labels) := W × L.type × R.type

def left (a : W → A) (L R : Labels) (w : Source W L R) := (a w.1, w.2.1)

def right (b : W → B) (L R : Labels) (w : Source W L R) := (b w.1, w.2.2)

def Batch (a : W → A) (b : W → B) (x : W → X) (y : W → Y)
    (L R : Labels) (k : ℕ) (ε : ℝ) : Prop :=
  Does (left a L R) (right b L R) (right x L R) (left y L R) k ε

variable {a : W → A} {b : W → B} {x : W → X} {y : W → Y} {c : W → C} {d : W → D}
  {L R M N : Labels} {k l : ℕ} {ε δ : ℝ}

theorem Batch.pre (h : Batch a b x y L R k ε) (f : C → A) (g : D → B)
    (hf : ∀ w, f (c w) = a w) (hg : ∀ w, g (d w) = b w) : Batch c d x y L R k ε := by
  apply Does.pre h (Prod.map f id) (Prod.map g id)
  all_goals intro w; simp [left, right, hf, hg]

theorem Batch.post (h : Batch a b x y L R k ε) (f : A → X → C) (g : B → Y → D)
    (hf : ∀ w, f (a w) (x w) = c w) (hg : ∀ w, g (b w) (y w) = d w) :
    Batch a b c d L R k ε := by
  apply Does.post h (fun u v ↦ (f u.1 v.1, v.2)) (fun u v ↦ (g u.1 v.1, v.2))
  all_goals intro w; simp [left, right, hf, hg]

theorem Batch.pull [Fintype H] (h : Batch a b x y L R k ε) {u : H → W} (hu : Uniform u) :
    Batch (a ∘ u) (b ∘ u) (x ∘ u) (y ∘ u) L R k ε :=
  Does.pull h (hu.prod (show Uniform (id : L.type × R.type → _) from fun _ ↦ rfl))

theorem Batch.of_does (h : Does a b x y k ε) : Batch a b x y nil nil k ε := by
  have hp : Uniform (@Prod.fst W (nil.type × nil.type)) := by
    intro f
    rw [avg_prod]
    simp
  apply ((h.pull hp).pre (c := left a nil nil) (d := right b nil nil)
    Prod.fst Prod.fst (fun _ ↦ rfl) (fun _ ↦ rfl)).post
    (fun _ z ↦ (z, ())) (fun _ z ↦ (z, ()))
  all_goals intro w; rfl

private def pick₁ (z : Source W (pair L M) (pair R N)) : Source W L R :=
  (z.1, z.2.1.1, z.2.2.1)

private def pick₂ (z : Source W (pair L M) (pair R N)) : Source W M N :=
  (z.1, z.2.1.2, z.2.2.2)

private theorem uniform₁ : Uniform (@pick₁ W L R M N) := by
  intro f
  rw [avg_prod, avg_prod]
  congr 1
  funext w
  change avg (fun z : (L.type × M.type) × R.type × N.type ↦ f (w, z.1.1, z.2.1)) = _
  rw [avg_prod, avg_prod]
  simp_rw [avg_prod (α := R.type) (β := N.type)]
  simp
  rw [avg_prod (α := L.type) (β := R.type)]

private theorem uniform₂ : Uniform (@pick₂ W L R M N) := by
  intro f
  rw [avg_prod, avg_prod]
  congr 1
  funext w
  change avg (fun z : (L.type × M.type) × R.type × N.type ↦ f (w, z.1.2, z.2.2)) = _
  rw [avg_prod, avg_prod]
  simp_rw [avg_prod (α := R.type) (β := N.type)]
  rw [avg_prod]
  simp

theorem Batch.parallel (h : Batch a b x y L R k ε) (j : Batch a b c d M N l δ) :
    Batch a b (both x c) (both y d) (pair L M) (pair R N) (k+l) (ε+δ) := by
  let p := left a (pair L M) (pair R N)
  let q := right b (pair L M) (pair R N)
  have i := (Does.pull h (uniform₁ (M := M) (N := N))).pre (c := p) (d := q)
    (fun z ↦ (z.1,z.2.1)) (fun z ↦ (z.1,z.2.1)) (fun _ ↦ rfl) (fun _ ↦ rfl)
  have o := (Does.pull j (uniform₂ (L := L) (R := R))).pre (c := p) (d := q)
    (fun z ↦ (z.1,z.2.2)) (fun z ↦ (z.1,z.2.2)) (fun _ ↦ rfl) (fun _ ↦ rfl)
  exact (i.parallel o).post
    (fun _ z ↦ ((z.1.1,z.2.1), z.1.2,z.2.2)) (fun _ z ↦ ((z.1.1,z.2.1), z.1.2,z.2.2))
    (fun _ ↦ rfl) (fun _ ↦ rfl)

theorem Batch.trans (h : Batch a b x y L R k ε) (j : Batch x y c d M N l δ) :
    Batch a b c d (pair L M) (pair R N) (k+l) (ε+δ) := by
  let u (w : Source W (pair L M) (pair R N)) := (x w.1, w.2.2.1, w.2.1.2)
  let v (w : Source W (pair L M) (pair R N)) := (y w.1, w.2.1.1, w.2.2.2)
  have i := (Does.pull h (uniform₁ (M := M) (N := N))).pre
    (c := left a (pair L M) (pair R N)) (d := right b (pair L M) (pair R N))
    (fun z ↦ (z.1,z.2.1)) (fun z ↦ (z.1,z.2.1)) (fun _ ↦ rfl) (fun _ ↦ rfl)
  have o := (Does.pull j (uniform₂ (L := L) (R := R))).pre (c := u) (d := v)
    (fun z ↦ (z.1,z.2.2)) (fun z ↦ (z.1,z.2.2)) (fun _ ↦ rfl) (fun _ ↦ rfl)
  exact (i.post (c := u) (d := v) (fun z w ↦ (w.1,w.2,z.2.2)) (fun z w ↦ (w.1,w.2,z.2.2))
    (fun _ ↦ rfl) (fun _ ↦ rfl)).trans (o.post (fun z w ↦ (w.1,z.2.1,w.2))
      (fun z w ↦ (w.1,z.2.1,w.2)) (fun _ ↦ rfl) (fun _ ↦ rfl))

end TruthMines.BMC.Corner
