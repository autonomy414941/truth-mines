module

public import TruthMines.Results.Pestov.Ordering

/-! # Recovering an arbitrary test on a tuple orbit

Every (n,k) with n+k ≤ H is below (H,0). The image of this finite
triangle is determined by the image of its top vertex and the labels
seen on its paths. An arbitrary subset of possible top images can be
tested by comparing two orderings at just one pair of children. -/

@[expose] public noncomputable section

open scoped Classical
open Finset Set Filter Topology
namespace TruthMines.Results.Pestov

def base : Orders := fun _ => false

def flipAt (S : Set ℕ) : Orders := fun v => decide (v.2 ∈ S)

def readAt (q : Orders → Orders) (S : Set ℕ) (d : ℕ) : Prop :=
  q (flipAt S) (d,0) ≠ q base (d,0)

theorem readAt_spec (g : Tree) (S : Set ℕ) (d : ℕ) :
    readAt (fun x => pull x g) S d ↔ coord g (d+1,0) ∈ S := by
  let k := coord g (d,0)
  have he : k / 2 = coord g (d+1,0) := parent g d 0
  change label (flipAt S) d k ≠ label base d k ↔ _
  unfold label
  by_cases h : k % 2 = 0 <;> simp [h, flipAt, base, he]

def Tracks (z q : Orders → Orders) (H : ℕ) : Prop :=
  ∀ n ≤ H, ∀ k ≤ H, label (q base) n k = label (z base) n k

theorem tracks_eventually (z : Orders → Orders) (H : ℕ) :
    ∀ᶠ q in 𝓝 z, Tracks z q H := by
  apply (eventually_all_finite (Set.finite_Iic H)).mpr
  intro n _
  apply (eventually_all_finite (Set.finite_Iic H)).mpr
  intro k _
  exact locally_eq ((label_continuous n k).comp (continuous_apply base)) z

def translate (g : Tree) : Orders → Orders := fun x => pull x g

theorem triangle {z : Orders → Orders} {g h : Tree} {H : ℕ}
    (hg : Tracks z (translate g) H) (hh : Tracks z (translate h) H)
    (ht : coord g (H,0) = coord h (H,0)) (n k : ℕ) (hv : n+k ≤ H) :
    coord g (n,k) = coord h (n,k) := by
  have hn : n ≤ H := by omega
  induction hn using Nat.decreasingInduction generalizing k with
  | self =>
    rw [show k = 0 by omega]
    exact ht
  | of_succ n hn ih =>
    apply label_unique (x := base) (n := n)
    · rw [parent, parent]
      exact ih (k/2) (by omega)
    rw [← label_pull, ← label_pull]
    exact (hg n (by omega) k (by omega)).trans (hh n (by omega) k (by omega)).symm


/-- For any subset B of the group, near z one cannot see both a
translate from B and a translate outside the saturation of B by
the pointwise stabilizer of F. -/
theorem copy_tuple (z : Orders → Orders) (F : Finset Vertex) (B : Set Tree) :
    ∃ W ∈ 𝓝 z, ∀ g h : Tree, translate g ∈ W → translate h ∈ W → g ∈ B →
      ∃ a ∈ B, ∀ v ∈ F, coord a v = coord h v := by
  let d := F.sup (fun v => v.1 + v.2)
  let H := d + 1
  let S := {j | ∃ a ∈ B, Tracks z (translate a) H ∧ coord a (H,0) = j}
  let W := {q | Tracks z q H ∧ (readAt q S d ↔ readAt z S d)}
  have hw : W ∈ 𝓝 z := by
    have hc (x : Orders) : Continuous (fun q : Orders → Orders => q x (d,0)) :=
      continuous_apply_apply x (d,0)
    filter_upwards [tracks_eventually z H, locally_eq (hc (flipAt S)) z,
      locally_eq (hc base) z] with q hq h₁ h₂
    exact ⟨hq, by unfold readAt; rw [h₁, h₂]⟩
  refine ⟨W, hw, ?_⟩
  intro g h hg hh hb
  have hr : readAt (translate g) S d :=
    (readAt_spec g S d).mpr ⟨g, hb, hg.1, rfl⟩
  have hs : coord h (H,0) ∈ S := (readAt_spec h S d).mp (hh.2.mpr (hg.2.mp hr))
  obtain ⟨a, ha, ha', he⟩ := hs
  refine ⟨a, ha, fun v hv => triangle ha' hh.1 he v.1 v.2 ?_⟩
  exact Nat.le_succ_of_le (Finset.le_sup (f := fun v : Vertex => v.1 + v.2) hv)

theorem copy_near (z : Orders → Orders) (U : Set Tree) (hu : U ∈ 𝓝 (1 : Tree))
    (B : Set Tree) :
    ∃ W ∈ 𝓝 z, ∀ g h : Tree, translate g ∈ W → translate h ∈ W → g ∈ B →
      ∃ a ∈ B, a⁻¹ * h ∈ U := by
  obtain ⟨F, hF⟩ := stabilizer_basis hu
  obtain ⟨W, hw, hW⟩ := copy_tuple z F B
  refine ⟨W, hw, ?_⟩
  intro g h hg hh hb
  obtain ⟨a, ha, he⟩ := hW g h hg hh hb
  refine ⟨a, ha, hF _ ?_⟩
  rintro ⟨n,k⟩ hv
  rw [coord_mul, ← he (n,k) hv, ← coord_mul, inv_mul_cancel]
  rfl

end TruthMines.Results.Pestov
