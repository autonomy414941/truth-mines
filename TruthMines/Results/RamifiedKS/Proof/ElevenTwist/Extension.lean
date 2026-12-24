module

public import TruthMines.Results.RamifiedKS.Proof.ElevenTwist.Before
public import TruthMines.Results.RamifiedKS.Proof.ElevenTwist.After
public import TruthMines.Results.RamifiedKS.Proof.ElevenTwist.Section

/-!
# Simultaneous lattice extensions of the ternary comparison

The six-dimensional inclusions on the two sides are induced
by the same columns in the rank-eight systems. We impose the
monodromy relations on the larger systems.
-/

@[expose] public section

namespace TruthMines.ElevenTwist

noncomputable section

open TruthMines.MixedRamification
open Matrix Entries
open scoped Matrix

namespace Bend


private def left : Rect 6 8 := Entries.read 6 8
  [[112458, 952624, -1067181, -854283, -302884, 395998, 102855, -891010],
   [358558, 235508, -128277, -597729, 218976, -41954, -376975, -137060],
   [-21986, -1126538, 400832, 922896, 1081915, 1093100, -92565, -804375],
   [-446218, -234102, 288992, 344912, 220857, 651386, -303237, -197901],
   [75542, 496431, -316265, 575135, -100013, -782934, -67225, 31275],
   [183464, 129503, 293307, -11479, -293171, -196592, 25955, -20635]]

theorem injective : Function.Injective sections.mulVec := by
  have he : left * sections = (4603562 : ℤ) • (1 : Sq 6) := by
    apply Entries.ext
    rw [product_eval]
    decide +kernel
  intro x y h
  have e := congrArg left.mulVec h
  simp only [Matrix.mulVec_mulVec, he, Matrix.smul_mulVec, Matrix.one_mulVec] at e
  funext i
  exact mul_left_cancel₀ (by norm_num : (4603562 : ℤ) ≠ 0) (congrFun e i)

theorem squareRoot_sq : squareRoot * squareRoot = (5 : ℤ) • (1 : Sq 8) := by
  apply Entries.ext
  rw [product_eval]
  decide +kernel

theorem multiplier : scaled = eight * ((4 : ℤ) • (1 : Sq 8) + squareRoot) := by
  apply Entries.ext
  rw [product_eval]
  decide +kernel

theorem commutes :
    squareRoot * axis1 = axis1 * squareRoot ∧
    squareRoot * axis2 = axis2 * squareRoot ∧
    squareRoot * axis3 = axis3 * squareRoot ∧
    squareRoot * axis4 = axis4 * squareRoot := by
  refine ⟨?_,?_,?_,?_⟩ <;> apply Entries.ext <;>
    rw [product_eval,product_eval] <;> decide +kernel

def Extension (q : Sq 6) (g : Sq 8) : Prop :=
  ∃ (b : Rect 20 8) (a₁ a₂ a₃ a₄ : Sq 20),
    Function.Injective b.mulVec ∧ bᵀ * k3 * b = g ∧
    Function.Injective (b * sections).mulVec ∧ (b * sections)ᵀ * k3 * (b * sections) = q ∧
    FiniteLift b axis1 a₁ ∧ FiniteLift b axis2 a₂ ∧
    FiniteLift b axis3 a₃ ∧ FiniteLift b axis4 a₄ ∧
    (a₁ * a₂ * a₃ * a₄ * a₄) ^ 10 = 1

theorem extension {q : Sq 6} {g : Sq 8} (h : Lifts g) (hg : sectionsᵀ * g * sections = q) :
    Extension q g := by
  obtain ⟨b,a₁,a₂,a₃,a₄,hi,hb,h₁,h₂,h₃,h₄,ho⟩ := h
  refine ⟨b,a₁,a₂,a₃,a₄,hi,hb,?_,?_,h₁,h₂,h₃,h₄,ho⟩
  · intro x y he
    rw [← mulVec_mulVec,← mulVec_mulVec] at he
    exact injective (hi he)
  · rw [transpose_mul,← Matrix.mul_assoc,Matrix.mul_assoc _ bᵀ,Matrix.mul_assoc _ (bᵀ * k3),
      hb,hg]

theorem original : Extension resonant eight := extension Original.exists_lift restrict

theorem modified : Extension cleared scaled := extension Twisted.exists_lift restrict_scaled

end Bend

end

end TruthMines.ElevenTwist
