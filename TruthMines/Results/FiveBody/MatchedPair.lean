module

public import TruthMines.Results.FiveBody.SampleSlabs

/-!
# Admissible pair groupings and uniform binary bounds

An admissible pair is either matched at distance v⁻² or made up of
two single particles. The second choice permits a wider separation
window while keeping the velocity of the center under control.
-/

@[expose] public section

noncomputable section

namespace TruthMines.FiveBody

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology

open PhaseChange

variable {ι : Type*} [Fintype ι] {M : ι → ℝ} {hm : ∀ i, 0 < M i}
    {p : Fin 5 ≃ ι} {q u : ℝ → Config ι} {t T A B U E C F K v k : ℝ}

variable {N G D : ℝ} {i j : ι}

def Matched (v : ℝ) (x : Config ι) (i j : ι) : Prop :=
  ‖x j-x i‖ ≤ 1/v^2 ∨ (Alone (1/v^2) x i ∧ Alone (1/v^2) x j)

def budgetPair (ι : Type*) [Fintype ι] (m : PairMass) (B U G : ℝ) :=
  m.μ^2 * ((pairedEnergy ι m 1 B U * G + m.a*m.b)/(m.μ/2))

lemma paired_scale (ι : Type*) [Fintype ι] (m : PairMass) (B U : ℝ) (_hv : 0 < v) :
    pairedEnergy ι m (1/v^2) (B*v^2) (U*v) = pairedEnergy ι m 1 B U * v^2 := by
  rw [pairedEnergy,pairedEnergy,max_mul_of_nonneg _ _ (sq_nonneg _)]
  congr 1
  · unfold allowance
    ring
  · rw [div_one,one_div,div_inv_eq_mul]
    ring

structure MatchedCap (hm : ∀ i, 0 < M i) (B U G N : ℝ) : Prop where
  base : 1 ≤ G
  ceiling : G ≤ N
  pairs : ∀ i j, budgetPair ι (massesAt hm i j) B U G ≤ N
  relative : ∀ p, 2*(labelMasses M hm p).triple.μ*U ≤ N

lemma Matched.far {x : Config ι} (h : Matched v x i j)
    {y : Config ι} (hg : Guard hm (1/v^2) B x y) (hij : i ≠ j) {a : ι} (hi : i ≠ a) (hj : j ≠ a) :
    1/v^2 ≤ ‖x a-x i‖ ∧ 1/v^2 ≤ ‖x a-x j‖ := by
  rcases h with he|⟨he,hf⟩
  · exact hg.others_far hij he hi hj
  · exact ⟨he _ hi,hf _ hj⟩

lemma matched_cap_eventually [DecidableEq ι] (hm : ∀ i, 0 < M i) (B U : ℝ) (hg : 1 ≤ G) :
    ∀ᶠ N in atTop, MatchedCap hm B U G N := by
  have hh : ∀ᶠ N : ℝ in atTop, ∀ i j, budgetPair ι (massesAt hm i j) B U G ≤ N :=
    eventually_all.mpr fun _ => eventually_all.mpr fun _ => eventually_ge_atTop _
  have hr : ∀ᶠ N : ℝ in atTop, ∀ p, 2*(labelMasses M hm p).triple.μ*U ≤ N :=
    eventually_all.mpr fun _ => eventually_ge_atTop _
  filter_upwards [eventually_ge_atTop G,hh,hr] with N hn hp ht
  exact ⟨hg,hn,hp,ht⟩

variable [DecidableEq ι]

lemma Sample.matched_pair (s : Sample hm A B U E v q u t) (hn : MatchedCap hm B U G N)
    (hij : i ≠ j) (ha : Matched v (q t) i j) (hx : ‖q t j-q t i‖ ≤ G/v^2) :
    let m := massesAt hm i j
    ‖m.center (u t i) (u t j)‖ ≤ U*v ∧
    ‖q t j-q t i‖ * ‖m.μ • (u t j-u t i)‖^2 ≤ N := by
  let m := massesAt hm i j
  obtain ⟨he,hp⟩ := s.guard.controlled s.velocity hij ha
  have hv := s.positive
  have hh := norm_pos_iff.mpr (sub_ne_zero.mpr (s.guard.free.ne hij.symm))
  have hz := m.relative_bound hh hx hp
  rw [paired_scale ι m B U hv,show pairedEnergy ι m 1 B U * v^2 * (G/v^2) =
    pairedEnergy ι m 1 B U * G by field_simp] at hz
  refine ⟨he,le_trans ?_ (hn.pairs i j)⟩
  change _ ≤ budgetPair ι m B U G
  rw [norm_smul,Real.norm_of_nonneg m.μ_pos.le,mul_pow, budgetPair]
  rw [mul_comm ‖q t j-q t i‖,mul_assoc]
  exact mul_le_mul_of_nonneg_left hz (sq_nonneg _)

end TruthMines.FiveBody
