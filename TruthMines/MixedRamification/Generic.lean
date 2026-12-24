module

public import TruthMines.MixedRamification.Descent
public import TruthMines.MixedRamification.Simultaneous

/-!
# Exact real multiplication on an uncountable family

All rational endomorphisms preserving the complex period line at
a general point belong to the given quadratic field. The exceptional
set is independent of the three polarizations and their scales.
-/

@[expose] public section

namespace TruthMines.MixedRamification

noncomputable section

open KS
open scoped TensorProduct

namespace Family

def bad (f : Module.End ℚ Six) : Set ℝ :=
  {a | Preserves f a ∧ ¬InField f}

theorem bad_subsingleton (f : Module.End ℚ Six) : (bad f).Subsingleton := by
  intro a ha b hb
  by_contra h
  obtain ⟨u,hx,hy,hz⟩ := three_eigenvectors ha.1 hb.1 h
  exact ha.2 (scalar_descent hx hy hz)

theorem all_bad_countable : (⋃ f : Module.End ℚ Six, bad f).Countable := by
  let : Countable (Module.End ℚ Six) := Function.Injective.countable
    (f := fun (f : Module.End ℚ Six) (i j : Fin 6) => LinearMap.toMatrix' f i j)
    (fun _ _ h => LinearMap.toMatrix'.injective (Matrix.ext fun i j => congrFun (congrFun h i) j))
  exact Set.countable_iUnion fun f => (bad_subsingleton f).countable

def regular : Set ℝ :=
  (Set.Ioo (0 : ℝ) 1 \ exceptional) \ ⋃ f : Module.End ℚ Six, bad f

theorem many_regular : ¬regular.Countable := by
  intro h
  apply many_parameters
  apply (h.union all_bad_countable).mono
  intro a ha
  by_cases he : a ∈ ⋃ f : Module.End ℚ Six, bad f
  · exact Or.inr he
  · exact Or.inl ⟨ha,he⟩

theorem exact_field {a b c : ℝ} (ha : a ∈ regular) (hb : 0 < b) (hc : 0 < c)
    (f : Module.End ℚ Six) :
    OnPeriod f (b • moving a) (c • project column) ↔ InField f := by
  constructor
  · intro hf
    by_contra h
    apply ha.2
    exact Set.mem_iUnion.mpr ⟨f, ⟨b,c,hb,hc,hf⟩,h⟩
  rintro ⟨u,v,e⟩
  refine ⟨(u : ℝ) + (v : ℝ)*t,0,?_,?_⟩
  · rw [baseChange_lincomb e, map_smul, moving_eigen, smul_comm b t,
      smul_smul (v : ℝ), ← add_smul, zero_smul, sub_zero]
  · rw [baseChange_lincomb e, map_smul, project_eigen, smul_comm c t,
      smul_smul (v : ℝ), ← add_smul, zero_smul, zero_add]

def ExactPeriod (q : QuadraticForm ℚ Six) (a : ℝ) : Prop :=
  ∃ b c : ℝ, 0 < b ∧ 0 < c ∧
    UnitPlane q (b • moving a) (c • project column) ∧
    Full q (b • moving a) (c • project column) ∧
    ∀ f : Module.End ℚ Six, OnPeriod f (b • moving a) (c • project column) ↔ InField f

theorem HasPeriod.exact_period {a : ℝ} {q : QuadraticForm ℚ Six} (h : HasPeriod q a)
    (ha : a ∈ regular) : ExactPeriod q a := by
  obtain ⟨b,c,hb,hc,hp,hf⟩ := h
  exact ⟨b,c,hb,hc,hp,hf,exact_field ha hb hc⟩

theorem generic_periods {m : ℤ} (hm : 0 < m) :
    ¬regular.Countable ∧
    (∀ a ∈ regular, ExactPeriod (form ℚ (m • source)) a ∧
      ExactPeriod (form ℚ (m • twist)) a ∧ ExactPeriod (form ℚ partner) a) := by
  refine ⟨many_regular, fun a ha => ?_⟩
  obtain ⟨h₁,h₂,h₃⟩ := (simultaneous hm).2.1 a ha.1
  exact ⟨h₁.exact_period ha, h₂.exact_period ha, h₃.exact_period ha⟩

end Family

end

end TruthMines.MixedRamification
