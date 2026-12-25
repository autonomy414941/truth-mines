module

public import TruthMines.Results.TotallyRealFiniteFold.NaturalPolynomial
public import TruthMines.Core.NumberTheory.SingleFold.Main

/-!
# Transferring a single-fold representation on natural tuples

We impose the natural-number condition on every variable, including the
inputs. The single-fold theorem then bounds the entire projected tuple
before any of the finite-fiber witnesses for these conditions are added.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.TotallyRealFiniteFold

open TruthMines.Core.NumberTheory NumberField MvPolynomial

variable {K : Type*} [Field K] [NumberField K] [IsTotallyReal K]

def liftNat {ι : Type*} (x : ι → ℕ) : ι → 𝓞 K := fun i => x i

variable {n m : ℕ}

private lemma represent (p : (Fin n → ℕ) → Prop) (hp : REPred p) :
    ∃ (m : ℕ) (P : MvPolynomial (Fin n ⊕ Fin m) ℤ),
      SingleFold.Represents P {x | p x} := by
  obtain ⟨r⟩ := SingleFold.recursively_enumerable_sf hp
  obtain ⟨m, _, P, he, hu⟩ := SingleFold.Compiler.export_polynomial r
  exact ⟨m, P, fun x => ⟨he x, hu x⟩⟩

omit [IsTotallyReal K] in
private lemma lift_eval (P : MvPolynomial (Fin n ⊕ Fin m) ℤ) (x : Fin n → ℕ) (w : Fin m → ℕ) :
    eval (Sum.elim (liftNat x) (liftNat w)) (MvPolynomial.map (Int.castRingHom (𝓞 K)) P) = 0 ↔
      SingleFold.evalNat P x w = 0 := by
  have he : Sum.elim (liftNat (K := K) x) (liftNat w) =
      Int.castRingHom (𝓞 K) ∘ Sum.elim (fun i => (x i : ℤ)) (fun j => (w j : ℤ)) := by
    funext i
    cases i <;> simp [liftNat]
  rw [he, ← MvPolynomial.map_eval, Int.coe_castRingHom, Int.cast_eq_zero]
  rfl

theorem FF.on_naturals (K : Type*) [Field K] [NumberField K] [IsTotallyReal K]
    (p : (Fin n → ℕ) → Prop) (hp : REPred p) :
    FF fun x : Fin n → 𝓞 K => ∃ a : Fin n → ℕ, x = liftNat a ∧ p a := by
  obtain ⟨m, P, hP⟩ := represent p hp
  let Q := MvPolynomial.map (Int.castRingHom (𝓞 K)) P
  let s := fun (x : Fin n → 𝓞 K) (w : Fin m → 𝓞 K) =>
    (∀ i, ∃ a : ℕ, x i = a) ∧ (∀ j, ∃ b : ℕ, w j = b) ∧ eval (Sum.elim x w) Q = 0
  have get {ι : Type} {x : ι → 𝓞 K} (h : ∀ i, ∃ a : ℕ, x i = a) :
      ∃ a : ι → ℕ, x = liftNat a := by
    choose a ha using h
    exact ⟨a, funext ha⟩
  have he : FF fun x => ∃ w, s x w := by
    apply FF.project
    · refine FF.and (FF.all (fun i => FF.natural (PolyFn.proj (Sum.inl i))))
        (FF.and (FF.all (fun j => FF.natural (PolyFn.proj (Sum.inr j)))) ?_)
      apply FF.eq _ (PolyFn.const 0)
      apply PolyFn.eval_comp
      rintro (i | j) <;> exact PolyFn.proj _
    · intro x
      apply Set.Subsingleton.finite
      rintro u ⟨hx, hu, he⟩ v ⟨_, hv, he'⟩
      obtain ⟨a, rfl⟩ := get hx
      obtain ⟨b, rfl⟩ := get hu
      obtain ⟨c, rfl⟩ := get hv
      exact congrArg liftNat ((hP a).2 _ _ ((lift_eval P a b (K := K)).mp he)
        ((lift_eval P a c (K := K)).mp he'))
  apply he.congr
  intro x
  constructor
  · rintro ⟨w, hx, hw, h⟩
    obtain ⟨a, rfl⟩ := get hx
    obtain ⟨b, rfl⟩ := get hw
    exact ⟨a, rfl, (hP a).1.mpr ⟨b, (lift_eval P a b (K := K)).mp h⟩⟩
  · rintro ⟨a, rfl, ha⟩
    obtain ⟨b, hb⟩ := (hP a).1.mp ha
    exact ⟨liftNat b, fun i => ⟨a i, rfl⟩, fun j => ⟨b j, rfl⟩, (lift_eval P a b).mpr hb⟩

end TruthMines.Results.TotallyRealFiniteFold
