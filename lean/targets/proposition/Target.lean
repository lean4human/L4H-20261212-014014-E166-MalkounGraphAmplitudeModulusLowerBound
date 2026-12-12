import Mathlib

def wishpool_target_prop : Prop := by
  classical
  exact
    ∀ (n : ℕ) (adjacent : Fin n → Fin n → Bool)
      (symmetric : ∀ i j, adjacent i j = adjacent j i),
      (∀ i, adjacent i i = false) →
      let Arc := {ij : Fin n × Fin n // adjacent ij.1 ij.2 = true}
      let reverse : Arc → Arc := fun e =>
        ⟨(e.val.2, e.val.1), (symmetric e.val.2 e.val.1).trans e.property⟩
      let orientedEdges : Finset Arc := Finset.univ.filter fun e =>
        e.val.1 < e.val.2
      let sourcePermutations : Finset (Equiv.Perm Arc) := Finset.univ.filter fun σ =>
        ∀ e : Arc, (σ e).val.1 = e.val.1
      let displacement (x : Fin n → Fin 3 → ℝ) (e : Arc) (k : Fin 3) : ℝ :=
        x e.val.2 k - x e.val.1 k
      let isUnitEigenvector (x : Fin n → Fin 3 → ℝ) (e : Arc) (spinor : ℂ × ℂ) : Prop :=
        let dx : ℂ := (displacement x e 0 : ℂ)
        let dy : ℂ := (displacement x e 1 : ℂ)
        let dz : ℂ := (displacement x e 2 : ℂ)
        let length : ℂ := (Real.sqrt
          ((displacement x e 0) ^ 2 + (displacement x e 1) ^ 2 +
            (displacement x e 2) ^ 2) : ℂ)
        let u := spinor.1
        let v := spinor.2
        ‖u‖ ^ 2 + ‖v‖ ^ 2 = 1 ∧
        dz * u + (dx - Complex.I * dy) * v = length * u ∧
        (dx + Complex.I * dy) * u - dz * v = length * v
      let omega (u v : ℂ × ℂ) : ℂ := u.1 * v.2 - u.2 * v.1
      let amplitude (spinor : Arc → ℂ × ℂ) : ℂ :=
        (Finset.sum sourcePermutations fun σ =>
          Finset.prod orientedEdges fun e =>
            omega (spinor (σ e)) (spinor (σ (reverse e)))) /
        (Finset.prod orientedEdges fun e => omega (spinor e) (spinor (reverse e)))
      let attainableModuli : Set ℝ := {r | ∃ (x : Fin n → Fin 3 → ℝ) (spinor : Arc → ℂ × ℂ),
        (∀ e : Arc, x e.val.1 ≠ x e.val.2) ∧
        (∀ e : Arc, isUnitEigenvector x e (spinor e)) ∧
        r = ‖amplitude spinor‖}
      1 ≤ sInf attainableModuli
