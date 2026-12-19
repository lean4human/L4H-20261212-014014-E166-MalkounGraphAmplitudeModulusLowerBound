import GaussianTerms
import Mathlib.Data.Fintype.Perm

open scoped BigOperators

namespace GraphAmplitude

abbrev Neighbor (i : Fin 10) := {j : Fin 10 // T.Adj i j}
abbrev LocalPerm := ∀ i : Fin 10, Equiv.Perm (Neighbor i)
abbrev Preserving := {σ : Equiv.Perm Dart // ∀ e : Dart, (σ e).val.1=e.val.1}

def assemble (p : LocalPerm) : Preserving := by
  let σ : Equiv.Perm Dart :=
    { toFun := fun e => let j := p e.val.1 ⟨e.val.2,e.property⟩; ⟨(e.val.1,j.val),j.property⟩
      invFun := fun e => let j := (p e.val.1).symm ⟨e.val.2,e.property⟩; ⟨(e.val.1,j.val),j.property⟩
      left_inv := by rintro ⟨⟨i,j⟩,h⟩; simp
      right_inv := by rintro ⟨⟨i,j⟩,h⟩; simp }
  exact ⟨σ,fun _ => rfl⟩

def restrict (σ : Preserving) (i : Fin 10) : Equiv.Perm (Neighbor i) := by
  let fiber : {e : Dart // e.val.1=i} ≃ Neighbor i :=
    { toFun := fun e => ⟨e.val.val.2,(congrArg (fun a => T.Adj a e.val.val.2) e.property).mp e.val.property⟩
      invFun := fun j => ⟨⟨(i,j.val),j.property⟩,rfl⟩
      left_inv := by rintro ⟨⟨⟨a,b⟩,hab⟩,h⟩; cases h; rfl
      right_inv := by intro j; rfl }
  exact fiber.permCongr (σ.val.subtypePerm (fun e => by rw [σ.property]))

theorem assemble_restrict (σ : Preserving) : assemble (restrict σ)=σ := by
  apply Subtype.ext
  apply Equiv.ext
  intro e
  rcases e with ⟨⟨i,j⟩,h⟩
  simp only [assemble,restrict]
  apply Subtype.ext
  apply Prod.ext
  · exact (σ.property ⟨(i,j),h⟩).symm
  · rfl

theorem assemble_injective : Function.Injective assemble := by
  intro p q he
  funext i
  apply Equiv.ext
  intro j
  apply Subtype.ext
  have h := congrArg (fun σ : Preserving => (σ.val ⟨(i,j.val),j.property⟩).val.2) he
  exact h

def localEquiv : LocalPerm ≃ Preserving :=
  { toFun := assemble
    invFun := restrict
    left_inv := fun _ => assemble_injective (assemble_restrict _)
    right_inv := assemble_restrict }

theorem num_permutations : gaussianNumerator = ∑ p : LocalPerm, ∏ i : Fin 9,
    gbracket (gaussianPsi ((assemble p).val (up i))) (gaussianPsi ((assemble p).val (reverse (up i)))) := by
  classical
  unfold gaussianNumerator
  refine Finset.sum_bij (fun σ h => restrict ⟨σ,?_⟩) ?_ ?_ ?_ ?_
  · exact (Finset.mem_filter.mp (show _ ∈ Finset.univ.filter _ from h)).2
  · intro σ _
    exact Finset.mem_univ _
  · intro σ hσ τ hτ h
    exact congrArg Subtype.val ((localEquiv.symm.injective h) :
      (⟨σ,(Finset.mem_filter.mp hσ).2⟩ : Preserving) = ⟨τ,(Finset.mem_filter.mp hτ).2⟩)
  · intro p _
    have h : (assemble p).val ∈ preserving := Finset.mem_filter.mpr ⟨Finset.mem_univ _,(assemble p).property⟩
    exact ⟨(assemble p).val,h,localEquiv.symm_apply_apply p⟩
  intro σ hσ
  have hp : ∀ e : Dart, (σ e).val.1=e.val.1 := (Finset.mem_filter.mp hσ).2
  change _ = ∏ i : Fin 9, gbracket (gaussianPsi ((assemble (restrict ⟨σ,hp⟩)).val (up i)))
    (gaussianPsi ((assemble (restrict ⟨σ,hp⟩)).val (reverse (up i))))
  rw [assemble_restrict]
  unfold oriented
  rw [←Finset.prod_subtype_eq_prod_filter]
  apply Fintype.prod_equiv upEquiv.symm
  intro i
  have hup : up (upEquiv.symm i)=i.val := congrArg Subtype.val (upEquiv.apply_symm_apply i)
  rw [hup]

theorem den_permutations : gaussianDenominator = ∏ i : Fin 9,
    gbracket (rawGaussian i) (backwardsGaussian (rawGaussian i)) := by
  classical
  unfold gaussianDenominator oriented
  rw [←Finset.prod_subtype_eq_prod_filter]
  apply Fintype.prod_equiv upEquiv.symm
  intro i
  have hup : up (upEquiv.symm i)=i.val := congrArg Subtype.val (upEquiv.apply_symm_apply i)
  rw [←hup,gaussian_up,gaussian_rev]

end GraphAmplitude
