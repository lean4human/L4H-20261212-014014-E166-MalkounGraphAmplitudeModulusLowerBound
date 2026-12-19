import Spinors

open scoped BigOperators

namespace GraphAmplitude

theorem reverse_reverse (e : Dart) : reverse (reverse e)=e := by rcases e with ⟨⟨i,j⟩,h⟩; rfl

theorem dart_cases (e : Dart) : (∃ i, up i=e) ∨ (∃ i, reverse (up i)=e) := by
  have hn : e.val.1≠e.val.2 := e.property.ne
  rcases lt_or_gt_of_ne hn with he|he
  · obtain ⟨i,hi⟩ := up_bijective.surjective ⟨e,he⟩
    exact Or.inl ⟨i,congrArg Subtype.val hi⟩
  · have hr : (reverse e).val.1<(reverse e).val.2 := he
    obtain ⟨i,hi⟩ := up_bijective.surjective ⟨reverse e,hr⟩
    exact Or.inr ⟨i,by simpa only [reverse_reverse] using congrArg (fun x : {e : Dart // e.val.1<e.val.2} => reverse x.val) hi⟩

noncomputable section

def X := config direction

def displacement (e : Dart) : Fin 3→ℝ := fun k => X e.val.2 k-X e.val.1 k

theorem displacement_up (i : Fin 9) : displacement (up i)=direction i := config_diff direction i

theorem displacement_rev (i : Fin 9) : displacement (reverse (up i))= -direction i := by
  funext k
  have h := congrFun (displacement_up i) k
  change X (up i).val.2 k - X (up i).val.1 k = direction i k at h
  change X (up i).val.1 k - X (up i).val.2 k = -direction i k
  linarith

theorem displacement_norm (e : Dart) :
    displacement e 0 ^ 2 + displacement e 1 ^ 2 + displacement e 2 ^ 2=1 := by
  rcases dart_cases e with ⟨i,rfl⟩|⟨i,rfl⟩
  · rw [displacement_up]
    exact direction_norm i
  · rw [displacement_rev]
    simpa [Pi.neg_apply] using direction_norm i

theorem X_admissible (i j : Fin 10) (he : T.Adj i j) : X i≠X j := by
  intro h
  have hd := displacement_norm (⟨(i,j),he⟩ : Dart)
  simp [displacement,h] at hd

def normalizedDirection (e : Dart) : Fin 3→ℝ :=
  fun k => displacement e k / Real.sqrt (displacement e 0^2+displacement e 1^2+displacement e 2^2)

theorem normalize_eq (e : Dart) : normalizedDirection e=displacement e := by
  funext k
  simp [normalizedDirection,displacement_norm]

abbrev UpDart := {e : Dart // e.val.1<e.val.2}

def upEquiv : Fin 9 ≃ UpDart := Equiv.ofBijective _ up_bijective

theorem index_up (i : Fin 9) : upEquiv.symm ⟨up i,up_lt i⟩=i := upEquiv.symm_apply_apply i

def Psi (e : Dart) : ℂ × ℂ :=
  if h : e.val.1<e.val.2 then
    unit (upEquiv.symm ⟨e,h⟩)
  else
    backward (unit (upEquiv.symm ⟨reverse e,lt_of_le_of_ne (le_of_not_gt h) e.property.ne.symm⟩))

theorem psi_up (i : Fin 9) : Psi (up i)=unit i := by
  rw [Psi,dite_eq_left (up_lt i),index_up]

theorem psi_rev (i : Fin 9) : Psi (reverse (up i))=backward (unit i) := by
  unfold Psi
  have hn : ¬ (reverse (up i)).val.1 < (reverse (up i)).val.2 := not_lt_of_gt (up_lt i)
  rw [dite_eq_right hn]
  congr 1
  congr 1
  apply upEquiv.injective
  rw [Equiv.apply_symm_apply]
  apply Subtype.ext
  exact reverse_reverse _

theorem psi_spinor (e : Dart) : IsSpinor (normalizedDirection e) (Psi e) := by
  rw [normalize_eq]
  rcases dart_cases e with ⟨i,rfl⟩|⟨i,rfl⟩
  · rw [displacement_up,psi_up]; exact unit_spinor i
  · rw [displacement_rev,psi_rev]; exact backward_spinor (unit_spinor i)


end
end GraphAmplitude
