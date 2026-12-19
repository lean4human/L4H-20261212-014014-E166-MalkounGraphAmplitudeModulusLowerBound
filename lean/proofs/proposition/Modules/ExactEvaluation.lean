import LocalPermutations

open scoped BigOperators

namespace GraphAmplitude

def gaussianPsiFast (e : Dart) : GaussianInt × GaussianInt :=
  if e.val.1<e.val.2 then rawGaussian (Fin.ofNat 9 (e.val.2.val-1))
  else backwardsGaussian (rawGaussian (Fin.ofNat 9 (e.val.1.val-1)))

theorem ofNat_succ_pred (i : Fin 9) : Fin.ofNat 9 (i.succ.val-1)=i := by
  fin_cases i <;> decide

theorem fast_spec (e : Dart) : gaussianPsiFast e=gaussianPsi e := by
  rcases dart_cases e with ⟨i,rfl⟩|⟨i,rfl⟩
  · rw [gaussianPsiFast,ite_eq_left (up_lt i),gaussian_up]
    exact congrArg rawGaussian (ofNat_succ_pred i)
  · have hn : ¬ (reverse (up i)).val.1 < (reverse (up i)).val.2 := not_lt_of_gt (up_lt i)
    rw [gaussianPsiFast,ite_eq_right hn,gaussian_rev]
    exact congrArg (fun j => backwardsGaussian (rawGaussian j)) (ofNat_succ_pred i)

def numeratorFast : GaussianInt := ∑ p : LocalPerm, ∏ i : Fin 9,
    gbracket (gaussianPsiFast ((assemble p).val (up i))) (gaussianPsiFast ((assemble p).val (reverse (up i))))

theorem num_eval : gaussianNumerator=(⟨164841984,7805440⟩ : GaussianInt) := by
  have he : numeratorFast = gaussianNumerator := by
    rw [num_permutations]
    unfold numeratorFast
    simp only [fast_spec]
  rw [←he]
  decide +kernel

theorem den_eval : gaussianDenominator=(⟨198132480,0⟩ : GaussianInt) := by
  rw [den_permutations]
  decide

end GraphAmplitude
