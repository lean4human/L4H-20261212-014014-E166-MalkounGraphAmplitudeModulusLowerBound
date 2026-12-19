import ExactEvaluation

open Complex

namespace GraphAmplitude

theorem amplitude_value : num Psi/den Psi = (⟨164841984/198132480,7805440/198132480⟩ : ℂ) := by
  rw [amplitude_normalize,←num_cast,←den_cast,num_eval,den_eval]
  change ((⟨164841984,7805440⟩ : GaussianInt):ℂ) / ((⟨198132480,0⟩ : GaussianInt):ℂ) = _
  rw [GaussianInt.toComplex_def₂,GaussianInt.toComplex_def₂]
  apply Complex.ext <;> norm_num [Complex.div_re,Complex.div_im,Complex.normSq_apply]

theorem re_amplitude_lt_one : (num Psi/den Psi).re < 1 := by
  rw [amplitude_value]
  norm_num

theorem norm_amplitude_lt_one : ‖num Psi/den Psi‖ < 1 := by
  have h : ‖num Psi/den Psi‖^2 < 1 := by
    rw [amplitude_value,Complex.sq_norm,Complex.normSq_apply]
    norm_num
  nlinarith [norm_nonneg (num Psi/den Psi)]

end GraphAmplitude
