import Target
import BooleanAmplitude

open scoped BigOperators
open GraphAmplitude

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  classical
  intro h
  unfold wishpool_target_prop at h
  have hb := h 10 adjBool adjBool_symm adjBool_loop
  apply (not_le.mpr norm_amplitude_lt_one)
  refine hb.trans (csInf_le ?_ ?_)
  · refine ⟨0,?_⟩
    rintro r ⟨x,ψ,hx,hψ,rfl⟩
    exact norm_nonneg _
  · refine ⟨X,Psi ∘ boolDart,?_,?_,?_⟩
    · intro e
      exact X_admissible _ _ (boolDart e).property
    · intro e
      have hψ := psi_spinor (boolDart e)
      rw [normalize_eq] at hψ
      change IsSpinor (displacement (boolDart e)) (Psi (boolDart e)) at hψ
      rcases hψ with ⟨h₀,h₁,h₂⟩
      have hn := displacement_norm (boolDart e)
      change (X e.val.2 0-X e.val.1 0)^2 + (X e.val.2 1-X e.val.1 1)^2 +
        (X e.val.2 2-X e.val.1 2)^2 = 1 at hn
      refine ⟨?_,?_,?_⟩
      · simpa only [Complex.normSq_eq_norm_sq,Function.comp_apply] using h₀
      · simpa only [Function.comp_apply,displacement,boolDart,Equiv.coe_fn_mk,hn,Real.sqrt_one,Complex.ofReal_one,one_mul] using h₁
      · simpa only [Function.comp_apply,displacement,boolDart,Equiv.coe_fn_mk,hn,Real.sqrt_one,Complex.ofReal_one,one_mul] using h₂
    · apply congrArg norm
      exact boolAmplitude.symm
