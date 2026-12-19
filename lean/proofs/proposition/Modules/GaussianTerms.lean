import NormalizeAmplitude
import Mathlib.NumberTheory.Zsqrtd.GaussianInt

open scoped BigOperators
open Complex

namespace GraphAmplitude

def rawGaussian (i : Fin 9) : GaussianInt × GaussianInt :=
  (⟨(uInt i).1,(uInt i).2⟩,⟨(vInt i).1,(vInt i).2⟩)

def backwardsGaussian (x : GaussianInt × GaussianInt) : GaussianInt × GaussianInt :=
  (-star x.2,star x.1)

noncomputable def gaussianPsi (e : Dart) : GaussianInt × GaussianInt :=
  if e.val.1<e.val.2 then rawGaussian (index e) else backwardsGaussian (rawGaussian (index e))

abbrev gaussianToComplex := GaussianInt.toComplex

theorem gaussianToComplex_star (z : GaussianInt) :
    gaussianToComplex (star z)=star (gaussianToComplex z) := by
  exact GaussianInt.toComplex_star z

private theorem cast_rawGaussian (i : Fin 9) :
    (gaussianToComplex (rawGaussian i).1,gaussianToComplex (rawGaussian i).2)=raw i := by
  change (((rawGaussian i).1 : ℂ),((rawGaussian i).2 : ℂ))=raw i
  rw [GaussianInt.toComplex_def₂,GaussianInt.toComplex_def₂]
  rfl

theorem gaussianPsi_cast (e : Dart) :
    (gaussianToComplex (gaussianPsi e).1,gaussianToComplex (gaussianPsi e).2) = rawPsi e := by
  by_cases h : e.val.1<e.val.2
  · simpa only [gaussianPsi,rawPsi,h,ite_true] using cast_rawGaussian (index e)
  · simp only [gaussianPsi,rawPsi,h,ite_false,backwardsGaussian,backward,map_neg,
      gaussianToComplex_star]
    rw [←cast_rawGaussian (index e)]

def gbracket (u v : GaussianInt × GaussianInt) : GaussianInt := u.1*v.2-u.2*v.1

noncomputable def gaussianNumerator : GaussianInt :=
  ∑ σ ∈ preserving, ∏ e ∈ oriented, gbracket (gaussianPsi (σ e)) (gaussianPsi (σ (reverse e)))

noncomputable def gaussianDenominator : GaussianInt :=
  ∏ e ∈ oriented, gbracket (gaussianPsi e) (gaussianPsi (reverse e))

theorem bracket_cast (e f : Dart) :
    gaussianToComplex (gbracket (gaussianPsi e) (gaussianPsi f)) = bracket (rawPsi e) (rawPsi f) := by
  have h₁ := gaussianPsi_cast e
  have h₂ := gaussianPsi_cast f
  rw [←h₁,←h₂]
  simp [gbracket,bracket]

theorem num_cast : gaussianToComplex gaussianNumerator = num rawPsi := by
  simp [gaussianNumerator,num,bracket_cast]

theorem den_cast : gaussianToComplex gaussianDenominator = den rawPsi := by
  simp [gaussianDenominator,den,bracket_cast]

theorem gaussian_up (i : Fin 9) : gaussianPsi (up i)=rawGaussian i := by
  simp [gaussianPsi,index,up_lt,index_up]

theorem gaussian_rev (i : Fin 9) : gaussianPsi (reverse (up i))=backwardsGaussian (rawGaussian i) := by
  have hn : ¬ (reverse (up i)).val.1 < (reverse (up i)).val.2 := not_lt_of_gt (up_lt i)
  unfold gaussianPsi index
  rw [ite_eq_right hn,dite_eq_right hn]
  congr 2
  apply upEquiv.injective
  rw [Equiv.apply_symm_apply]
  apply Subtype.ext
  exact reverse_reverse _


end GraphAmplitude
