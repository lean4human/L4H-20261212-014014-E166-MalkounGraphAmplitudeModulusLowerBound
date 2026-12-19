import Configuration

open scoped BigOperators

namespace GraphAmplitude

noncomputable section

def index (e : Dart) : Fin 9 :=
  if h : e.val.1<e.val.2 then upEquiv.symm ⟨e,h⟩
  else upEquiv.symm ⟨reverse e,lt_of_le_of_ne (le_of_not_gt h) e.property.ne.symm⟩

def rawPsi (e : Dart) : ℂ × ℂ :=
  if e.val.1<e.val.2 then raw (index e) else backward (raw (index e))

def scale (e : Dart) : ℂ := ↑(Real.sqrt (normInt (index e):ℝ))

theorem scale_ne_zero (e : Dart) : scale e≠0 := by
  unfold scale
  exact_mod_cast (Real.sqrt_pos.mpr (by exact_mod_cast normInt_pos (index e)) : 0 < Real.sqrt (normInt (index e):ℝ)).ne'

theorem backward_div (z : ℂ × ℂ) (r : ℝ) :
    backward (z.1/(r:ℂ),z.2/(r:ℂ)) =
    ((backward z).1/(r:ℂ),(backward z).2/(r:ℂ)) := by
  simp [backward,neg_div]

theorem psi_raw (e : Dart) :
    Psi e = ((rawPsi e).1/scale e,(rawPsi e).2/scale e) := by
  by_cases h : e.val.1<e.val.2
  · simp [Psi,rawPsi,index,scale,h,unit]
  · simp [Psi,rawPsi,index,scale,h,unit,backward_div]

def bracket (z w : ℂ × ℂ) : ℂ := z.1*w.2-z.2*w.1

theorem bracket_psi (e f : Dart) :
    bracket (Psi e) (Psi f) = bracket (rawPsi e) (rawPsi f)/(scale e*scale f) := by
  simp only [bracket,psi_raw,div_mul_div_comm,sub_div]

open Classical in
def oriented : Finset Dart := Finset.univ.filter (fun e => e.val.1<e.val.2)

open Classical in
def preserving : Finset (Equiv.Perm Dart) :=
  Finset.univ.filter (fun σ => ∀ e : Dart, (σ e).val.1=e.val.1)

def num (s : Dart → ℂ × ℂ) : ℂ :=
  ∑ σ ∈ preserving, ∏ e ∈ oriented, bracket (s (σ e)) (s (σ (reverse e)))

def den (s : Dart → ℂ × ℂ) : ℂ :=
  ∏ e ∈ oriented, bracket (s e) (s (reverse e))

theorem reverse_injective : Function.Injective reverse :=
  Function.LeftInverse.injective reverse_reverse

theorem oriented_all : oriented ∪ oriented.image reverse = (Finset.univ : Finset Dart) := by
  classical
  ext e
  simp only [Finset.mem_union,Finset.mem_image,Finset.mem_univ,iff_true]
  rcases dart_cases e with ⟨i,rfl⟩|⟨i,rfl⟩
  · exact Or.inl (by simp [oriented,up_lt])
  · exact Or.inr ⟨up i,by simp [oriented,up_lt],rfl⟩

theorem oriented_disjoint : Disjoint oriented (oriented.image reverse) := by
  classical
  apply Finset.disjoint_left.mpr
  intro e he hr
  obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp hr
  have he' : (reverse f).val.1 < (reverse f).val.2 := by simpa [oriented] using he
  have hf' : f.val.1<f.val.2 := by simpa [oriented] using hf
  exact lt_asymm hf' he'

theorem scale_product (σ : Equiv.Perm Dart) :
    (∏ e ∈ oriented, scale (σ e)*scale (σ (reverse e))) = ∏ e : Dart, scale e := by
  classical
  rw [Finset.prod_mul_distrib,
    ← Finset.prod_image (g:=reverse) (f:=fun e => scale (σ e)) (fun _ _ _ _ h => reverse_injective h),
    ← Finset.prod_union oriented_disjoint,oriented_all]
  exact Equiv.prod_comp σ scale

theorem den_ne_zero_scale : (∏ e : Dart, scale e)≠0 := by
  exact Finset.prod_ne_zero_iff.mpr (fun e _ => scale_ne_zero e)

theorem num_psi : num Psi = num rawPsi / ∏ e : Dart, scale e := by
  classical
  unfold num
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro σ _
  simp_rw [bracket_psi]
  rw [Finset.prod_div_distrib,scale_product]

theorem den_psi : den Psi = den rawPsi / ∏ e : Dart, scale e := by
  classical
  unfold den
  simp_rw [bracket_psi]
  rw [Finset.prod_div_distrib,←scale_product (Equiv.refl Dart)]
  rfl

theorem amplitude_normalize : num Psi/den Psi = num rawPsi/den rawPsi := by
  rw [num_psi,den_psi,div_div_div_cancel_right₀ den_ne_zero_scale]


end
end GraphAmplitude
